# -*- coding: utf-8 -*-
"""Studio DarkTomato - la fenetre de l'usine de montage.

A poser a cote de usine.py (Videos\\usine\\studio.py). Aucune installation :
Python seul. Le studio ne modifie pas l'usine, il la lance comme le .bat
(python usine.py [video]) et affiche les dossiers « A monter » et « Pretes ».

Ecoute seulement sur 127.0.0.1 (rien n'est visible depuis le reseau).
"""
from __future__ import annotations

import glob
import hashlib
import json
import mimetypes
import os
import re
import secrets
import shutil
import subprocess
import sys
import threading
import time
import urllib.request
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlparse

PORT = 8765
PORTS = range(8765, 8771)   # si un vieux studio garde 8765, on prend le suivant
VERSION = "2026-12-22e"
ICI = Path(__file__).resolve().parent
FICHIER_JETON = ICI / ".studio_jeton"   # permet a un studio plus recent de fermer l'ancien
USINE = ICI / "usine.py"
IDEES = ICI / "idees_studio.txt"
MAISON = Path(os.environ.get("USERPROFILE") or Path.home())
VIDEOS = MAISON / "Videos"
ZONES = {
    "amonter": VIDEOS / "A monter",
    "pretes": VIDEOS / "Pretes",
    "shorts": VIDEOS / "Pretes" / "Shorts",
    "apublier": VIDEOS / "A publier",
    "archives": VIDEOS / "Archives",
    "memes": VIDEOS / "Memes",
    "intros": VIDEOS / "Intro Outro",
}
RANGES = ZONES["amonter"] / "Deja a publier"   # rushs dont la video est en "A publier" : hors de la liste A monter
EXT_IMAGE = {".png", ".jpg", ".jpeg", ".gif", ".webp"}
EXT_VIDEO = {".mp4", ".mkv", ".mov", ".webm", ".m4v"}
JETON = secrets.token_hex(16)
CONFIG = ICI / "config.json"
# FFmpeg installe par winget (installeur) : utilisable meme avant une reconnexion de session
# auto-editor (secours de l'usine) est installe par pip dans le dossier Scripts de ce Python
_SCRIPTS = Path(sys.executable).parent / "Scripts"
if _SCRIPTS.is_dir():
    os.environ["PATH"] = os.environ.get("PATH", "") + os.pathsep + str(_SCRIPTS)
_WINGET = Path(os.environ.get("LOCALAPPDATA", str(MAISON))) / "Microsoft" / "WinGet"
for _d in [_WINGET / "Links"] + [p.parent for p in sorted(
        (_WINGET / "Packages").glob("Gyan.FFmpeg*/*/bin/ffmpeg.exe"), key=lambda p: p.stat().st_mtime)][-1:]:
    if _d.is_dir():
        os.environ["PATH"] = os.environ.get("PATH", "") + os.pathsep + str(_d)


def prenom() -> str:
    try:
        p = str(json.loads(CONFIG.read_text(encoding="utf-8")).get("prenom", "")).strip()
    except (OSError, ValueError):
        p = ""
    return re.sub(r"[^\w \-']", "", p)[:30] or "Max"


def python_console() -> str:
    """python.exe (et non pythonw.exe) pour l'usine : sa sortie doit etre lisible."""
    exe = Path(sys.executable)
    if exe.name.lower() == "pythonw.exe" and (exe.parent / "python.exe").exists():
        return str(exe.parent / "python.exe")
    return sys.executable

# ---------------------------------------------------------------- montage
travail = {"etat": "repos", "video": None, "debut": None, "fin": None,
           "code": None, "etape": 0, "lignes": []}
verrou = threading.RLock()  # re-entrant : _ajoute_ligne peut etre appele verrou tenu
RE_ETAPE = re.compile(r"\b([123])\s*/\s*3\b")


def _progression(ligne: str) -> bool:
    """Ligne qui se reecrit : pourcentage, ou compteur FFmpeg (-stats : frame=... speed=...)."""
    return "%" in ligne or ("frame=" in ligne and "speed=" in ligne) or ligne.startswith("size=")


def _forme(ligne: str) -> str:
    """Une ligne de progression sans ses chiffres : ⏳ 25% et ⏳ 50% ont la meme forme."""
    if "frame=" in ligne or ligne.startswith("size="):
        return "ffmpeg"
    return re.sub(r"[\d.,:%/ ]+", "", ligne)


def _ajoute_ligne(ligne: str) -> None:
    ligne = ligne.strip()
    if not ligne:
        return
    m = RE_ETAPE.search(ligne)
    with verrou:
        if m:
            travail["etape"] = max(travail["etape"], int(m.group(1)))
        lignes = travail["lignes"]
        # une barre de progression qui se reecrit : on remplace la derniere ligne
        if lignes and _progression(ligne) and _progression(lignes[-1]) and _forme(ligne) == _forme(lignes[-1]):
            lignes[-1] = ligne
        else:
            lignes.append(ligne)
        del lignes[:-300]


def _lance(video: str | None) -> None:
    cmd = [python_console(), "-u", str(USINE)]
    if video:
        cmd.append(str(ZONES["amonter"] / video))
    _execute(cmd, ICI)
    if travail["etat"] in ("fini", "souci"):
        try:
            nettoie_doublons()
        except Exception as e:  # noqa: BLE001
            _ajoute_ligne(f"Ménage non fait : {e}")
        try:
            applique_cibles()
        except Exception as e:  # la pre-coupe est un bonus : elle ne casse jamais le montage
            _ajoute_ligne(f"Pré-coupe non faite : {e}")


# ---------------------------------------------------------------- duree visee : coupe calculee (sans IA)
def _cibles_fichier() -> Path:
    return VIDEOS / "Pretes" / "projets" / "cibles.json"


def lit_cibles() -> dict:
    try:
        d = json.loads(_cibles_fichier().read_text(encoding="utf-8"))
        return {str(k): float(v) for k, v in d.items() if isinstance(v, (int, float)) and 10 <= v <= 36000}
    except (OSError, ValueError):
        return {}


def ecrit_cibles(d: dict) -> None:
    _cibles_fichier().parent.mkdir(parents=True, exist_ok=True)
    _cibles_fichier().write_text(json.dumps(d, ensure_ascii=False), encoding="utf-8")


PAS_SON = 0.25          # analyse du son par tranches de 0,25 s
AVANT_FORT, APRES_FORT = 8.0, 5.0   # un moment = ce qui amene l'action (8 s) + la reaction (5 s)
REACTIONS = re.compile(r"\b(non+|oh+|wa+h?|wo+w|ouf|aïe|mdr|ptdr|haha\w*|putain|purée|incroyable|abusé|"
                       r"impossible|allez+|let'?s go|gagné|mort|tué|sauvé|au secours|attention|cours|fuis)\b", re.I)


def niveaux(zone: str, nom: str, piste: int) -> list[float]:
    """Volume (dB) d'une piste par tranche de 0,25 s, sur la bande de la voix et des tirs (120 Hz - 4 kHz)."""
    import math
    import operator
    p = chemin_sur(zone, nom)
    if not p:
        return []
    son = source_son(p)
    cache = PROJETS / f"{zone}__{nom}{'.d' if son != p else ''}.onde{piste}db.json"
    try:
        if cache.stat().st_mtime >= max(p.stat().st_mtime, son.stat().st_mtime):
            return json.loads(cache.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        pass
    r = subprocess.run(["ffmpeg", "-v", "error", "-i", str(son), "-map", f"0:a:{piste}", "-af", "highpass=f=120",
                        "-ac", "1", "-ar", "8000", "-f", "s16le", "-"], capture_output=True,
                       creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    ech = memoryview(r.stdout[:len(r.stdout) // 2 * 2]).cast("h") if len(r.stdout) >= 2 else []
    t = int(8000 * PAS_SON)
    res = []
    for i in range(0, len(ech) - t + 1, t):
        bloc = ech[i:i + t]
        res.append(round(20 * math.log10((sum(map(operator.mul, bloc, bloc)) / t) ** 0.5 / 32768 + 1e-5), 1))
    if res:
        PROJETS.mkdir(parents=True, exist_ok=True)
        cache.write_text(json.dumps(res), encoding="utf-8")
    return res


def _centile(vals: list[float], q: float) -> float:
    v = sorted(vals)
    return v[min(len(v) - 1, max(0, int(len(v) * q)))] if v else 0.0


def analyse_son(zone: str, nom: str) -> dict | None:
    """Interet de chaque tranche (la voix de Max d'abord, le jeu ensuite) et endroits ou couper sans hacher une phrase."""
    ch = charge_projet(zone, nom)
    if not ch:
        return None
    info = ch[1]
    n_p = info.get("pistes", 0)
    if not n_p:
        return None
    voix = niveaux(zone, nom, 1 if n_p >= 2 else 0)
    jeu = niveaux(zone, nom, 2) if n_p >= 3 else niveaux(zone, nom, 0)
    n = min(len(voix), len(jeu))
    if n < 8:
        return None
    voix, jeu = voix[:n], jeu[:n]
    bas, haut = _centile(voix, 0.05), _centile(voix, 0.95)
    seuil = max(-55.0, min(bas + 12, (bas + haut) / 2))
    parle = [x > seuil for x in voix]

    def force(vals: list[float], ref: list[float]) -> list[float]:
        m, h = _centile(ref, 0.5), _centile(ref, 0.98)
        return [max(0.0, min(1.0, (x - m) / (h - m))) if h - m >= 3 else 0.0 for x in vals]
    cri = force(voix, [x for x, q in zip(voix, parle) if q] or voix)
    fort = force(jeu, jeu)
    note = [0.55 * (c if q else 0) + 0.15 * q + 0.15 * f + 0.15 * c * f for c, q, f in zip(cri, parle, fort)]
    for b in lit_soustitres(zone, nom) or []:   # un mot de reaction (« non ! », « incroyable »...) compte aussi
        if REACTIONS.search(str(b["texte"])):
            for i in range(int(b["debut"] / PAS_SON), min(n, int(b["fin"] / PAS_SON) + 1)):
                note[i] += 0.2
    cumul = [0.0]
    for x in note:
        cumul.append(cumul[-1] + x)
    lisse = [(cumul[min(n, i + 7)] - cumul[max(0, i - 6)]) / (min(n, i + 7) - max(0, i - 6)) for i in range(n)]
    # Points de coupe : milieu des silences du micro (0,5 s et plus) ; un long silence peut etre enleve
    points, i = [], 0
    while i < n:
        if parle[i]:
            i += 1
            continue
        k = i
        while k < n and not parle[k]:
            k += 1
        if k - i >= 5:
            points += [(i + 2) * PAS_SON, (k - 1) * PAS_SON]
        elif k - i >= 2:
            points.append((i + k) / 2 * PAS_SON)
        i = k
    return {"note": note, "lisse": lisse, "voix": voix, "points": points, "duree": info["duree"] or n * PAS_SON}


def _atomes(an: dict, segs: list[dict]) -> list[dict]:
    """Petits blocs insecables (une phrase, ou un silence) dans les passages gardes par Max."""
    atomes = []
    for k, x in enumerate(segs):
        bords = [x["debut"]] + [t for t in an["points"] if x["debut"] + 0.4 < t < x["fin"] - 0.4] + [x["fin"]]
        i = 0
        while i < len(bords) - 1:   # Max parle sans respirer plus de 15 s : on coupe au creux de sa voix
            a, b = bords[i], bords[i + 1]
            if b - a > 15:
                i0, i1 = int((a + 5) / PAS_SON), int(min(b - 3, a + 13) / PAS_SON)
                zone_v = an["voix"][i0:i1]
                if zone_v:
                    bords.insert(i + 1, (i0 + zone_v.index(min(zone_v)) + 0.5) * PAS_SON)
            i += 1
        for a, b in zip(bords, bords[1:]):
            bloc = an["note"][int(a / PAS_SON):max(int(a / PAS_SON) + 1, int(b / PAS_SON))] or [0]
            atomes.append({"debut": a, "fin": b, "vitesse": x["vitesse"], "k": k,
                           "d": (b - a) / x["vitesse"], "note": sum(bloc) / len(bloc)})
    return atomes


def ajuste_auto(zone: str, nom: str, cible: float, segments: list | None = None) -> list[dict] | None:
    """Ramene la video a ~cible secondes en gardant des MOMENTS entiers (ce qui amene, l'action, la reaction),
    coupes dans les silences de Max. Deterministe, sans IA, annulable."""
    ch = charge_projet(zone, nom)
    if not ch:
        return None
    segs = segments or ch[0]["segments"]
    if sum((x["fin"] - x["debut"]) / x["vitesse"] for x in segs) <= cible + 1:
        return segs
    an = analyse_son(zone, nom)
    if not an:
        return None
    at = _atomes(an, segs)
    if not at:
        return None
    ou = {}   # tranche de son -> bloc
    for i, a in enumerate(at):
        for t in range(int(a["debut"] / PAS_SON), int(a["fin"] / PAS_SON) + 1):
            ou.setdefault(t, i)
    pris: set[int] = set()

    def total() -> float:
        return sum(at[i]["d"] for i in pris)

    def suites() -> list[list[int]]:
        r: list[list[int]] = []
        for i in sorted(pris):
            if r and r[-1][-1] == i - 1:
                r[-1].append(i)
            else:
                r.append([i])
        return r
    for t in sorted(range(len(an["lisse"])), key=lambda t: an["lisse"][t], reverse=True):
        i = ou.get(t)
        if i is None or i in pris:
            continue
        neufs, avant, apres = {i}, 0.0, 0.0
        g = d = i
        while g > 0 and avant < AVANT_FORT - (t * PAS_SON - at[i]["debut"]):
            g -= 1
            avant += at[g]["d"]
            neufs.add(g)
        while d < len(at) - 1 and apres < APRES_FORT - (at[i]["fin"] - t * PAS_SON):
            d += 1
            apres += at[d]["d"]
            neufs.add(d)
        pris |= neufs
        r = suites()
        for x, y in zip(r, r[1:]):   # un trou de moins de 4 s entre deux moments : autant ne pas couper
            trou = range(x[-1] + 1, y[0])
            if sum(at[q]["d"] for q in trou) < 4:
                pris.update(trou)
        if total() >= cible:
            break
    marge = max(3.0, cible * 0.02)
    while total() > cible + marge:   # trop long : on rogne le moins bon bord d'un moment, sans le reduire a une miette
        exces = total() - cible
        choix = []
        for r in suites():
            dr = sum(at[i]["d"] for i in r)
            for i in {r[0], r[-1]}:
                if at[i]["d"] <= exces + marge and dr - at[i]["d"] >= 8:
                    choix.append((at[i]["note"], [i]))
            if dr <= exces + marge:
                choix.append((sum(at[i]["note"] * at[i]["d"] for i in r) / dr, r))
        if not choix:
            break
        pris -= set(min(choix, key=lambda c: c[0])[1])
    sortie: list[dict] = []
    for i in sorted(pris):
        a = at[i]
        if sortie and sortie[-1]["k"] == a["k"] and abs(sortie[-1]["fin"] - a["debut"]) < 0.01:
            sortie[-1]["fin"] = a["fin"]
        else:
            sortie.append({x: a[x] for x in ("debut", "fin", "vitesse", "k")})
    return [{"debut": round(x["debut"], 3), "fin": round(x["fin"], 3), "vitesse": x["vitesse"]} for x in sortie]


def trouve_accroche(zone: str, nom: str, segments: list | None = None) -> dict | None:
    """Le meilleur extrait de 4 a 10 s (pas dans le tout debut) pour ouvrir la video."""
    ch = charge_projet(zone, nom)
    an = analyse_son(zone, nom) if ch else None
    if not an:
        return None
    at = _atomes(an, segments or ch[0]["segments"])
    tout = sum(a["d"] for a in at)
    meilleur, passe = None, 0.0
    for i, a in enumerate(at):
        debut_ok = passe >= min(60.0, tout * 0.15)
        passe += a["d"]
        if not debut_ok:
            continue
        fin = a["fin"]
        for b in at[i:]:
            if b["k"] != a["k"] or b["fin"] - a["debut"] > 10:
                break
            fin = b["fin"]
            if fin - a["debut"] >= 4:
                bloc = an["note"][int(a["debut"] / PAS_SON):int(fin / PAS_SON)] or [0]
                n = sum(bloc) / len(bloc) + 0.5 * max(an["lisse"][int(a["debut"] / PAS_SON):int(fin / PAS_SON)] or [0])
                if meilleur is None or n > meilleur[0]:
                    meilleur = (n, a["debut"], fin)
    if not meilleur:
        return None
    return {"debut": round(meilleur[1], 3), "fin": round(meilleur[2], 3)}


def duree_montage(pj: dict) -> float:
    acc = pj.get("accroche")
    return sum((x["fin"] - x["debut"]) / x["vitesse"] for x in pj["segments"]) + (acc["fin"] - acc["debut"] if acc else 0)


def srt_du_montage(zone: str, nom: str, pj: dict) -> str:
    """Sous-titres recales sur la video finale (coupes, vitesse, accroche et intro comprises)."""
    acc = pj.get("accroche")
    intro = habillage_de(pj)[0]
    blocs, t = [], 0.0
    st = lit_soustitres(zone, nom) or []
    morceaux = ([dict(acc, vitesse=1)] if acc else []) + [None] + pj["segments"]
    for x in morceaux:
        if x is None:
            t += sonde(intro)["duree"] if intro else 0
            continue
        for b in st:
            a, f = max(b["debut"], x["debut"]), min(b["fin"], x["fin"])
            if f - a >= 0.15:
                blocs.append((t + (a - x["debut"]) / x["vitesse"], t + (f - x["debut"]) / x["vitesse"], b["texte"]))
        t += (x["fin"] - x["debut"]) / x["vitesse"]
    return "\n\n".join(f"{i}\n{_srt_ecrit(a)} --> {_srt_ecrit(f)}\n{x}" for i, (a, f, x) in enumerate(blocs, 1)) + ("\n" if blocs else "")


def applique_cibles() -> None:
    """Apres le montage de l'usine : la video finale d'un rush qui avait une duree visee est coupee a cette duree
    (meilleurs moments au son et a la parole), puis REMPLACE la version longue : pas de doublon."""
    cibles = lit_cibles()
    for rush, cible in list(cibles.items()):
        base = Path(rush).stem
        videos = [f for f in ZONES["pretes"].glob(f"{glob.escape(base)}_*") if f.is_file() and f.suffix.lower() in EXT_VIDEO]
        finale = (next((f for f in videos if f.stem.endswith("_derush")), None)
                  or next((f for f in videos if "_youtube" in f.stem), None))
        if not finale:
            continue  # ce rush n'a pas encore ete monte : on garde sa duree visee
        del cibles[rush]
        ecrit_cibles(cibles)  # retiree avant la coupe : un souci ne la relancera pas en boucle
        ch = charge_projet("pretes", finale.name)
        if not ch:
            continue
        pj, info = ch
        mm = f"{int(cible // 60)}:{int(cible % 60):02d}"
        if info["duree"] <= cible * 1.05:
            _ajoute_ligne(f"⏱ {finale.name} fait déjà {int(info['duree'] // 60)} min : pas de coupe nécessaire.")
            continue
        segs = ajuste_auto("pretes", finale.name, cible, [{"debut": 0, "fin": info["duree"], "vitesse": 1}])
        if not segs:
            continue
        # Le fichier n'est plus recoupe ni remplace (on gardait 1 piste son et des sous-titres decales) :
        # la coupe est posee dans le montage, visible et modifiable dans l'editeur, et faite au clic « A publier ».
        pj.update(segments=segs, cible=cible)
        sauve_projet("pretes", finale.name, pj)
        fait = sum((x["fin"] - x["debut"]) / x["vitesse"] for x in segs)
        _ajoute_ligne(f"✂️ {finale.name} : montage ramené à {int(fait // 60)}:{int(fait % 60):02d} pour {mm} visées "
                      f"(moments entiers, là où tu réagis le plus). Ouvre-le dans l'éditeur pour vérifier.")


def _execute(cmd: list[str], dossier: Path) -> None:
    env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONUTF8="1")
    drapeaux = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    try:
        proc = subprocess.Popen(cmd, cwd=str(dossier), stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                env=env, creationflags=drapeaux)
        tampon = b""
        while True:
            bloc = proc.stdout.read1(4096) if hasattr(proc.stdout, "read1") else proc.stdout.read(4096)
            if not bloc:
                break
            tampon += bloc
            morceaux = re.split(rb"[\r\n]", tampon)
            tampon = morceaux.pop()
            for m in morceaux:
                _ajoute_ligne(m.decode("utf-8", "replace"))
        if tampon:
            _ajoute_ligne(tampon.decode("utf-8", "replace"))
        code = proc.wait()
    except Exception as e:  # usine absente, python introuvable...
        _ajoute_ligne(f"Erreur au lancement : {e}")
        code = -1
    with verrou:
        # une usine qui attend « Entree » a la fin n'a pas echoue
        if code != 0 and any("EOFError" in l for l in travail["lignes"][-5:]):
            code = 0
        # l'usine sort toujours en 0 : ses erreurs sont des lignes « [ERREUR] »
        souci = any("[ERREUR]" in l for l in travail["lignes"])
        travail.update(etat=("souci" if souci else "fini") if code == 0 else "erreur",
                       code=code, fin=time.time(),
                       etape=3 if code == 0 else travail["etape"])


def demarre(video: str | None) -> tuple[bool, str]:
    with verrou:
        if travail["etat"] == "en_cours":
            return False, "Un montage tourne deja."
        if not USINE.exists():
            return False, "usine.py introuvable a cote du studio."
        if not shutil.which("ffmpeg"):
            return False, "FFmpeg introuvable : relance l'installeur du studio."
        travail.update(etat="en_cours", video=video or "Tout le dossier", debut=time.time(),
                       fin=None, code=None, etape=0, lignes=[])
    threading.Thread(target=_lance, args=(video,), daemon=True).start()
    return True, "C'est parti."


# ---------------------------------------------------------------- editeur
PROJETS = VIDEOS / "Pretes" / "projets"
TYPES_EFFET = {"zoom", "texte", "flash", "tremblement", "glitch", "noir_blanc", "rage", "sticker", "explosion", "impact", "media"}
TYPES_CALQUE = {"texte", "sticker", "explosion", "impact"}   # dessines par l'editeur, image par image
FPS_CALQUE = 30
COULEURS_FLASH = {"blanc": "white", "orange": "#FF8A1E", "rouge": "#FF2A1E"}
STICKERS = PROJETS / "stickers"
CALQUES = PROJETS / "calques"
EMOJI3D = ICI / "emoji3d"
POSITIONS = {"haut", "milieu", "bas"}
COULEURS = {"blanc": "white", "jaune": "#FFD23F", "rouge": "#FF4A3D", "vert": "#3DDC84"}


def sonde(p: Path) -> dict:
    r = subprocess.run(["ffprobe", "-v", "error", "-show_entries",
                        "format=duration:stream=codec_type,width,height,r_frame_rate",
                        "-of", "json", str(p)], capture_output=True, text=True,
                       creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    try:
        d = json.loads(r.stdout or "{}")
    except ValueError:
        d = {}
    info = {"duree": float(d.get("format", {}).get("duration") or 0), "largeur": 1920, "hauteur": 1080,
            "fps": 30.0, "audio": False, "pistes": 0}
    for s in d.get("streams", []):
        if s.get("codec_type") == "video" and s.get("width"):
            info["largeur"], info["hauteur"] = int(s["width"]), int(s["height"])
            try:
                n, dd = s.get("r_frame_rate", "30/1").split("/")
                info["fps"] = round(float(n) / float(dd), 3) or 30.0
            except (ValueError, ZeroDivisionError):
                pass
        if s.get("codec_type") == "audio":
            info["audio"] = True
            info["pistes"] += 1
    return info


def chemin_projet(zone: str, nom: str) -> Path:
    return PROJETS / f"{zone}__{nom}.json"


def _nombre(v, mini: float, maxi: float, defaut: float) -> float:
    try:
        x = float(v)
    except (TypeError, ValueError):
        return defaut
    if x != x:  # NaN
        return defaut
    return min(maxi, max(mini, x))


def valide_projet(pj: dict, info: dict) -> dict:
    """Ne garde que des valeurs sures (le projet vient du navigateur ou de l'IA)."""
    duree = info["duree"]
    segs = []
    for s in (pj.get("segments") or [])[:2000]:
        a = _nombre(s.get("debut"), 0, duree, 0)
        b = _nombre(s.get("fin"), 0, duree, duree)
        if b - a >= 0.05:
            segs.append({"debut": round(a, 3), "fin": round(b, 3), "vitesse": _nombre(s.get("vitesse"), 0.25, 4, 1)})
    segs.sort(key=lambda s: s["debut"])
    propres = []
    for s in segs:  # pas de chevauchement
        if propres and s["debut"] < propres[-1]["fin"]:
            s["debut"] = propres[-1]["fin"]
        if s["fin"] - s["debut"] >= 0.05:
            propres.append(s)
    effets = []
    for e in (pj.get("effets") or [])[:500]:
        t = e.get("type")
        if t not in TYPES_EFFET:
            continue
        x = {"id": str(e.get("id")) if re.fullmatch(r"[0-9a-f]{1,16}", str(e.get("id") or "")) else secrets.token_hex(4), "type": t,
             "debut": round(_nombre(e.get("debut"), 0, duree, 0), 3),
             "duree": round(_nombre(e.get("duree"), 0.2, 60, 2), 3)}
        if t == "zoom":
            x.update(force=_nombre(e.get("force"), 1.05, 3, 1.5), x=_nombre(e.get("x"), 0, 1, 0.5),
                     y=_nombre(e.get("y"), 0, 1, 0.5))
            pts = []  # suivi : le centre du zoom bouge (points [temps dans l'effet, x, y])
            for pt in (e.get("points") or [])[:200]:
                if isinstance(pt, (list, tuple)) and len(pt) == 3:
                    pts.append([round(_nombre(pt[0], 0, x["duree"], 0), 2), round(_nombre(pt[1], 0, 1, 0.5), 4),
                                round(_nombre(pt[2], 0, 1, 0.5), 4)])
            pts.sort()
            if pts:
                x["points"] = pts
        elif t == "flash":
            x.update(couleur=e.get("couleur") if e.get("couleur") in COULEURS_FLASH else "blanc")
        elif t == "tremblement":
            x.update(force=_nombre(e.get("force"), 0.2, 3, 1))
        elif t in ("glitch", "noir_blanc", "rage"):
            pass
        elif t == "sticker":
            em = str(e.get("emoji") or "").strip()[:8]
            if not em:
                continue
            x.update(emoji=em, x=_nombre(e.get("x"), 0, 1, 0.5), y=_nombre(e.get("y"), 0, 1, 0.5),
                     taille=_nombre(e.get("taille"), 0.05, 1, 0.35))
        elif t == "media":
            f = chemin_sur("memes", str(e.get("fichier") or ""))
            if not f:
                continue
            x.update(fichier=f.name, x=_nombre(e.get("x"), 0, 1, 0.5), y=_nombre(e.get("y"), 0, 1, 0.5),
                     taille=_nombre(e.get("taille"), 0.05, 1, 0.5), vert=bool(e.get("vert")), noir=bool(e.get("noir")), magenta=bool(e.get("magenta")),
                     cle=str(e.get("cle")) if re.fullmatch(r"#[0-9a-f]{6}", str(e.get("cle") or "")) else "",
                     tol=_nombre(e.get("tol"), 0.3, 2.5, 1),
                     son=e.get("son", True) is not False, volume=_nombre(e.get("volume"), 0, 2, 1),
                     decalage=_nombre(e.get("decalage"), 0, 36000, 0), opacite=_nombre(e.get("opacite"), 0.1, 1, 1))
        elif t in ("explosion", "impact"):
            x.update(x=_nombre(e.get("x"), 0, 1, 0.5), y=_nombre(e.get("y"), 0, 1, 0.5),
                     force=_nombre(e.get("force"), 0.3, 2, 1), son=e.get("son", True) is not False)
        else:
            txt = re.sub(r"[\x00-\x1f]", " ", str(e.get("texte") or "")).strip()[:80]
            if not txt:
                continue
            x.update(texte=txt, position=e.get("position") if e.get("position") in POSITIONS else "milieu",
                     couleur=e.get("couleur") if e.get("couleur") in COULEURS else "blanc",
                     style=e.get("style") if e.get("style") in ("relief", "simple", "neon") else "relief",
                     taille=_nombre(e.get("taille"), 0.3, 3, 1))
            if e.get("x") is not None and e.get("y") is not None:  # place a la souris
                x.update(x=_nombre(e.get("x"), 0, 1, 0.5), y=_nombre(e.get("y"), 0, 1, 0.5))
        effets.append(x)
    if len(pj.get("pistes") or []) != info.get("pistes", 0):
        pj = dict(pj, pistes=None)  # autre nombre de pistes (ex : son repris du derush) : reglages par defaut
    pistes = []
    for i in range(info.get("pistes", 0)):
        r = (pj.get("pistes") or [])[i] if i < len(pj.get("pistes") or []) else {}
        r = r if isinstance(r, dict) else {}
        pistes.append({"volume": _nombre(r.get("volume"), 0, 2, 1), "muet": bool(r.get("muet"))})
    if len(pistes) >= 3 and pj.get("pistes") and pj.get("pistes_v") != 2 \
            and not pistes[0]["muet"] and not (pistes[1]["muet"] and pistes[2]["muet"]):
        pistes[0]["muet"] = True  # ancien projet : « Tout le son » + micro/jeu = son en double (corrige une seule fois)
    if len(pistes) >= 3 and not pj.get("pistes"):
        pistes[0]["muet"] = True  # 1 = tout le son = micro + jeu : on mixe plutot 2 (micro) et 3 (jeu), reglables a part
    elif len(pistes) == 2 and not pj.get("pistes"):
        pistes[1]["muet"] = True  # piste 2 = micro seul, deja contenu dans la piste 1 (Streamlabs de Max)
    return {"version": 1, "segments": propres, "effets": effets, "pistes": pistes, "pistes_v": 2,
            "cible": round(_nombre(pj.get("cible"), 0, 36000, 0), 1), "accroche": _accroche(pj.get("accroche"), duree),
            "export": pj.get("export") if pj.get("export") in ("1440", "1080", "source") else "1440",
            "incruster": bool(pj.get("incruster")), "voirSt": pj.get("voirSt", True) is not False,
            "intro": _habillage(pj.get("intro")), "outro": _habillage(pj.get("outro"))}


def _accroche(x, duree: float) -> dict | None:
    if not isinstance(x, dict):
        return None
    a, b = _nombre(x.get("debut"), 0, duree, 0), _nombre(x.get("fin"), 0, duree, 0)
    return {"debut": round(a, 3), "fin": round(b, 3)} if 1 <= b - a <= 20 else None


def _habillage(x) -> str | None:
    """None = celle par defaut de Max ; "" = aucune ; sinon un fichier du dossier Intro Outro."""
    if x is None:
        return None
    x = str(x)
    return x if x and chemin_sur("intros", x) and Path(x).suffix.lower() in EXT_VIDEO else ""


def habillage_defaut() -> dict:
    try:
        d = json.loads((PROJETS / "intro_outro.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        d = {}
    return {k: (_habillage(d.get(k)) or "") for k in ("intro", "outro")}


def ecrit_habillage_defaut(intro, outro) -> dict:
    d = {"intro": _habillage(intro) or "", "outro": _habillage(outro) or ""}
    PROJETS.mkdir(parents=True, exist_ok=True)
    (PROJETS / "intro_outro.json").write_text(json.dumps(d, ensure_ascii=False), encoding="utf-8")
    return d


def habillage_de(pj: dict) -> tuple[Path | None, Path | None]:
    """Intro et outro choisies pour CETTE video. Rien n'est ajoute tout seul : par defaut, aucune."""
    sortie = []
    for k in ("intro", "outro"):
        x = pj.get(k)
        sortie.append(chemin_sur("intros", x) if x else None)
    return sortie[0], sortie[1]


def liste_intros() -> list[dict]:
    d = ZONES["intros"]
    if not d.is_dir():
        return []
    return [{"nom": f.name, "duree": round(sonde(f)["duree"], 2)}
            for f in sorted(d.iterdir(), key=lambda f: f.stat().st_mtime, reverse=True)
            if f.is_file() and f.suffix.lower() in EXT_VIDEO]


def source_son(p: Path) -> Path:
    """Video finale de l'usine (« _youtube », son deja mixe sur 1 piste) : on reprend les pistes separees
    (Tout le son / Micro / Jeu) du derush s'il a la meme duree. Sinon la video elle-meme."""
    base = re.sub(r"_(youtube|final|montage)[^.]*$", "", p.stem, flags=re.I)
    if base == p.stem:
        return p
    info = sonde(p)
    if info["pistes"] >= 2:
        return p
    for d in dict.fromkeys([p.parent, ZONES["pretes"], ZONES["apublier"]]):
        for e in (".mkv", ".mp4"):
            r = d / f"{base}_derush{e}"
            if r.exists():
                ir = sonde(r)
                if ir["pistes"] >= 2 and abs(ir["duree"] - info["duree"]) <= 2:
                    return r
    return p


def charge_projet(zone: str, nom: str) -> tuple[dict, dict] | None:
    p = chemin_sur(zone, nom)
    if not p:
        return None
    info = sonde(p)
    son = source_son(p)
    if son != p:
        info.update(pistes=sonde(son)["pistes"], audio=True, son_de=son.name)
    fichier = chemin_projet(zone, nom)
    try:
        pj = json.loads(fichier.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        pj = {"segments": [{"debut": 0, "fin": info["duree"], "vitesse": 1}], "effets": []}
    return valide_projet(pj, info), info


def sauve_projet(zone: str, nom: str, pj: dict) -> dict | None:
    p = chemin_sur(zone, nom)
    if not p:
        return None
    propre = valide_projet(pj, sonde(p))
    PROJETS.mkdir(parents=True, exist_ok=True)
    tmp = chemin_projet(zone, nom).with_suffix(".tmp")
    tmp.write_text(json.dumps(propre, ensure_ascii=False, indent=1), encoding="utf-8")
    tmp.replace(chemin_projet(zone, nom))
    return propre


def transcription_de(zone: str, nom: str, limite: int = 60000) -> str:
    """Sous-titres de la video (s'il y en a) au format 'secondes texte'."""
    p = chemin_sur(zone, nom)
    if not p:
        return ""
    srt = srt_de(p)
    if not srt.exists():
        return ""
    lignes = []
    for bloc in re.split(r"\n\s*\n", srt.read_text(encoding="utf-8", errors="replace").strip()):
        l = bloc.split("\n")
        idx = next((i for i, x in enumerate(l) if "-->" in x), None)
        if idx is None:
            continue
        m = re.match(r"(\d+):(\d+):(\d+)[,.](\d+)", l[idx].strip())
        if m:
            t = int(m[1]) * 3600 + int(m[2]) * 60 + int(m[3]) + int(m[4]) / 1000
            lignes.append(f"{t:.1f} {' '.join(l[idx + 1:])}")
    return "\n".join(lignes)[:limite]


SCHEMA_ACTIONS = {
    "type": "object",
    "properties": {
        "reponse": {"type": "string"},
        "actions": {"type": "array", "items": {"type": "object", "properties": {
            "type": {"type": "string", "enum": ["couper", "zoom", "texte", "vitesse", "garder", "explosion",
                                                "flash", "tremblement", "glitch", "noir_blanc", "rage", "emoji", "impact", "meme"]},
            "fichier": {"type": "string"}, "taille": {"type": "number"},
            "emoji": {"type": "string"},
            "debut": {"type": "number"}, "fin": {"type": "number"}, "duree": {"type": "number"},
            "texte": {"type": "string"}, "position": {"type": "string", "enum": ["haut", "milieu", "bas"]},
            "couleur": {"type": "string", "enum": ["blanc", "jaune", "rouge", "vert", "orange"]},
            "force": {"type": "number"}, "x": {"type": "number"}, "y": {"type": "number"},
            "facteur": {"type": "number"}}, "required": ["type"]}},
    },
    "required": ["reponse", "actions"],
}


def valide_actions(actions: list, duree: float) -> list[dict]:
    sortie = []
    for a in (actions or [])[:40]:
        t = a.get("type")
        if t in ("couper", "vitesse", "garder"):
            d = _nombre(a.get("debut"), 0, duree, -1)
            f = _nombre(a.get("fin"), 0, duree, -1)
            if d < 0 or f <= d:
                continue
            x = {"type": t, "debut": round(d, 2), "fin": round(f, 2)}
            if t == "vitesse":
                x["facteur"] = _nombre(a.get("facteur"), 0.25, 4, 1)
            sortie.append(x)
        elif t == "zoom":
            d = _nombre(a.get("debut"), 0, duree, -1)
            if d < 0:
                continue
            sortie.append({"type": "zoom", "debut": round(d, 2), "duree": _nombre(a.get("duree"), 0.3, 20, 2),
                           "force": _nombre(a.get("force"), 1.05, 3, 1.5), "x": _nombre(a.get("x"), 0, 1, 0.5),
                           "y": _nombre(a.get("y"), 0, 1, 0.5)})
        elif t == "meme":
            d = _nombre(a.get("debut"), 0, duree, -1)
            f = chemin_sur("memes", str(a.get("fichier") or ""))
            if d < 0 or not f:
                continue
            sortie.append({"type": "meme", "debut": round(d, 2), "duree": _nombre(a.get("duree"), 0.3, 20, 2.5),
                           "fichier": f.name, "x": _nombre(a.get("x"), 0, 1, 0.5), "y": _nombre(a.get("y"), 0, 1, 0.5),
                           "taille": _nombre(a.get("taille"), 0.1, 1, 0.55)})
        elif t in ("explosion", "flash", "tremblement", "glitch", "noir_blanc", "rage", "emoji", "impact"):
            d = _nombre(a.get("debut"), 0, duree, -1)
            if d < 0:
                continue
            defaut = {"explosion": 1.6, "flash": 0.3, "tremblement": 0.8, "glitch": 1, "noir_blanc": 2, "rage": 2, "emoji": 1.5,
                      "impact": 0.6}[t]
            x = {"type": t, "debut": round(d, 2), "duree": _nombre(a.get("duree"), 0.1, 20, defaut)}
            if t in ("explosion", "emoji", "impact"):
                x.update(x=_nombre(a.get("x"), 0, 1, 0.5), y=_nombre(a.get("y"), 0, 1, 0.5))
            if t == "emoji":
                em = str(a.get("emoji") or "").strip()[:8]
                if not em or any(c.isalnum() for c in em):
                    continue
                x["emoji"] = em
            if t == "flash":
                x["couleur"] = a.get("couleur") if a.get("couleur") in COULEURS_FLASH else "blanc"
            if t == "tremblement":
                x["force"] = _nombre(a.get("force"), 0.2, 3, 1)
            sortie.append(x)
        elif t == "texte":
            d = _nombre(a.get("debut"), 0, duree, -1)
            txt = re.sub(r"[\x00-\x1f]", " ", str(a.get("texte") or "")).strip()[:80]
            if d < 0 or not txt:
                continue
            sortie.append({"type": "texte", "debut": round(d, 2), "duree": _nombre(a.get("duree"), 0.3, 20, 2),
                           "texte": txt, "position": a.get("position") if a.get("position") in POSITIONS else "milieu",
                           "couleur": a.get("couleur") if a.get("couleur") in COULEURS else "blanc"})
    return sortie


def demande_ia(zone: str, nom: str, message: str, projet: dict, t_courant: float) -> dict:
    ch = charge_projet(zone, nom)
    if not ch:
        return {"ok": False, "reponse": "Vidéo introuvable."}
    _, info = ch
    duree = info["duree"]
    garde = sum((s["fin"] - s["debut"]) / s["vitesse"] for s in projet.get("segments", []))
    cible = _nombre(projet.get("cible"), 0, 36000, 0)
    consigne = (
        "Tu es l'assistant de montage d'un jeune YouTubeur gaming (chaine DarkTomato). "
        "Il te demande des modifications sur sa video. Tu reponds en JSON : 'reponse' = une phrase courte "
        "et sympa en francais qui dit ce que tu as fait (ou pourquoi tu ne peux pas), 'actions' = la liste "
        "des modifications. Tu n'as QUE ces actions :\n"
        "- couper {debut, fin} : retire ce passage\n"
        "- garder {debut, fin} : remet un passage retire\n"
        "- vitesse {debut, fin, facteur} : 0.5 = ralenti, 2 = accelere (0.25 a 4)\n"
        "- zoom {debut, duree, force, x, y} : force 1.2 a 2.5 ; x et y de 0 a 1 = centre du zoom "
        "(0.5/0.5 = milieu)\n"
        "- texte {debut, duree, texte, position (haut/milieu/bas), couleur (blanc/jaune/rouge/vert)} : "
        "texte court a l'ecran, en MAJUSCULES pour les reactions\n"
        "- explosion {debut, duree, x, y} : flash orange + tremblement + gros 💥 a l'endroit x/y (0 a 1)\n"
        "- flash {debut, duree, couleur (blanc/orange/rouge)} : eclair a l'ecran (duree 0.2 a 0.5)\n"
        "- tremblement {debut, duree, force} : l'image tremble (force 0.5 a 2)\n"
        "- glitch {debut, duree} : image qui bug (couleurs decalees)\n"
        "- noir_blanc {debut, duree}\n"
        "- rage {debut, duree} : bords rouges qui pulsent\n"
        "- emoji {debut, duree, emoji, x, y} : un emoji 3D anime pose sur la video (un seul emoji)\n"
        "- impact {debut, duree, x, y} : lignes de vitesse facon manga, pour un coup ou une surprise\n"
        "- meme {debut, duree, fichier, x, y, taille} : pose un des memes de Max (fichier = un nom EXACT de la liste "
        "ci-dessous ; taille 1 = toute la hauteur ; choisis le meme dont le nom colle au moment)\n"
        "Tu peux combiner plusieurs actions pour une demande.\n"
        "Tous les temps sont en SECONDES depuis le debut de la video d'origine. "
        "Si la demande ne correspond a aucune action, actions = [] et explique gentiment. "
        "N'invente pas de moment : appuie-toi sur la transcription et sur le temps courant.\n\n"
        f"Duree de la video d'origine : {duree:.1f} s. Duree actuelle apres coupes : {garde:.1f} s. "
        + (f"Duree finale visee : {cible:.0f} s. " if cible else "")
        + f"Le lecteur est a {t_courant:.1f} s.\n"
        f"Passages gardes actuellement : {json.dumps(projet.get('segments', [])[:200])}\n"
        f"Moments les plus forts au son (secondes) : {pics_forts(zone, nom, duree)}\n"
        f"Memes de Max : {', '.join(m['nom'] for m in liste_memes()[:80]) or '(aucun)'}\n"
        f"Transcription (secondes texte) :\n{transcription_de(zone, nom) or '(pas de sous-titres)'}\n\n"
        f"Demande : {message[:500]}"
    )
    corps = {"model": "qwen3.5:9b", "stream": False, "format": SCHEMA_ACTIONS, "think": False,
             "options": {"num_ctx": 32768, "temperature": 0.3},
             "messages": [{"role": "user", "content": consigne}]}
    if os.environ.get("STUDIO_IA_FAUSSE"):  # essais sans Ollama
        rep = json.loads(os.environ["STUDIO_IA_FAUSSE"])
    else:
        try:
            req = urllib.request.Request("http://127.0.0.1:11434/api/chat", method="POST",
                                         data=json.dumps(corps).encode(), headers={"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=600) as r:
                rep = json.loads(json.load(r)["message"]["content"])
        except Exception as e:
            return {"ok": False, "reponse": f"L'IA locale ne répond pas ({e.__class__.__name__}). Ollama est-il lancé ?"}
    return {"ok": True, "reponse": str(rep.get("reponse", ""))[:500],
            "actions": valide_actions(rep.get("actions", []), duree)}


def _srt_temps(h: str) -> float:
    m = re.match(r"\s*(\d+):(\d+):(\d+)[,.](\d+)", h)
    return int(m[1]) * 3600 + int(m[2]) * 60 + int(m[3]) + int(m[4][:3].ljust(3, "0")) / 1000 if m else 0.0


def _srt_ecrit(t: float) -> str:
    ms = int(round(max(0.0, t) * 1000))
    return f"{ms // 3600000:02d}:{ms // 60000 % 60:02d}:{ms // 1000 % 60:02d},{ms % 1000:03d}"


def srt_de(p: Path) -> Path:
    """Sous-titres d'une video : les siens, sinon ceux du derush de l'usine s'ils sont cales sur la meme duree."""
    propre = p.with_suffix(".srt")
    if propre.exists():
        return propre
    base = re.sub(r"_(youtube|final|montage)[^.]*$", "", p.stem, flags=re.I)
    if base == p.stem:
        return propre
    for d in dict.fromkeys([p.parent, ZONES["pretes"], ZONES["apublier"]]):
        srt = d / f"{base}_derush.srt"
        if not srt.exists():
            continue
        duree = sonde(p)["duree"]
        rushs = [d / f"{base}_derush{e}" for e in (".mkv", ".mp4")]
        ref = next((r for r in rushs if r.exists()), None)
        if ref:
            if abs(sonde(ref)["duree"] - duree) <= 2:
                return srt
        else:
            fins = re.findall(r"-->\s*([\d:,.]+)", srt.read_text(encoding="utf-8", errors="replace"))
            if fins and _srt_temps(fins[-1]) <= duree + 2:
                return srt
    return propre


def lit_soustitres(zone: str, nom: str) -> list[dict] | None:
    p = chemin_sur(zone, nom)
    if not p:
        return None
    srt = srt_de(p)
    if not srt.exists():
        return []
    sortie = []
    for bloc in re.split(r"\n\s*\n", srt.read_text(encoding="utf-8", errors="replace").replace("\r\n", "\n").strip()):
        l = bloc.split("\n")
        idx = next((i for i, x in enumerate(l) if "-->" in x), None)
        if idx is None:
            continue
        a, b = l[idx].split("-->")[:2]
        texte = re.sub(r"<[^>]+>", "", " ".join(l[idx + 1:])).strip()
        if texte:
            sortie.append({"debut": round(_srt_temps(a), 3), "fin": round(_srt_temps(b), 3), "texte": texte})
    return sortie


def ecrit_soustitres(zone: str, nom: str, liste: list) -> bool:
    p = chemin_sur(zone, nom)
    if not p:
        return False
    duree = sonde(p)["duree"] or 36000
    propres = []
    for x in (liste or [])[:20000]:
        if not isinstance(x, dict):
            continue
        a = _nombre(x.get("debut"), 0, duree, -1)
        b = _nombre(x.get("fin"), 0, duree, -1)
        t = re.sub(r"[\x00-\x1f<>]", " ", str(x.get("texte") or "")).strip()[:200]
        if a >= 0 and b > a and t:
            propres.append((a, b, t))
    propres.sort()
    srt = p.with_suffix(".srt")
    sauvegarde = p.with_suffix(".srt.orig")
    if srt.exists() and not sauvegarde.exists():  # la version de Whisper est gardee une fois
        sauvegarde.write_bytes(srt.read_bytes())
    texte = "\n\n".join(f"{i}\n{_srt_ecrit(a)} --> {_srt_ecrit(b)}\n{t}" for i, (a, b, t) in enumerate(propres, 1))
    tmp = srt.with_suffix(".srt.tmp")
    tmp.write_text(texte + "\n", encoding="utf-8")
    tmp.replace(srt)
    return True


def ajoute_correction(faux: str, bon: str) -> bool:
    if "=>" in str(faux) or "=>" in str(bon):
        return False
    faux, bon = (re.sub(r"[\x00-\x1f]", " ", str(x)).strip()[:60] for x in (faux, bon))
    if not faux or not bon or faux.lower() == bon.lower() or faux.startswith("#"):
        return False
    f = ICI / "corrections.txt"
    deja = f.read_text(encoding="utf-8") if f.exists() else ""
    if f"{faux} => {bon}" in deja:
        return True
    with open(f, "a", encoding="utf-8") as h:
        h.write(("" if deja.endswith("\n") or not deja else "\n") + f"{faux} => {bon}\n")
    return True


def liste_memes() -> list[dict]:
    d = ZONES["memes"]
    if not d.is_dir():
        return []
    cache = PROJETS / "memes_infos.json"
    try:
        infos = json.loads(cache.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        infos = {}
    change = False
    sortie = []
    for f in sorted(d.iterdir(), key=lambda f: f.stat().st_mtime, reverse=True):
        ext = f.suffix.lower()
        if not f.is_file() or ext not in EXT_IMAGE | EXT_VIDEO:
            continue
        x = {"nom": f.name, "type": "gif" if ext == ".gif" else "image" if ext in EXT_IMAGE else "video",
             "taille": f.stat().st_size}
        if x["type"] != "image":
            cle = f"{f.name}|{f.stat().st_mtime}"
            if cle not in infos:
                i = sonde(f)
                infos[cle] = {"duree": i["duree"], "audio": i["audio"]}
                change = True
            x.update(infos[cle])
        sortie.append(x)
    if change:
        PROJETS.mkdir(parents=True, exist_ok=True)
        cache.write_text(json.dumps(infos), encoding="utf-8")
    return sortie[:300]


def depose_meme(nom: str, flux, longueur: int, zone: str = "memes") -> str | None:
    nom = re.sub(r"[^\w\- .()]", "_", Path(nom).name)[:80].strip(" .") or "meme"
    permis = EXT_VIDEO if zone == "intros" else EXT_IMAGE | EXT_VIDEO
    if Path(nom).suffix.lower() not in permis or longueur > (2_000_000_000 if zone == "intros" else 500_000_000):
        return None
    d = ZONES[zone]
    d.mkdir(parents=True, exist_ok=True)
    dest, k = d / nom, 1
    while dest.exists():
        dest = d / f"{Path(nom).stem}_{k}{Path(nom).suffix}"
        k += 1
    tmp = dest.with_suffix(dest.suffix + ".partiel")
    reste = longueur
    with open(tmp, "wb") as f:
        while reste > 0:
            bloc = flux.read(min(1 << 20, reste))
            if not bloc:
                break
            f.write(bloc)
            reste -= len(bloc)
    if reste:
        tmp.unlink(missing_ok=True)
        return None
    tmp.replace(dest)
    return dest.name


def piste_audio(zone: str, nom: str, piste: int) -> Path | None:
    """Une piste audio seule (pour que l'editeur mixe les pistes en direct), gardee en cache."""
    p = chemin_sur(zone, nom)
    if not p:
        return None
    son = source_son(p)
    marque = ".d" if son != p else ""
    dossier = PROJETS / "pistes"
    cache = dossier / f"{zone}__{nom}{marque}.p{piste}.m4a"
    try:
        if cache.stat().st_mtime >= max(p.stat().st_mtime, son.stat().st_mtime):
            return cache
    except OSError:
        pass
    dossier.mkdir(parents=True, exist_ok=True)
    tmp = dossier / f"{zone}__{nom}.p{piste}.tmp.m4a"
    r = subprocess.run(["ffmpeg", "-v", "error", "-y", "-i", str(son), "-map", f"0:a:{piste}", "-vn", "-c:a", "aac",
                        "-b:a", "160k", "-movflags", "+faststart", str(tmp)],
                       creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    if r.returncode != 0 or not tmp.exists():
        return None
    tmp.replace(cache)
    return cache


def onde(zone: str, nom: str, piste: int, points: int = 4000) -> list[float] | None:
    """Enveloppe du son d'une piste (0..1), mise en cache dans Pretes/projets."""
    p = chemin_sur(zone, nom)
    if not p:
        return None
    son = source_son(p)
    cache = PROJETS / f"{zone}__{nom}{'.d' if son != p else ''}.onde{piste}.json"
    try:
        if cache.stat().st_mtime >= max(p.stat().st_mtime, son.stat().st_mtime):
            return json.loads(cache.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        pass
    r = subprocess.run(["ffmpeg", "-v", "error", "-i", str(son), "-map", f"0:a:{piste}", "-ac", "1", "-ar", "400",
                        "-f", "s16le", "-"], capture_output=True, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    ech = memoryview(r.stdout).cast("h") if len(r.stdout) >= 2 else []
    if not len(ech):
        return []
    taille = max(1, len(ech) // points)
    pics = [max(abs(min(ech[i:i + taille])), abs(max(ech[i:i + taille]))) / 32768
            for i in range(0, len(ech) - taille + 1, taille)]
    haut = max(pics) or 1
    pics = [round(x / haut, 3) for x in pics]
    PROJETS.mkdir(parents=True, exist_ok=True)
    cache.write_text(json.dumps(pics), encoding="utf-8")
    return pics


def _carte3d() -> dict:
    try:
        return json.loads((ICI / "emoji3d.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def emoji3d(em: str) -> Path | None:
    """Image 3D (Fluent Emoji de Microsoft, licence MIT), telechargee une fois puis gardee."""
    chemin = _carte3d().get(em.replace("\ufe0f", ""))
    if not chemin or ".." in chemin:
        return None
    import hashlib
    cache = EMOJI3D / (hashlib.sha1(chemin.encode()).hexdigest() + ".png")
    if cache.exists():
        return cache
    from urllib.parse import quote
    for base in ("https://cdn.jsdelivr.net/gh/microsoft/fluentui-emoji@main/assets/",
                 "https://raw.githubusercontent.com/microsoft/fluentui-emoji/main/assets/"):
        try:
            with urllib.request.urlopen(base + quote(chemin), timeout=15) as r:
                donnees = r.read(3_000_000)
            if donnees.startswith(b"\x89PNG"):
                EMOJI3D.mkdir(parents=True, exist_ok=True)
                cache.write_bytes(donnees)
                return cache
        except Exception:
            continue
    return None


def sauve_calque(zone: str, nom: str, cle: str, depart: int, images: list) -> bool:
    import base64
    if not chemin_sur(zone, nom) or not re.fullmatch(r"[0-9a-f]{1,16}", cle or ""):
        return False
    dossier = CALQUES / f"{zone}__{nom}" / cle
    if depart == 0 and dossier.exists():
        for f in dossier.glob("f*.png"):
            f.unlink()
    dossier.mkdir(parents=True, exist_ok=True)
    for k, b64 in enumerate(images[:60]):
        try:
            d = base64.b64decode(str(b64).split(",", 1)[-1], validate=True)
        except (ValueError, TypeError):
            return False
        if not d.startswith(b"\x89PNG") or len(d) > 12_000_000 or not 0 <= depart + k < 20000:
            return False
        (dossier / f"f{depart + k:05d}.png").write_bytes(d)
    return True


def sauve_sticker(b64: str) -> str | None:
    import base64
    import hashlib
    try:
        donnees = base64.b64decode(b64.split(",", 1)[-1], validate=True)
    except (ValueError, TypeError):
        return None
    if not donnees.startswith(b"\x89PNG\r\n\x1a\n") or len(donnees) > 2_000_000:  # PNG seulement
        return None
    nom = hashlib.sha1(donnees).hexdigest() + ".png"
    STICKERS.mkdir(parents=True, exist_ok=True)
    (STICKERS / nom).write_bytes(donnees)
    return nom


def sauve_miniature(zone: str, nom: str, b64: str) -> str | None:
    import base64
    if not chemin_sur(zone, nom):
        return None
    try:
        donnees = base64.b64decode(b64.split(",", 1)[-1], validate=True)
    except (ValueError, TypeError):
        return None
    if not donnees.startswith(b"\xff\xd8\xff") or len(donnees) > 8_000_000:  # JPEG seulement
        return None
    dossier = ZONES["pretes"] / "Miniatures"
    dossier.mkdir(parents=True, exist_ok=True)
    base = re.sub(r"_(derush|monte|short\d*)$", "", Path(nom).stem)
    n = 1
    while (dossier / f"{base}_miniature{n}.jpg").exists():
        n += 1
    (dossier / f"{base}_miniature{n}.jpg").write_bytes(donnees)
    return f"{base}_miniature{n}.jpg"


def pics_forts(zone: str, nom: str, duree: float, n: int = 15) -> str:
    try:
        an = analyse_son(zone, nom)
    except Exception:  # noqa: BLE001
        an = None
    if not an:
        return "(inconnus)"
    o = an["lisse"]
    pris: list[float] = []
    for i in sorted(range(len(o)), key=lambda i: o[i], reverse=True):
        t = i * PAS_SON
        if all(abs(t - p) > 8 for p in pris):
            pris.append(t)
        if len(pris) >= n:
            break
    return ", ".join(f"{t:.1f}" for t in sorted(pris))


def texte_pour_titres(zone: str, nom: str, limite: int = 24000) -> str:
    """Ce que Max dit dans TOUTE la video, en lignes « m:ss texte », avec les moments ou il reagit le plus."""
    a, b, z, n = 0.0, 1e9, zone, nom
    if zone == "shorts":
        i = info_short_usine(nom)
        if not i:
            return ""
        z, n, a, b = "pretes", i["derush"], i["debut"], i["fin"]
    lignes: list[list] = []
    for x in lit_soustitres(z, n) or []:
        if x["fin"] <= a or x["debut"] >= b:
            continue
        if lignes and x["debut"] - lignes[-1][0] < 20:
            lignes[-1][1] += " " + x["texte"]
        else:
            lignes.append([x["debut"], x["texte"]])
    if not lignes:
        return ""
    txt = [f"{int(t // 60)}:{int(t % 60):02d} {x}" for t, x in lignes]
    trop = sum(len(x) + 1 for x in txt) / limite
    if trop > 1:  # tres longue video : on raccourcit chaque ligne, jamais la fin de la video
        txt = [x[:max(20, int(len(x) / trop))] for x in txt]
    if zone != "shorts":
        forts = pics_forts(z, n, 0, 8)
        if forts[0] != "(":
            txt.append("Moments où il réagit le plus fort : " + ", ".join(
                f"{int(float(t) // 60)}:{int(float(t) % 60):02d}" for t in forts.split(", ")))
    return "\n".join(txt)


def police() -> str:
    for f in (r"C:\Windows\Fonts\arialbd.ttf", r"C:\Windows\Fonts\segoeuib.ttf",
              "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"):
        if Path(f).exists():
            return f.replace("\\", "/").replace(":", "\\:")
    return ""


def tomate_usine() -> tuple[int, int, int, int]:
    """Position de la cam tomate, lue dans usine.py (meme reglage que les Shorts de l'usine)."""
    try:
        m = re.search(r"^TOMATE\s*=\s*\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", USINE.read_text(encoding="utf-8"), re.M)
        if m:
            return tuple(int(x) for x in m.groups())
    except OSError:
        pass
    return (390, 820, 260, 260)


def commande_export(zone: str, nom: str, short: dict | None = None, publication: bool = False,
                    habiller: bool = False) -> tuple[list[str], Path, Path] | None:
    ch = charge_projet(zone, nom)
    if not ch:
        return None
    pj, info = ch
    src = chemin_sur(zone, nom)
    segs = pj["segments"]
    if short:  # « En faire un Short » : seulement le passage choisi, montage de l'editeur compris
        a, b = short["debut"], short["fin"]
        segs = [dict(x, debut=max(x["debut"], a), fin=min(x["fin"], b)) for x in segs if x["fin"] > a + 0.05 and x["debut"] < b - 0.05]
    if not segs:
        return None
    accroche = pj.get("accroche") if habiller and not short else None
    if accroche:  # l'accroche est un morceau de plus, lu en premier (effets et sous-titres compris)
        segs = [dict(accroche, vitesse=1)] + segs
    W, H, fps = info["largeur"], info["hauteur"], info["fps"]
    travail_dir = PROJETS / "_export"
    travail_dir.mkdir(parents=True, exist_ok=True)
    chaine = "[0:v]"
    filtres = []
    zooms = [e for e in pj["effets"] if e["type"] == "zoom"]
    if zooms:
        def fen(e):  # 0 -> 1 -> 0 avec rampes de 0,3 s
            a, b = e["debut"], e["debut"] + e["duree"]
            return f"clip((it-{a})/0.3,0,1)*clip(({b}-it)/0.3,0,1)"
        z = "1+" + "+".join(f"{e['force'] - 1:.3f}*{fen(e)}" for e in zooms)
        def suivi(e, k):  # position (k=1 : x, k=2 : y) interpolee entre les points du suivi
            pts = e.get("points") or []
            if not pts:
                return f"{e['x' if k == 1 else 'y']:.4f}"
            expr = f"{pts[-1][k]:.4f}"
            for a, b in reversed(list(zip(pts, pts[1:]))):
                ta, tb = e["debut"] + a[0], e["debut"] + b[0]
                pente = (b[k] - a[k]) / max(0.01, tb - ta)
                expr = f"if(lt(it,{tb:.3f}),{a[k]:.4f}+{pente:.5f}*(it-{ta:.3f}),{expr})"
            return f"if(lt(it,{e['debut'] + pts[0][0]:.3f}),{pts[0][k]:.4f},{expr})"
        cx = "+".join(f"({suivi(e, 1)})*{fen(e)}" for e in zooms)
        cy = "+".join(f"({suivi(e, 2)})*{fen(e)}" for e in zooms)
        somme = "+".join(fen(e) for e in zooms)
        filtres.append(f"{chaine}zoompan=z='{z}':x='(iw-iw/zoom)*({cx}+0.5*(1-min(1,{somme})))'"
                       f":y='(ih-ih/zoom)*({cy}+0.5*(1-min(1,{somme})))':d=1:s={W}x{H}:fps={fps}[vz]")
        chaine = "[vz]"
    def entre(e):
        return f"between(t,{e['debut']},{e['debut'] + e['duree']})"
    tremb = [e for e in pj["effets"] if e["type"] == "tremblement"]
    if tremb:
        amp = "+".join(f"{e['force']:.2f}*{entre(e)}" for e in tremb)
        filtres.append(f"{chaine}scale={W + 2 * round(W * 0.03)}:{H + 2 * round(H * 0.03)},"
                       f"crop={W}:{H}:x='{round(W * 0.03)}+{W * 0.012:.1f}*({amp})*sin(t*57)':"
                       f"y='{round(H * 0.03)}+{H * 0.012:.1f}*({amp})*cos(t*43)'[vtr]")
        chaine = "[vtr]"
    k = 0
    for e in pj["effets"]:
        if e["type"] == "glitch":
            filtres.append(f"{chaine}rgbashift=rh=-{max(4, W // 160)}:bh={max(4, W // 160)}:enable='{entre(e)}'[vg{k}]")
        elif e["type"] == "noir_blanc":
            filtres.append(f"{chaine}hue=s=0:enable='{entre(e)}'[vg{k}]")
        elif e["type"] == "rage":
            filtres.append(f"{chaine}vignette=angle=PI/3.2:enable='{entre(e)}',"
                           f"drawbox=x=0:y=0:w=iw:h=ih:color=red@0.18:t=fill:enable='{entre(e)}'[vg{k}]")
        elif e["type"] == "flash":
            c = COULEURS_FLASH[e["couleur"]]
            a, d = e["debut"], e["duree"]
            filtres.append(f"{chaine}drawbox=x=0:y=0:w=iw:h=ih:color={c}@0.85:t=fill:enable='between(t,{a},{a + d / 2})',"
                           f"drawbox=x=0:y=0:w=iw:h=ih:color={c}@0.4:t=fill:enable='between(t,{a + d / 2},{a + d})'[vg{k}]")
        else:
            continue
        chaine = f"[vg{k}]"
        k += 1
    medias = [e for e in pj["effets"] if e["type"] == "media" and chemin_sur("memes", e["fichier"])]
    sons_medias = []
    booms = [e for e in pj["effets"] if e["type"] == "explosion" and e.get("son", True)] if info["audio"] else []
    entrees_booms = []
    for e in booms:  # « boum » grave : bruit brun, passe-bas, attaque seche, longue queue
        entrees_booms += ["-f", "lavfi", "-i", "anoisesrc=d=1.6:c=brown:a=1:r=48000,lowpass=f=140,lowpass=f=140,"
                          "afade=t=in:d=0.008,afade=t=out:st=0.06:d=1.5:curve=exp,volume=6,aformat=channel_layouts=stereo"]
    # Calques dessines image par image par l'editeur (explosion, emoji 3D, texte en relief, impact)
    entrees_calques = []
    k_entree = 1
    for e in medias:  # memes de Videos\\Memes : place, fond vert enleve, son garde
        f = chemin_sur("memes", e["fichier"])
        ext = f.suffix.lower()
        taille = max(8, round(H * e["taille"]))
        if ext in EXT_IMAGE and ext != ".gif":
            entrees_calques += ["-loop", "1", "-framerate", str(FPS_CALQUE), "-t", f"{e['duree']:.3f}", "-i", str(f)]
        else:
            entrees_calques += (["-ignore_loop", "0"] if ext == ".gif" else ["-stream_loop", "-1"]) \
                + ["-ss", f"{e['decalage']:.3f}", "-t", f"{e['duree']:.3f}", "-i", str(f)]
            if ext != ".gif" and e["son"] and e["volume"] > 0 and info["audio"] and sonde(f)["audio"]:
                sons_medias.append((k_entree, e))
        tol = e.get("tol", 1)
        cle = f",colorkey=0x00FF00:{min(0.9, 0.32 * tol):.3f}:{min(0.5, 0.12 * tol):.3f}" if e["vert"] else ""
        if e.get("magenta"):
            cle += f",colorkey=0xFF00FF:{min(0.9, 0.3 * tol):.3f}:{min(0.5, 0.1 * tol):.3f}"
        if e.get("cle"):  # fond uni detecte dans les coins (blanc, gris, bleu...)
            cle += f",format=rgba,colorkey=0x{e['cle'][1:]}:{min(0.9, 0.16 * tol):.3f}:{min(0.5, 0.08 * tol):.3f}"
        if e.get("noir"):  # le noir devient transparent, la lumiere reste : rendu proche du mode « ecran »
            m = "max(r(X,Y),max(g(X,Y),b(X,Y)))"
            bord = "min(1,X/(0.12*W))*min(1,(W-1-X)/(0.12*W))*min(1,Y/(0.12*H))*min(1,(H-1-Y)/(0.12*H))"  # bords adoucis
            a = f"min(255,1.9*max(0,{m}-26))*{bord}"  # le « noir » d'une video vaut ~16 : sous 26, totalement transparent
            ac = f"min(255,1.9*max(0,{m}-26))"  # (sans les bords : sert a retrouver la couleur)
            cle += (f",format=gbrap,geq=r='min(255,r(X,Y)*255/max(1,{ac}))':g='min(255,g(X,Y)*255/max(1,{ac}))'"
                    f":b='min(255,b(X,Y)*255/max(1,{ac}))':a='{a}'")
        if e.get("opacite", 1) < 1:  # on voit la video a travers le meme
            cle += f",format=rgba,colorchannelmixer=aa={e['opacite']:.2f}"
        filtres.append(f"[{k_entree}:v]scale=-2:{taille},format=rgba{cle},setpts=PTS-STARTPTS+{e['debut']}/TB[md{k_entree}]")
        filtres.append(f"{chaine}[md{k_entree}]overlay=x={W * e['x']:.0f}-overlay_w/2:y={H * e['y']:.0f}-overlay_h/2"
                       f":eof_action=pass:format=auto[vm{k_entree}]")
        chaine = f"[vm{k_entree}]"
        k_entree += 1
    for e in pj["effets"]:
        if e["type"] not in TYPES_CALQUE:
            continue
        dossier_c = CALQUES / f"{zone}__{nom}" / e["id"]
        if not (dossier_c / "f00000.png").exists():
            continue
        entrees_calques += ["-framerate", str(FPS_CALQUE), "-i", str(dossier_c / "f%05d.png")]
        filtres.append(f"[{k_entree}:v]format=rgba,scale={W}:{H},setpts=PTS-STARTPTS+{e['debut']}/TB[cq{k_entree}]")
        filtres.append(f"{chaine}[cq{k_entree}]overlay=0:0:eof_action=pass:format=auto[vc{k_entree}]")
        chaine = f"[vc{k_entree}]"
        k_entree += 1
    srt = srt_de(src)
    if short:  # mise en page verticale 1080x1920, appliquee avant les coupes (elle ne depend pas du temps)
        if short.get("mise") == "tomate":
            x, y, w, h = tomate_usine()
            haut, bw = 600, 600
            bh = round(bw * haut / 1080)
            bx = min(max(0, x + w // 2 - bw // 2), 1920 - bw)
            by = min(max(0, y + h // 2 - bh // 2), 1080 - bh)
            jh = 1920 - haut
            jw = round(1080 * 1080 / jh) // 2 * 2
            gx = (1920 - jw) // 2
            filtres.append(f"{chaine}scale=1920:1080,setsar=1,split=2[sb][sc];[sb]crop={bw}:{bh}:{bx}:{by},scale=1080:{haut}[stom];"
                           f"[sc]split[sg0][sg1];[sg1]crop={w}:{h}:{x}:{y},boxblur=25:3[scache];"
                           f"[sg0][scache]overlay={x}:{y},crop={jw}:1080:{gx}:0,scale=1080:{jh}[sjeu];[stom][sjeu]vstack=inputs=2[svert]")
        else:
            filtres.append(f"{chaine}scale=1920:1080,setsar=1,crop=608:1080:656:0,scale=1080:1920:flags=lanczos[svert]")
        chaine = "[svert]"
        if short.get("soustitres") and srt.exists():
            texte = srt.read_text(encoding="utf-8", errors="replace")
            if short.get("mot"):
                motif = re.compile(r"(?<![\w'])" + re.escape(short["mot"]) + r"(?![\w'])", re.I)
                texte = "\n".join(l if "-->" in l or l.strip().isdigit() else
                                  motif.sub(lambda m: f'<font color="#FFD200">{m.group(0).upper()}</font>', l)
                                  for l in texte.split("\n"))
            (travail_dir / "soustitres.srt").write_text(texte, encoding="utf-8")
            style = ("Fontname=Arial,Fontsize=13,Bold=1,PrimaryColour=&H00FFFFFF,OutlineColour=&H00000000,"
                     "BorderStyle=1,Outline=2,Shadow=0,Alignment=2,MarginV=45")
            filtres.append(f"{chaine}subtitles=filename=soustitres.srt:original_size=1080x1920:force_style='{style}'[vsub]")
            chaine = "[vsub]"
    elif pj.get("incruster") and srt.exists():
        (travail_dir / "soustitres.srt").write_bytes(srt.read_bytes())
        style = ("Fontname=Arial,Fontsize=17,Bold=1,PrimaryColour=&H00FFFFFF,OutlineColour=&H00000000,"
                 "BorderStyle=1,Outline=1.6,Shadow=0,Alignment=2,MarginV=18")
        filtres.append(f"{chaine}subtitles=filename=soustitres.srt:force_style='{style}'[vsub]")
        chaine = "[vsub]"
    n = len(segs)
    filtres.append(f"{chaine}split={n}" + "".join(f"[vs{i}]" for i in range(n)) if n > 1 else f"{chaine}null[vs0]")
    actives = [(i, r["volume"]) for i, r in enumerate(pj["pistes"]) if not r["muet"] and r["volume"] > 0]
    entree_son = []
    ka = 0

    def voix(i: int) -> str:
        """Publication : la voix de Max nettoyee comme le faisait l'usine (micro = piste 2 sur 3)."""
        if publication and i == 1 and len(pj["pistes"]) >= 3:
            return "highpass=f=80,acompressor=threshold=-20dB:ratio=3:attack=5:release=80:makeup=2,"
        return ""
    if info.get("son_de"):  # pistes separees prises dans le derush (meme duree)
        ka = 1 + len([x for x in entrees_calques + entrees_booms if x == "-i"])
        entree_son = ["-i", str(source_son(src))]
    if info["audio"] and not actives:
        info = dict(info, audio=False)  # tout est muet : video sans son
    if info["audio"]:
        if len(actives) == 1:
            i0, vol = actives[0]
            filtres.append(f"[{ka}:a:{i0}]{voix(i0)}volume={vol:.2f}[amix]")
        else:
            filtres.append("".join(f"[{ka}:a:{i}]{voix(i)}volume={vol:.2f}[ap{i}];" for i, vol in actives)
                           + "".join(f"[ap{i}]" for i, _ in actives)
                           + f"amix=inputs={len(actives)}:normalize=0:duration=longest[amix]")
        base = 1 + len([x for x in entrees_calques if x == "-i"])
        extras = []
        for j, e in enumerate(booms):
            ms = int(e["debut"] * 1000)
            filtres.append(f"[{base + j}:a]adelay={ms}|{ms},volume={0.9 * e['force']:.2f}[bm{j}]")
            extras.append(f"[bm{j}]")
        for k, e in sons_medias:
            ms = int(e["debut"] * 1000)
            filtres.append(f"[{k}:a]aresample=48000,aformat=channel_layouts=stereo,adelay={ms}|{ms},volume={e['volume']:.2f}[mm{k}]")
            extras.append(f"[mm{k}]")
        if extras:
            filtres.append("[amix]" + "".join(extras)
                           + f"amix=inputs={len(extras) + 1}:normalize=0:duration=first,alimiter=limit=0.89:level=false[amixb]")
            filtres.append(f"[amixb]asplit={n}" + "".join(f"[as{i}]" for i in range(n)) if n > 1 else "[amixb]anull[as0]")
        else:
            filtres.append(f"[amix]asplit={n}" + "".join(f"[as{i}]" for i in range(n)) if n > 1 else "[amix]anull[as0]")
    paires = ""
    for i, s in enumerate(segs):
        v = s["vitesse"]
        filtres.append(f"[vs{i}]trim=start={s['debut']}:end={s['fin']},setpts=(PTS-STARTPTS)/{v}[v{i}]")
        if info["audio"]:
            tempo = []
            reste = v
            while reste > 2:
                tempo.append("atempo=2"); reste /= 2
            while reste < 0.5:
                tempo.append("atempo=0.5"); reste /= 0.5
            tempo.append(f"atempo={reste:.4f}")
            filtres.append(f"[as{i}]atrim=start={s['debut']}:end={s['fin']},asetpts=PTS-STARTPTS,"
                           + ",".join(tempo) + f"[a{i}]")
            paires += f"[v{i}][a{i}]"
        else:
            paires += f"[v{i}]"
        if accroche and i == 0:
            paires = ""   # elle passe avant l'intro : assemblee plus bas
    if accroche:
        n -= 1
        df = max(0.1, accroche["fin"] - accroche["debut"] - 0.25)
        filtres.append(f"[v0]fade=t=out:st={df:.3f}:d=0.25[vacc]")
        if info["audio"]:
            filtres.append(f"[a0]afade=t=out:st={df:.3f}:d=0.25[aacc]")
    filtres.append(f"{paires}concat=n={n}:v=1:a={1 if info['audio'] else 0}[vmain]" + ("[amain]" if info["audio"] else ""))
    # Intro et outro de Max : de vrais bouts de video colles avant et apres (pas dans un Short)
    intro, outro = habillage_de(pj) if habiller and not short else (None, None)
    entrees_hab = []
    morceaux_v, morceaux_a = [], []
    k_hab = 1 + len([x for x in entrees_calques + entrees_booms + entree_son if x == "-i"])
    for clip in (("accroche" if accroche else None, intro, "principal", outro) if (intro or outro or accroche) else ()):
        if clip is None:
            continue
        if clip in ("principal", "accroche"):
            q = "main" if clip == "principal" else "acc"
            filtres.append(f"[v{q}]fps={fps:g},format=yuv420p,setsar=1[hv{len(morceaux_v)}]")
            if info["audio"]:
                filtres.append(f"[a{q}]aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo[ha{len(morceaux_a)}]")
        else:
            ic = sonde(clip)
            entrees_hab += ["-i", str(clip)]
            filtres.append(f"[{k_hab}:v:0]scale={W}:{H}:force_original_aspect_ratio=decrease,pad={W}:{H}:(ow-iw)/2:(oh-ih)/2,"
                           f"setsar=1,fps={fps:g},format=yuv420p,setpts=PTS-STARTPTS[hv{len(morceaux_v)}]")
            if info["audio"]:
                if ic["audio"]:
                    filtres.append(f"[{k_hab}:a:0]aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo,"
                                   f"asetpts=PTS-STARTPTS,apad,atrim=duration={ic['duree']:.3f}[ha{len(morceaux_a)}]")
                else:
                    filtres.append(f"anullsrc=r=48000:cl=stereo,atrim=duration={ic['duree']:.3f}[ha{len(morceaux_a)}]")
            k_hab += 1
        morceaux_v.append(f"[hv{len(morceaux_v)}]")
        if info["audio"]:
            morceaux_a.append(f"[ha{len(morceaux_a)}]")
    if morceaux_v:
        nh = len(morceaux_v)
        filtres.append("".join(v + (morceaux_a[i] if info["audio"] else "") for i, v in enumerate(morceaux_v))
                       + f"concat=n={nh}:v=1:a={1 if info['audio'] else 0}[vcat]" + ("[aall]" if info["audio"] else ""))
    else:
        filtres.append("[vmain]null[vcat]")
        if info["audio"]:
            filtres.append("[amain]anull[aall]")
    if info["audio"]:
        if publication:  # volume de reference de YouTube (-14 LUFS), comme l'ancien export de l'usine
            filtres.append("[aall]loudnorm=I=-14:TP=-1.5:LRA=11,aresample=48000[aout]")
        else:
            filtres.append("[aall]anull[aout]")
    # Format YouTube : 1440p conseille (YouTube compresse mieux), vertical garde sa taille
    vertical = H > W or bool(short)
    cible_h = 1920 if short else H if vertical or pj["export"] == "source" else int(pj["export"])
    cible_h = max(cible_h, 2)
    filtres.append(f"[vcat]scale=-2:{cible_h}:flags=lanczos,setsar=1,format=yuv420p[vout]")
    classe = 1080 if vertical else cible_h
    debit = {1440: 16, 1080: 8}.get(classe, 16 if classe > 1080 else 8) * (1.5 if fps > 40 else 1)  # Mbps (aide YouTube)
    gop = max(1, round(fps / 2))
    script = travail_dir / "filtre.txt"
    script.write_text(";\n".join(filtres), encoding="utf-8")
    sortie_dir = ZONES["shorts"] if zone == "shorts" or short else ZONES["pretes"]
    sortie = sortie_dir / f"{Path(nom).stem}_monte.mp4"
    if short:
        base = _racine(Path(nom).stem)
        k = 11
        while (sortie_dir / f"{base}_short{k}.mp4").exists():
            k += 1
        sortie = sortie_dir / f"{base}_short{k}.mp4"
        if short.get("remplace"):
            sortie = sortie_dir / f"{Path(short['remplace']).stem}_refait.mp4"
    r = subprocess.run(["ffmpeg", "-version"], capture_output=True, text=True,
                       creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    m = re.search(r"ffmpeg version n?(\d+)", r.stdout)
    opt = "-/filter_complex" if m and int(m.group(1)) >= 7 else "-filter_complex_script"
    b, mx, buf = f"{debit:g}M", f"{debit * 1.5:g}M", f"{debit * 2:g}M"
    commun = ["-b:v", b, "-maxrate", mx, "-bufsize", buf, "-bf", "2", "-g", str(gop)]
    enc_amf = ["-c:v", "h264_amf", "-usage", "transcoding", "-quality", "quality", "-profile:v", "high",
               "-rc", "vbr_peak"] + commun
    enc_cpu = ["-c:v", "libx264", "-preset", "slow", "-profile:v", "high", "-coder", "1", "-flags", "+cgop",
               "-keyint_min", str(gop)] + commun
    debut = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-stats", "-y", "-i", str(src)] + entrees_calques + entrees_booms + entree_son + entrees_hab \
        + [opt, "filtre.txt", "-map", "[vout]"] \
        + (["-map", "[aout]", "-c:a", "aac", "-b:a", "384k", "-ar", "48000", "-ac", "2"] if info["audio"] else [])
    fin = ["-color_primaries", "bt709", "-color_trc", "bt709", "-colorspace", "bt709",
           "-movflags", "+faststart", str(sortie)]
    cmds = ([debut + enc_amf + fin] if sys.platform.startswith("win") else []) + [debut + enc_cpu + fin]
    return cmds, travail_dir, sortie


def menage_caches(racine: str, pistes: bool = True) -> None:
    """Caches de l'editeur (recalculables) : images d'effets, pistes audio extraites. Jamais un rush ni une video."""
    for d in (CALQUES,) + ((PROJETS / "pistes",) if pistes else ()):
        if d.is_dir():
            for x in d.iterdir():
                if _racine(re.sub(r"^(amonter|pretes|shorts|apublier)__", "", x.name).split(".")[0]) == racine:
                    shutil.rmtree(x, ignore_errors=True) if x.is_dir() else x.unlink(missing_ok=True)


def _lance_export(cmds: list[list[str]], dossier: Path, sortie: Path, finale: Path | None = None) -> None:
    for k, cmd in enumerate(cmds):  # carte AMD d'abord, processeur en secours
        if k:
            with verrou:
                travail.update(etat="en_cours", fin=None, code=None)
            _ajoute_ligne("La carte AMD a refusé : nouvel essai au processeur (plus lent)")
        _execute(cmd, dossier)
        with verrou:
            if travail["etat"] != "erreur":
                break
    with verrou:
        fini = travail["etat"] in ("fini", "souci")
        if fini and finale and sortie.is_file():  # Short refait : il remplace l'ancien (pas de doublon)
            existait = finale.exists()
            os.replace(sortie, finale)
            sortie = finale
            if existait:
                _ajoute_ligne(f"🔁 Remplacé : {finale.name}")
        elif fini:
            _ajoute_ligne(f"Vidéo exportée : {sortie.name}")
    if fini:  # les images d'effets sont redessinees a chaque export : inutile de les garder
        menage_caches(_racine(sortie.name), pistes=False)


def _secondes(txt: str) -> float:
    p = [float(x) for x in txt.strip().split(":")]
    return sum(v * 60 ** i for i, v in enumerate(reversed(p)))


def info_short_usine(nom: str) -> dict | None:
    """Un Short fait par l'usine : son passage dans le derush et son mot en couleur, lus dans <video>_ia.txt."""
    m = re.fullmatch(r"(.+)_short(\d+)\.mp4", nom or "")
    if not m or not chemin_sur("shorts", nom):
        return None
    base, n = m[1], m[2]
    ia = ZONES["shorts"] / f"{base}_ia.txt"
    derush = next((f for f in ZONES["pretes"].glob(f"{glob.escape(base)}_derush.*") if f.suffix.lower() in EXT_VIDEO), None)
    if not ia.is_file() or not derush:
        return None
    t = ia.read_text(encoding="utf-8", errors="replace")
    b = re.search(rf"^Short {n}\s*:\s*([\d:]+)\s*->\s*([\d:]+)(.*?)(?=^Short \d|^Titres|\Z)", t, re.M | re.S)
    if not b:
        return None
    mot = re.search(r"Mot en couleur\s*:\s*(.+)", b[3])
    return {"short": nom, "numero": int(n), "derush": derush.name, "debut": _secondes(b[1]), "fin": _secondes(b[2]),
            "mot": (mot[1].strip()[:30] if mot else "")}


def demarre_export(zone: str, nom: str, short: dict | None = None) -> tuple[bool, str]:
    if short:
        try:
            a, b = float(short.get("debut")), float(short.get("fin"))
        except (TypeError, ValueError):
            return False, "Passage du Short invalide."
        if not 1 <= b - a <= 180:
            return False, "Un Short dure entre 1 s et 3 min."
        remplace = str(short.get("remplace") or "")
        info = info_short_usine(remplace) if remplace else None
        if remplace and (not info or info["derush"] != nom or zone != "pretes"):
            return False, "Short d'origine introuvable."
        short = {"debut": a, "fin": b, "mise": "tomate" if short.get("mise") == "tomate" else "centre",
                 "soustitres": bool(short.get("soustitres")), "mot": str(short.get("mot") or "")[:30],
                 "remplace": remplace if info else ""}
    c = commande_export(zone, nom, short, habiller=not short)
    if not c:
        return False, "Rien à exporter."
    with verrou:
        if travail["etat"] == "en_cours":
            return False, "Un montage tourne déjà."
        travail.update(etat="en_cours", video=f"Export : {nom}", debut=time.time(),
                       fin=None, code=None, etape=0, lignes=[])
    finale = ZONES["shorts"] / short["remplace"] if short and short.get("remplace") else None
    threading.Thread(target=_lance_export, args=(*c, finale), daemon=True).start()
    return True, "Export lancé."


# ---------------------------------------------------------------- fichiers
def _videos(zone: str) -> list[Path]:
    d = ZONES[zone]
    if not d.is_dir():
        return []
    fichiers = [p for p in d.iterdir() if p.is_file() and p.suffix.lower() in EXT_VIDEO]
    return sorted(fichiers, key=lambda p: p.stat().st_mtime, reverse=True)


def _fiche(p: Path, zone: str) -> dict:
    st = p.stat()
    return {"nom": p.name, "zone": zone, "taille": st.st_size, "date": st.st_mtime}


def _derush_double(p: Path) -> bool:
    """Une seule carte par video dans Montees : le derush (fichier de travail, 3 pistes son).
    Il disparait de la liste une fois publie (sa version YouTube est dans « A publier »), mais reste sur le disque
    (sous-titres, Shorts) jusqu'a l'archivage."""
    if p.stem.endswith("_derush"):
        base = p.stem[:-len("_derush")]
        return any(f.suffix.lower() in EXT_VIDEO for f in ZONES["apublier"].glob(f"{glob.escape(base)}_youtube*"))
    m = re.match(r"(.+)_youtube", p.stem)
    return bool(m) and any(f.suffix.lower() in EXT_VIDEO for f in ZONES["pretes"].glob(f"{glob.escape(m[1])}_derush.*"))


def nettoie_doublons() -> int:
    """La version YouTube n'est faite qu'au clic « A publier » : une video « _youtube » posee dans Pretes a cote
    de son derush (faite d'avance par l'usine) est un doublon. Le montage et les sous-titres corriges deja faits
    dessus passent au derush, puis le doublon est supprime. Jamais un rush, jamais une video sans son derush."""
    n = 0
    d = ZONES["pretes"]
    if not d.is_dir():
        return 0
    for y in list(d.iterdir()):
        m = re.match(r"(.+)_youtube[^.]*$", y.stem)
        if not m or not y.is_file() or y.suffix.lower() not in EXT_VIDEO:
            continue
        derush = next((f for f in d.glob(f"{glob.escape(m[1])}_derush.*") if f.suffix.lower() in EXT_VIDEO), None)
        if not derush:
            continue
        try:
            pj_y, pj_d = chemin_projet("pretes", y.name), chemin_projet("pretes", derush.name)
            # version raccourcie (coupes, accroche, intro) : son decoupage et ses sous-titres ne valent rien pour le derush
            meme = abs(sonde(y)["duree"] - sonde(derush)["duree"]) <= 2
            if meme and pj_y.exists() and not pj_d.exists():
                os.replace(pj_y, pj_d)   # meme duree, meme decoupage : le travail de Max est garde
            srt_y, srt_d = y.with_suffix(".srt"), derush.with_suffix(".srt")
            if srt_y.exists() and not meme:
                srt_y.unlink()
            elif srt_y.exists():
                if srt_d.exists() and not derush.with_suffix(".srt.orig").exists():
                    shutil.copyfile(srt_d, derush.with_suffix(".srt.orig"))
                os.replace(srt_y, srt_d)
            for x in [y.with_suffix(".srt.orig"), pj_y] + list(PROJETS.glob(f"pretes__{glob.escape(y.name)}.*")) \
                    + list((PROJETS / "pistes").glob(f"pretes__{glob.escape(y.name)}.*")):
                x.unlink(missing_ok=True)
            taille = y.stat().st_size
            y.unlink()
            n += 1
            _ajoute_ligne(f"🧹 Doublon supprimé : {y.name} ({taille / 1e9:.1f} Go). La version YouTube sera refaite au clic « À publier ».")
        except OSError as e:
            _ajoute_ligne(f"🧹 {y.name} non supprimé : {e}")
    return n


def _publie(derush: Path, cmds: list, dossier: Path, sortie: Path, finale: Path, srt: str = "") -> None:
    _lance_export(cmds, dossier, sortie, finale)
    if travail["etat"] in ("fini", "souci") and finale.is_file():
        finale.with_suffix(".srt").unlink(missing_ok=True)
        if srt:  # sous-titres cales sur CETTE video (ceux du derush ne tombent plus au bon moment apres les coupes)
            finale.with_suffix(".srt").write_text(srt, encoding="utf-8")
        racine = _racine(derush.name)
        if ZONES["amonter"].is_dir():
            for f in list(ZONES["amonter"].iterdir()):
                if f.is_file() and _racine(f.name.split(".")[0]) == racine and not (RANGES / f.name).exists():
                    RANGES.mkdir(parents=True, exist_ok=True)
                    f.replace(RANGES / f.name)
        _ajoute_ligne(f"📤 Prête à publier : {finale.name} (dans « À publier »).")


def demarre_publication(nom: str) -> tuple[bool, str]:
    """Clic « A publier » sur un derush : la version YouTube est fabriquee a ce moment-la, avec tout le montage."""
    p = chemin_sur("pretes", nom)
    if not p or not p.stem.endswith("_derush"):
        return False, "Vidéo introuvable."
    pj, info = charge_projet("pretes", nom)
    note_cible = ""
    if pj.get("cible"):
        garde = duree_montage(pj)
        if garde > pj["cible"] * 1.10 + 5:  # duree visee pas encore appliquee : on l'applique (sur ses coupes a lui)
            segs = ajuste_auto("pretes", nom, pj["cible"] - (garde - duree_montage(dict(pj, accroche=None))), pj["segments"])
            if segs:
                pj["segments"] = segs
                sauve_projet("pretes", nom, pj)
                fait = sum((x["fin"] - x["debut"]) / x["vitesse"] for x in segs)
                note_cible = f" Durée visée appliquée : {int(fait // 60)}:{int(fait % 60):02d}."
    c = commande_export("pretes", nom, publication=True, habiller=True)
    if not c:
        return False, "Rien à exporter."
    h = info["hauteur"] if pj["export"] == "source" else int(pj["export"])
    finale = ZONES["apublier"] / f"{p.stem[:-len('_derush')]}_youtube_{h}p.mp4"
    with verrou:
        if travail["etat"] == "en_cours":
            return False, "Un travail tourne déjà."
        travail.update(etat="en_cours", video=f"Version YouTube : {nom}", debut=time.time(),
                       fin=None, code=None, etape=0, lignes=[])
    ZONES["apublier"].mkdir(parents=True, exist_ok=True)
    threading.Thread(target=_publie, args=(p, *c, finale, srt_du_montage("pretes", nom, pj)), daemon=True).start()
    return True, "📤 Je fabrique la version YouTube (avec ton montage), puis je la range dans « À publier »." + note_cible


def _racine(nom: str) -> str:
    """session_short2.mp4 -> session ; session_derush.mkv -> session"""
    base = Path(nom).stem
    return re.split(r"_(short\d*|derush|ia|youtube|1440p?|monte|miniature\d*)", base, maxsplit=1)[0]


def etat() -> dict:
    pretes = _videos("pretes")
    racines_pretes = {_racine(p.name) for p in pretes} | {_racine(p.name) for p in _videos("shorts")}
    amonter = []
    cibles = lit_cibles()
    for p in _videos("amonter"):
        f = _fiche(p, "amonter")
        f["monte"] = p.stem in racines_pretes
        f["cible"] = cibles.get(p.name, 0)
        amonter.append(f)
    ia = []
    d = ZONES["pretes"]
    if d.is_dir():
        for t in sorted(d.rglob("*_ia.txt"), key=lambda p: p.stat().st_mtime, reverse=True)[:10]:
            try:
                ia.append({"nom": t.name, "racine": _racine(t.name),
                           "texte": t.read_text(encoding="utf-8", errors="replace")[:6000]})
            except OSError:
                pass
    with verrou:
        job = dict(travail, lignes=travail["lignes"][-80:])
    archives = []
    if ZONES["archives"].is_dir():
        for f in ZONES["archives"].iterdir():
            if f.suffix == ".zip" and f.is_file():
                archives.append({"nom": f.name, "taille": f.stat().st_size, "date": f.stat().st_mtime, "dossier": False})
            elif dossier_archive(f.name):
                archives.append({"nom": f.name, "taille": sum(x.stat().st_size for x in f.iterdir() if x.is_file()),
                                 "date": f.stat().st_mtime, "dossier": True})
        archives.sort(key=lambda a: a["date"], reverse=True)
    return {"amonter": amonter, "apublier": [_fiche(p, "apublier") for p in _videos("apublier")], "archives": archives,
            "longues": [_fiche(p, "pretes") for p in pretes if not _derush_double(p)],
            "shorts": [dict(_fiche(p, "shorts"), racine=_racine(p.name)) for p in _videos("shorts")],
            "ia": ia, "job": job, "usine": USINE.exists(), "verifs": verifications(),
            "libre": _libre(), "version": VERSION,
            "maj": {k: maj[k] for k in ("etat", "version", "notes", "message")}}


_cache_verifs: dict = {"t": 0.0, "v": []}


def _ffmpeg_whisper() -> tuple[bool, bool]:
    """(FFmpeg present, FFmpeg sait faire les sous-titres)."""
    exe = shutil.which("ffmpeg")
    if not exe:
        return False, False
    try:
        r = subprocess.run([exe, "-hide_banner", "-filters"], capture_output=True, text=True, timeout=20,
                           creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        return True, " whisper " in r.stdout
    except (OSError, subprocess.SubprocessError):
        return True, False


def _ia_prete() -> tuple[bool, bool]:
    """(Ollama repond, modele de l'usine present)."""
    try:
        with urllib.request.urlopen("http://127.0.0.1:11434/api/tags", timeout=1.5) as r:
            noms = [m.get("name", "") for m in json.load(r).get("models", [])]
        return True, any(n.startswith("qwen3.5:9b") for n in noms)
    except Exception:
        return False, False


# ---------------------------------------------------------------- IA d'images locale : stable-diffusion.cpp (Vulkan), gratuit
# Pourquoi pas ComfyUI : ROCm + PyTorch ont fige puis fait redemarrer un PC AMD (13-12-2026), a l'etape de decodage video.
# stable-diffusion.cpp passe par Vulkan (le chemin des jeux), sans Python ni serveur : le studio lance le programme,
# sans fenetre, et il se ferme a la fin (la carte est rendue tout de suite).
IA_DIR = Path(os.environ.get("LOCALAPPDATA") or (MAISON / "AppData" / "Local")) / "StudioDarkTomato" / "ia"
HF = "https://huggingface.co/"
MODELES_IA = {
    "wan": HF + "Comfy-Org/Wan_2.1_ComfyUI_repackaged/resolve/main/split_files/diffusion_models/wan2.1_t2v_1.3B_fp16.safetensors",
    "wan_vae": HF + "Comfy-Org/Wan_2.1_ComfyUI_repackaged/resolve/main/split_files/vae/wan_2.1_vae.safetensors",
    "umt5": HF + "city96/umt5-xxl-encoder-gguf/resolve/main/umt5-xxl-encoder-Q8_0.gguf",
    "sdxl": HF + "stabilityai/stable-diffusion-xl-base-1.0/resolve/main/sd_xl_base_1.0.safetensors",
}
SD_RELEASE = "https://api.github.com/repos/leejet/stable-diffusion.cpp/releases/latest"
FONDS_IA = PROJETS / "fonds_ia"
NEGATIF_IMAGE = ("nsfw, nude, naked, sexual, gore, blood, dead body, text, letters, words, watermark, logo, signature, "
                 "blurry, low quality, jpeg artifacts, deformed, extra fingers, bad anatomy, ugly, frame, border")
NEGATIF_VIDEO = ("low quality, worst quality, blurry, static, frozen frame, jpeg artifacts, text, subtitles, watermark, logo, "
                 "deformed, distorted, extra fingers, bad hands, bad face, many people in background, walking backwards, "
                 "grey background, cluttered background, nsfw, gore, blood")
vfx = {"etat": "repos", "message": "", "debut": 0.0, "fichier": None, "image": None, "progres": 0.0}
_sd = {"proc": None}


def modele_ia(cle: str) -> Path:
    return IA_DIR / "modeles" / MODELES_IA[cle].rsplit("/", 1)[-1]


def sd_exe() -> Path | None:
    d = IA_DIR / "moteur"
    if d.is_dir():
        for nom in ("sd-cli.exe", "sd.exe", "sd-cli", "sd"):
            for f in d.rglob(nom):
                if f.is_file():
                    return f
    return None


def _ia_active() -> bool:
    """IA d'images : desactivee par defaut ; « "ia_images": true » dans usine/config.json l'active (PC teste seulement)."""
    try:
        return json.loads((USINE.parent / "config.json").read_text(encoding="utf-8")).get("ia_images") is True
    except (OSError, ValueError):
        return False


def vfx_statut() -> dict:
    manque = [c for c in MODELES_IA if not modele_ia(c).is_file()]
    moteur = sd_exe() is not None
    return {"moteur": moteur, "manque": manque, "pret": _ia_active() and moteur and not manque,
            "bientot": not _ia_active(), "travail": dict(vfx)}


def _telecharge(url: str, dest: Path, etiquette: str, part: float, poids: float) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    tmp = dest.with_name(dest.name + ".partiel")
    with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "StudioDarkTomato"}), timeout=60) as r:
        total = int(r.headers.get("Content-Length") or 0)
        fait = 0
        with open(tmp, "wb") as f:
            while True:
                bloc = r.read(1 << 22)
                if not bloc:
                    break
                f.write(bloc)
                fait += len(bloc)
                vfx.update(progres=part + poids * (fait / total if total else 0),
                           message=f"⬇ {etiquette} : {fait / 1e9:.1f} / {total / 1e9:.1f} Go")
    if total and tmp.stat().st_size != total:
        tmp.unlink(missing_ok=True)
        raise OSError(f"{etiquette} : téléchargement incomplet, réessaie")
    os.replace(tmp, dest)


def _installe_ia() -> None:
    import zipfile
    try:
        n = 1 + len(MODELES_IA)
        if not sd_exe():
            with urllib.request.urlopen(urllib.request.Request(SD_RELEASE, headers={"User-Agent": "StudioDarkTomato"}),
                                        timeout=30) as r:
                assets = json.load(r).get("assets", [])
            zips = [a for a in assets if re.search(r"win.*vulkan.*x64.*\.zip$|win.*x64.*vulkan.*\.zip$", str(a.get("name", "")), re.I)]
            if not zips:
                raise OSError("version Vulkan pour Windows introuvable sur la page du moteur")
            archive = IA_DIR / "_moteur.zip"
            _telecharge(zips[0]["browser_download_url"], archive, "Moteur (Vulkan)", 0, 1 / n)
            dest = IA_DIR / "moteur"
            shutil.rmtree(dest, ignore_errors=True)
            with zipfile.ZipFile(archive) as z:
                for m in z.infolist():  # aucune sortie du dossier (chemins ../)
                    cible = (dest / m.filename).resolve()
                    if dest.resolve() not in cible.parents and cible != dest.resolve():
                        raise OSError("archive du moteur suspecte")
                z.extractall(dest)
            archive.unlink(missing_ok=True)
            (dest / "version.txt").write_text(zips[0]["name"], encoding="utf-8")
            if not sd_exe():
                raise OSError("moteur extrait mais sd-cli.exe introuvable")
        for i, cle in enumerate(MODELES_IA, 1):
            if not modele_ia(cle).is_file():
                _telecharge(MODELES_IA[cle], modele_ia(cle), f"Modèle {i}/{len(MODELES_IA)}", i / n, 1 / n)
        vfx.update(etat="fini", message="✅ IA d'images installée", progres=1.0)
    except Exception as e:
        vfx.update(etat="erreur", message=f"❌ Installation : {e}")


def _lance_sd(args: list[str], sortie: Path, delai: float = 1800) -> None:
    """Lance stable-diffusion.cpp sans fenetre, suit sa progression, et verifie le fichier produit."""
    exe = sd_exe()
    if not exe:
        raise OSError("moteur absent : clique sur « Installer l'IA d'images »")
    sortie.unlink(missing_ok=True)
    proc = subprocess.Popen([str(exe), *args, "-o", str(sortie)], cwd=str(exe.parent), stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace",
                            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    _sd["proc"] = proc
    fin_lignes, debut = [], time.time()
    journal = open(IA_DIR / "derniere_generation.log", "w", encoding="utf-8", buffering=1)  # pour comprendre un plantage
    journal.write(f"{time.strftime('%Y-%m-%d %H:%M:%S')} {' '.join(a if len(a) < 120 else a[:117] + '...' for a in args)}\n")
    try:
        tampon = ""
        while True:
            c = proc.stdout.read(1)
            if not c:
                break
            if c in "\r\n":
                ligne, tampon = tampon.strip(), ""
                if not ligne:
                    continue
                fin_lignes = (fin_lignes + [ligne])[-25:]
                if "B/s" not in ligne:
                    journal.write(f"{time.strftime('%H:%M:%S')} {ligne}\n")
                    journal.flush()
                    os.fsync(journal.fileno())
                m = re.search(r"\|\s*(\d+)/(\d+) - .*(s/it|it/s)", ligne)  # etapes de calcul (pas le chargement)
                if m and int(m[2]) >= 10:
                    vfx["progres"] = int(m[1]) / int(m[2])
                if time.time() - debut > delai:
                    proc.kill()
                    raise OSError("trop long, arrêté")
            else:
                tampon += c
        code = proc.wait()
        journal.write(f"{time.strftime('%H:%M:%S')} fin, code {code}\n")
    finally:
        _sd["proc"] = None
        journal.close()
    if code != 0 or not sortie.is_file() or sortie.stat().st_size == 0:
        detail = " · ".join(l for l in fin_lignes if re.search(r"error|fail|erreur|out of|vk|vulkan", l, re.I))[-300:]
        raise OSError(f"le moteur s'est arrêté (code {code}) {detail}".strip())


_vram = {"go": None}


def vram_go() -> float:
    """Memoire de la carte graphique (Go), lue une fois dans le registre de Windows ; 0 si inconnue."""
    if _vram["go"] is None:
        _vram["go"] = 0.0
        if sys.platform.startswith("win"):
            try:
                r = subprocess.run(["powershell", "-NoProfile", "-Command",
                                    "Get-ItemProperty 'HKLM:\\SYSTEM\\ControlSet001\\Control\\Class\\"
                                    "{4d36e968-e325-11ce-bfc1-08002be10318}\\0*' -ErrorAction SilentlyContinue | "
                                    "ForEach-Object { $_.'HardwareInformation.qwMemorySize' }"],
                                   capture_output=True, text=True, timeout=15,
                                   creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
                tailles = [int(x) for x in r.stdout.split() if x.strip().isdigit()]
                _vram["go"] = max(tailles, default=0) / 2**30
            except (OSError, ValueError, subprocess.SubprocessError):
                pass
    return _vram["go"]


def memoire_args() -> list[str]:
    """Carte de 20 Go et plus : les modeles restent sur la carte (plus rapide). Sinon (ou inconnue) : en memoire vive."""
    return ["--vae-tiling"] + ([] if vram_go() >= 20 else ["--offload-to-cpu"])


def args_video(prompt: str, duree: float, graine: int, rapide: bool = False) -> list[str]:
    images = max(17, min(81, int(round(duree * 16 / 4)) * 4 + 1))  # Wan : 4k+1 images a 16 i/s
    return ["-M", "vid_gen", "--diffusion-model", str(modele_ia("wan")), "--vae", str(modele_ia("wan_vae")),
            "--t5xxl", str(modele_ia("umt5")), "-p", prompt, "-n", NEGATIF_VIDEO, "--cfg-scale", "6.0",
            "--sampling-method", "euler", "--flow-shift", "3.0", "--steps", "15" if rapide else "25", "-W", "832", "-H", "480",
            "--video-frames", str(images), "--fps", "16", "--seed", str(graine)] + memoire_args()


def args_image(prompt: str, graine: int, rapide: bool = False) -> list[str]:
    return ["-M", "img_gen", "-m", str(modele_ia("sdxl")), "-p", prompt, "-n", NEGATIF_IMAGE, "-W", "1344", "-H", "768",
            "--steps", "18" if rapide else "28", "--cfg-scale", "6.5", "--sampling-method", "dpm++2m", "--scheduler", "karras",
            "--seed", str(graine)] + memoire_args()


MOTS_SUJETS = re.compile(r"martien|alien|extraterrestre|monstre|robot|zombie|dragon|personnage|bonhomme|soldat|chat|chien|"
                         r"animal|requin|oiseau|voiture|tank|avion|helico|vaisseau|ovni|soucoupe|squelette|fantome|tomate|"
                         r"creature|cr[ée]ature|ninja|pingouin|canard|singe", re.I)


def prompt_vfx(idee: str) -> tuple[str, str]:
    """Qwen transforme l'idee de Max (en francais) en longue description anglaise, comme LTX-Video l'exige.
    Rend aussi le fond : « noir » pour un effet de lumiere (feu, eclair), « vert » s'il y a un personnage ou un objet
    (sur fond noir, ses parties sombres deviendraient transparentes)."""
    sujets_verts = re.compile(r"\bvert|green|martien|alien|extraterrestre|zombie|slime|grenouille|hulk|grinch|yoda|lezard|serpent|creeper", re.I)
    fond = ("bleu" if sujets_verts.search(idee) else "vert") if MOTS_SUJETS.search(idee) else "noir"
    def fin(f):
        if f == "noir":
            return " Pure solid black background, static camera, no text."
        nom, code, eviter = ("blue", "#0000FF", "nothing blue on the subjects") if f == "bleu" else \
            ("green", "#00FF00", "nothing green on the subjects")
        return (f" The entire background is a flat uniform pure chroma-key {nom} screen ({code}), evenly lit, no shadows on it, "
                f"{eviter}, static camera, no text.")
    base = (f"A spectacular {idee} visual effect, centered in the frame, cinematic VFX element for video compositing, "
            "bright saturated colors, high contrast, dynamic motion, static locked-off camera, no text, no ground." + fin(fond))
    if os.environ.get("STUDIO_IA_FAUSSE"):
        return base, fond
    consigne = ("You write prompts for the LTX-Video model. A teenage gamer wants a short clip to paste over his gameplay video "
                f"(idea in French): «{idee[:200]}». Decide the background: \"noir\" if it is only light/energy (fire, explosion, "
                "lightning, smoke, magic, portal, sparks), \"vert\" if it contains creatures, characters or objects "
                "(aliens, monsters, robots, animals, vehicles...). Write ONE English paragraph of 60 to 110 words describing ONLY "
                "the clip, animated, centered, full subjects visible, static camera, bright saturated colors, no text, no logo, "
                "no ground, no real person. Describe the motion second by second. Cartoon creatures and fun action are fine; "
                "if the idea asks for gore, anything sexual or a real person, describe a fun harmless version instead.")
    try:
        corps = {"model": "qwen3.5:9b", "stream": False, "think": False, "keep_alive": 0, "options": {"temperature": 0.6},
                 "format": {"type": "object", "properties": {"prompt": {"type": "string"},
                                                             "fond": {"type": "string", "enum": ["noir", "vert"]}},
                            "required": ["prompt", "fond"]},
                 "messages": [{"role": "user", "content": consigne}]}
        req = urllib.request.Request("http://127.0.0.1:11434/api/chat", data=json.dumps(corps).encode(),
                                     headers={"Content-Type": "application/json"}, method="POST")
        with urllib.request.urlopen(req, timeout=180) as r:
            rep = json.loads(json.load(r)["message"]["content"])
        texte = str(rep.get("prompt", "")).strip()
        if fond == "noir" and rep.get("fond") == "vert":  # Qwen a vu un personnage que la liste de mots n'a pas vu
            fond = "bleu" if sujets_verts.search(texte) else "vert"
        if len(texte) > 80:
            return texte[:1500] + fin(fond), fond
    except Exception:
        pass
    return base, fond


def couleur_fond(video: Path) -> str | None:
    """Couleur reelle du fond vert ou bleu genere (moyenne des 4 coins de la 1re image), ex. 0x2bd14a."""
    try:
        r = subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-i", str(video), "-frames:v", "1",
                            "-vf", "scale=64:64", "-f", "rawvideo", "-pix_fmt", "rgb24", "-"],
                           capture_output=True, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        px = r.stdout
        if len(px) < 64 * 64 * 3:
            return None
        pts = [(x, y) for x in (1, 2, 61, 62) for y in (1, 2, 61, 62)]
        moy = [sum(px[(y * 64 + x) * 3 + c] for x, y in pts) // len(pts) for c in range(3)]
        dom = max(range(3), key=lambda c: moy[c])
        if dom == 0 or moy[dom] < 80 or moy[dom] < sorted(moy)[1] + 30:  # ni un vert ni un bleu franc
            return None
        return "0x%02x%02x%02x" % tuple(moy)
    except OSError:
        return None


def prompt_image(idee: str) -> str:
    base = (f"{idee}, epic youtube gaming thumbnail background art, dramatic cinematic lighting, vivid saturated colors, "
            "high contrast, sharp focus, highly detailed digital illustration, wide shot, empty space in the center")
    if os.environ.get("STUDIO_IA_FAUSSE"):
        return base
    consigne = ("You write prompts for Stable Diffusion XL. A 14-year-old gamer wants the background picture of his YouTube "
                f"thumbnail (idea in French): «{idee[:200]}». Write ONE English prompt of 30 to 60 words, comma separated: "
                "the scene, the style (epic digital art, dramatic lighting, vivid colors, high contrast), the composition "
                "(wide, room left for a big title). No text in the image, no real person, nothing sexual, no gore. "
                "If the idea asks for any of that, describe a safe epic gaming scene instead.")
    try:
        corps = {"model": "qwen3.5:9b", "stream": False, "think": False, "keep_alive": 0, "options": {"temperature": 0.7},
                 "format": {"type": "object", "properties": {"prompt": {"type": "string"}}, "required": ["prompt"]},
                 "messages": [{"role": "user", "content": consigne}]}
        req = urllib.request.Request("http://127.0.0.1:11434/api/chat", data=json.dumps(corps).encode(),
                                     headers={"Content-Type": "application/json"}, method="POST")
        with urllib.request.urlopen(req, timeout=180) as r:
            texte = str(json.loads(json.load(r)["message"]["content"]).get("prompt", "")).strip()
        if len(texte) > 40:
            return texte[:900]
    except Exception:
        pass
    return base


def libere_ollama() -> None:
    """Decharge Qwen de la carte graphique avant le moteur d images : les deux ensemble debordent et peuvent figer le PC."""
    try:
        with urllib.request.urlopen("http://127.0.0.1:11434/api/ps", timeout=3) as r:
            charges = [m.get("name") for m in json.load(r).get("models", [])]
        for nom in charges:
            req = urllib.request.Request("http://127.0.0.1:11434/api/generate", method="POST",
                                         data=json.dumps({"model": nom, "keep_alive": 0}).encode(),
                                         headers={"Content-Type": "application/json"})
            urllib.request.urlopen(req, timeout=30).read()
        time.sleep(2)
    except Exception:
        pass


def titres_ia(zone: str, nom: str) -> dict:
    texte = texte_pour_titres(zone, nom, 16000)
    if os.environ.get("STUDIO_IA_FAUSSE"):
        return {"ok": True, "titres": ["IL M'A EU 😱", "TOP 1 IMPOSSIBLE", "JE CRAQUE"]}
    consigne = ("Tu aides un jeune youtubeur gaming (chaîne DarkTomato) à écrire le texte de sa miniature. "
                "Propose 3 textes de miniature en français, 2 à 4 mots chacun, en MAJUSCULES, percutants, sans mentir sur la vidéo, "
                "sans insulte. Un emoji au plus par texte. Voici ce qu'il dit dans la vidéo :\n" + (texte or "(pas de transcription)"))
    try:
        corps = {"model": "qwen3.5:9b", "stream": False, "think": False, "options": {"temperature": 0.9, "num_ctx": 16384},
                 "format": {"type": "object", "properties": {"titres": {"type": "array", "items": {"type": "string"}}},
                            "required": ["titres"]},
                 "messages": [{"role": "user", "content": consigne}]}
        req = urllib.request.Request("http://127.0.0.1:11434/api/chat", data=json.dumps(corps).encode(),
                                     headers={"Content-Type": "application/json"}, method="POST")
        with urllib.request.urlopen(req, timeout=180) as r:
            t = json.loads(json.load(r)["message"]["content"]).get("titres", [])
        return {"ok": True, "titres": [str(x).strip()[:40] for x in t if str(x).strip()][:3]}
    except Exception as e:
        return {"ok": False, "titres": [], "message": f"Qwen ne répond pas ({e.__class__.__name__})"}


# ---------- Preparer la publication (rien n'est envoye : Max copie-colle dans YouTube Studio) ----------
DESCRIPTION_MODELE = ("{accroche}\n\n"
                      "🍅 Abonne-toi pour ne rater aucune vidéo !\n"
                      "👍 Un like si tu as rigolé\n\n"
                      "#DarkTomato #gaming")


def _fichier_publication(racine: str) -> Path:
    return PROJETS / "publication" / (re.sub(r"[^\w\- .]", "_", racine)[:120] + ".json")


def infos_publication(zone: str, nom: str) -> dict | None:
    p = chemin_sur(zone, nom)
    if not p:
        return None
    racine = _racine(p.name)
    short = zone == "shorts"
    ia = ZONES["shorts"] / f"{racine}_ia.txt"
    titres, shorts = [], []
    if ia.exists():
        texte = ia.read_text(encoding="utf-8", errors="replace")
        bloc = texte.split("Titres pour la video longue", 1)
        if len(bloc) == 2:
            titres = [l.strip()[2:].strip() for l in bloc[1].splitlines() if l.strip().startswith("- ")][:3]
        shorts = [x.strip() for x in re.findall(r"Titre : (.+)", texte)][:3]
        if short:
            num = re.search(r"_short(\d+)", p.stem)
            t = re.search(rf"^Short {num[1]}\s*:.*?^\s*Titre : (.+?)$", texte, re.M | re.S) if num else None
            titres = [t[1].strip()] if t else []
    try:
        fiche = json.loads(_fichier_publication(p.stem if short else racine).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        fiche = {}
    srt = srt_de(p)
    srt = srt if not short and srt.exists() else None   # jamais ceux d'une autre version : ils seraient decales
    minis = sorted((ZONES["pretes"] / "Miniatures").glob(f"{glob.escape(racine)}_miniature*.jpg"),
                   key=lambda f: f.stat().st_mtime, reverse=True)
    return {"short": short, "racine": racine, "titres_usine": titres, "titres_shorts": shorts,
            "titre": str(fiche.get("titre") or (titres[0] if titres else ""))[:100],
            "description": str(fiche.get("description") or ("#Shorts #gaming #DarkTomato" if short else DESCRIPTION_MODELE.format(accroche="").strip()))[:5000],
            "tags": str(fiche.get("tags") or "DarkTomato, gaming, FR")[:500],
            "fait": fiche.get("fait") if isinstance(fiche.get("fait"), dict) else {},
            "srt": srt.name if srt else "", "miniatures": [f.name for f in minis[:6]],
            "duree": round(sonde(p)["duree"], 1)}


def sauve_publication(zone: str, nom: str, d: dict) -> bool:
    p = chemin_sur(zone, nom)
    if not p:
        return False
    fait = d.get("fait") if isinstance(d.get("fait"), dict) else {}
    fiche = {"titre": str(d.get("titre", ""))[:100], "description": str(d.get("description", ""))[:5000],
             "tags": str(d.get("tags", ""))[:500],
             "fait": {k: bool(v) for k, v in list(fait.items())[:10] if re.fullmatch(r"[a-z]{1,12}", str(k))}}
    f = _fichier_publication(p.stem if zone == "shorts" else _racine(p.name))
    f.parent.mkdir(parents=True, exist_ok=True)
    f.with_suffix(".tmp").write_text(json.dumps(fiche, ensure_ascii=False, indent=1), encoding="utf-8")
    f.with_suffix(".tmp").replace(f)
    return True


def montre_publication(zone: str, nom: str, quoi: str) -> bool:
    i = infos_publication(zone, nom)
    if not i:
        return False
    if quoi == "srt" and i["srt"]:
        cible = srt_de(chemin_sur(zone, nom))
    elif quoi == "mini" and i["miniatures"]:
        cible = ZONES["pretes"] / "Miniatures" / i["miniatures"][0]
    elif quoi == "video":
        cible = chemin_sur(zone, nom)
    else:
        return False
    if not cible or not cible.exists():
        return False
    ouvre(cible, montrer=True)
    return True


def textes_publication_ia(zone: str, nom: str) -> dict:
    """Qwen propose titres, accroche de description et tags (Max choisit et corrige)."""
    texte = texte_pour_titres(zone, nom)
    if os.environ.get("STUDIO_IA_FAUSSE"):
        return {"ok": True, "titres": ["Je fais TOP 1 avec un pistolet 😱", "Le pire squad de Warzone", "Ils m'ont trahi..."],
                "accroche": "Une partie complètement folle sur Warzone !", "tags": "Warzone, TOP 1, DarkTomato"}
    if not texte:
        return {"ok": False, "message": "Pas de sous-titres pour cette vidéo : l'IA ne peut pas savoir ce qui s'y passe."}
    consigne = ("Tu aides un jeune youtubeur gaming français (chaîne DarkTomato) "
                + ("à publier un Short (vidéo verticale courte). " if zone == "shorts" else "à publier sa vidéo. ")
                + "D'après ce qu'il dit, propose : 3 titres YouTube accrocheurs "
                "(60 caractères max, 1 emoji au plus, sans mentir sur la vidéo, sans insulte, sans majuscules partout). "
                "Chaque titre promet UN moment précis qui arrive vraiment dans la vidéo, pas une formule vague comme "
                "« la session la plus folle ». Ne cite un jeu que s'il est nommé dans le texte. Propose aussi "
                "une accroche de description de 2 phrases, et 8 tags séparés par des virgules. "
                "N'invente rien qui n'est pas dans la vidéo.\n\nCe qu'il dit :\n" + (texte or "(pas de transcription)"))
    try:
        libere_ollama()
    except Exception:  # noqa: BLE001
        pass
    try:
        corps = {"model": "qwen3.5:9b", "stream": False, "think": False, "keep_alive": 0, "options": {"temperature": 0.7, "num_ctx": 16384},
                 "format": {"type": "object", "properties": {"titres": {"type": "array", "items": {"type": "string"}},
                                                             "accroche": {"type": "string"}, "tags": {"type": "string"}},
                            "required": ["titres", "accroche", "tags"]},
                 "messages": [{"role": "user", "content": consigne}]}
        req = urllib.request.Request("http://127.0.0.1:11434/api/chat", data=json.dumps(corps).encode(),
                                     headers={"Content-Type": "application/json"}, method="POST")
        with urllib.request.urlopen(req, timeout=300) as r:
            d = json.loads(json.load(r)["message"]["content"])
        return {"ok": True, "titres": [str(x).strip()[:100] for x in d.get("titres", []) if str(x).strip()][:3],
                "accroche": str(d.get("accroche", "")).strip()[:500], "tags": str(d.get("tags", "")).strip()[:500]}
    except Exception as e:  # noqa: BLE001
        return {"ok": False, "message": f"Qwen ne répond pas ({e.__class__.__name__})"}


def _genere_image(idee: str, rapide: bool = False) -> None:
    import random
    try:
        vfx.update(message="🧠 Qwen imagine la scène…")
        prompt = prompt_image(idee)
        libere_ollama()
        vfx.update(message="🎨 L'IA peint le fond de ta miniature (1 à 3 min)…", progres=0.0)
        FONDS_IA.mkdir(parents=True, exist_ok=True)
        for f in sorted(FONDS_IA.glob("*.png"), key=lambda f: f.stat().st_mtime)[:-11]:  # 12 derniers, pas plus
            f.unlink(missing_ok=True)
        dest = FONDS_IA / f"fond_{time.strftime('%Y%m%d_%H%M%S')}.png"
        _lance_sd(args_image(prompt, random.randrange(1, 2**31), rapide), dest)
        vfx.update(etat="fini", image=dest.name, message="✅ Fond prêt", progres=1.0)
    except Exception as e:
        vfx.update(etat="erreur", message=f"❌ {e}")


def _genere_vfx(idee: str, duree: float, rapide: bool = False) -> None:
    import random
    try:
        vfx.update(message="🧠 Qwen écrit la description de l'effet…")
        prompt, fond = prompt_vfx(idee)
        libere_ollama()
        vfx.update(message="🎆 L'IA dessine ton effet sur la carte graphique (2 à 6 min)…", progres=0.0)
        PROJETS.mkdir(parents=True, exist_ok=True)
        tmp = PROJETS / "_vfx.avi"
        _lance_sd(args_video(prompt, duree, random.randrange(1, 2**31), rapide), tmp)
        ZONES["memes"].mkdir(parents=True, exist_ok=True)
        slug = re.sub(r"[^a-z0-9]+", "_", idee.lower().encode("ascii", "ignore").decode())[:30].strip("_") or "effet"
        dest = ZONES["memes"] / f"IA_{'M_' if fond != 'noir' else ''}{slug}_{time.strftime('%H%M%S')}.mp4"
        # (fond vert ou bleu genere -> magenta pur : une couleur qu'on ne trouve presque jamais dans un jeu ni un personnage)
        cle = couleur_fond(tmp) if fond != "noir" else None
        vf = (["-filter_complex", f"[0:v]format=rgba,split[s1][s2];[s1]drawbox=x=0:y=0:w=iw:h=ih:c=0xFF00FF:t=fill[g];"
               f"[s2]colorkey={cle}:0.25:0.08[k];[g][k]overlay=format=auto,format=yuv420p[o]", "-map", "[o]"]
              if cle else [])
        r = subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", str(tmp), "-an", *vf, "-c:v", "libx264",
                            "-preset", "veryfast", "-crf", "14", "-pix_fmt", "yuv420p", str(dest)],
                           capture_output=True, text=True, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        tmp.unlink(missing_ok=True)
        if r.returncode or not dest.is_file():
            raise OSError("conversion ratée : " + r.stderr[-200:])
        vfx.update(etat="fini", fichier=dest.name, message=f"✅ Effet prêt : {dest.name}", progres=1.0)
    except Exception as e:
        vfx.update(etat="erreur", message=f"❌ {e}")


def demarre_vfx(action: str, idee: str = "", duree: float = 3, rapide: bool = False) -> tuple[bool, str]:
    if not _ia_active():
        return False, "La création d'effets par IA arrive bientôt (nouveau moteur en préparation)."
    if vfx["etat"] == "en_cours":
        return False, "L'IA travaille déjà."
    if action == "modeles":
        vfx.update(etat="en_cours", message="Préparation de l'installation…", debut=time.time(), fichier=None, image=None,
                   progres=0.0)
        threading.Thread(target=_installe_ia, daemon=True).start()
        return True, "Installation lancée (une seule fois, environ 14 Go)."
    if not vfx_statut()["pret"]:
        return False, "Installe d'abord l'IA d'images (bouton juste en dessous)."
    idee = " ".join(str(idee).split())[:200]
    if len(idee) < 3:
        return False, "Décris ce que tu veux (ex : explosion de feu, éclair bleu)."
    vfx.update(etat="en_cours", message="Préparation…", debut=time.time(), fichier=None, image=None, progres=0.0)
    if action == "image":
        threading.Thread(target=_genere_image, args=(idee, rapide), daemon=True).start()
    else:
        threading.Thread(target=_genere_vfx, args=(idee, max(1.0, min(5.0, float(duree))), rapide), daemon=True).start()
    return True, "C'est parti !"


transcrit = {"etat": "rien", "message": "", "cle": "", "debut": 0.0}


def _transcrit(p: Path, cle: str) -> None:
    tmp = VIDEOS / "Pretes" / "_studio_whisper.srt"
    try:
        tmp.unlink(missing_ok=True)
        info = sonde(p)
        piste = "0:a:1" if info["pistes"] >= 3 else "0:a:0"   # derush 3 pistes : micro seul
        vad = ":vad_model=whisper/vad.bin" if (VIDEOS / "whisper" / "vad.bin").exists() else ""
        filtre = f"whisper=model=whisper/turbo.bin:language=fr:queue=3{vad}:destination=Pretes/_studio_whisper.srt:format=srt"
        transcrit["message"] = f"J'écoute la vidéo ({int(info['duree'] // 60)} min), ça peut prendre un moment…"
        r = subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-y", "-i", str(p), "-map", piste,
                            "-af", filtre, "-f", "null", "-"], cwd=VIDEOS, capture_output=True, text=True,
                           creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        if r.returncode != 0 or not tmp.exists() or not tmp.read_text(encoding="utf-8", errors="replace").strip():
            transcrit.update(etat="erreur", message="Impossible de créer les sous-titres (Whisper). Relance l'installeur.")
            return
        cible = p.with_suffix(".srt")
        texte = tmp.read_text(encoding="utf-8", errors="replace")
        f = ICI / "corrections.txt"   # memes corrections que l'usine (mot faux => bon mot)
        if f.exists():
            for ligne in f.read_text(encoding="utf-8", errors="replace").splitlines():
                if "=>" in ligne and not ligne.lstrip().startswith("#"):
                    a, b = (x.strip() for x in ligne.split("=>", 1))
                    if a:
                        texte = re.sub(rf"\b{re.escape(a)}\b", b.replace("\\", "/"), texte, flags=re.I)
        cible.write_text(texte, encoding="utf-8")
        transcrit.update(etat="fini", message="Sous-titres prêts ✅")
    except Exception as e:  # noqa: BLE001
        transcrit.update(etat="erreur", message=f"Sous-titres impossibles : {e}"[:200])
    finally:
        tmp.unlink(missing_ok=True)


def demarre_transcription(zone: str, nom: str) -> tuple[bool, str]:
    p = chemin_sur(zone, nom)
    if not p:
        return False, "Vidéo introuvable."
    if transcrit["etat"] == "en_cours":
        return False, "Des sous-titres sont déjà en cours de création."
    if not (VIDEOS / "whisper" / "turbo.bin").exists():
        return False, "Modèle Whisper absent : relance l'installeur."
    transcrit.update(etat="en_cours", message="Préparation…", cle=f"{zone}/{nom}", debut=time.time())
    threading.Thread(target=_transcrit, args=(p, f"{zone}/{nom}"), daemon=True).start()
    return True, "C'est parti."


def verifications() -> list[dict]:
    """Etat de chaque piece du studio. Recalcule au plus toutes les 30 s (FFmpeg est lent a interroger)."""
    if time.time() - _cache_verifs["t"] < 30 and _cache_verifs["v"]:
        return _cache_verifs["v"]
    v = []

    def ajoute(nom, ok, aide, bloquant=False):
        v.append({"nom": nom, "ok": bool(ok), "aide": "" if ok else aide, "bloquant": bloquant})

    ajoute("Usine de montage (présente)", USINE.exists(), "usine.py manque à côté du studio : relance l'installeur.", True)
    ff, wh = _ffmpeg_whisper()
    ajoute("FFmpeg (testé, il répond)", ff, "Relance l'installeur du studio.", True)
    ajoute("Sous-titres (Whisper testé + modèle)", wh and (VIDEOS / "whisper" / "turbo.bin").exists(),
           "FFmpeg sans Whisper ou modèle absent : relance l'installeur.")
    ajoute("Secours 1 piste son (auto-editor)", shutil.which("auto-editor"),
           "Absent : les vidéos avec une seule piste son ne seront pas dérushées. Relance l'installeur.")
    ollama, modele = _ia_prete()
    ajoute("IA locale (Ollama lancé)", ollama,
           "Ollama est arrêté : lance l'appli Ollama (sinon, Shorts choisis au volume).")
    ajoute("Modèle d'IA (Qwen chargeable)", modele, "Modèle absent : relance l'installeur.")
    libre = _libre()
    ajoute("Place sur le disque", libre is None or libre > 20e9,
           f"Moins de 20 Go libres ({(libre or 0) / 1e9:.0f} Go) : fais de la place.")
    _cache_verifs.update(t=time.time(), v=v)
    return v


def _libre() -> int | None:
    try:
        import shutil
        return shutil.disk_usage(VIDEOS if VIDEOS.exists() else MAISON).free
    except OSError:
        return None


def fichiers_lies(racine: str) -> list[Path]:
    """Tout ce qui appartient a une meme video : rush, derush, sous-titres, Shorts, exports, miniatures, projets."""
    trouves = []
    for d in [ZONES[z] for z in ("amonter", "pretes", "shorts", "apublier")] + [RANGES]:
        if d.is_dir():
            trouves += [f for f in d.iterdir() if f.is_file() and _racine(f.name.split(".")[0]) == racine]
    for d in (ZONES["pretes"] / "Miniatures", PROJETS):
        if d.is_dir():
            trouves += [f for f in d.iterdir() if f.is_file()
                        and _racine(re.sub(r"^(amonter|pretes|shorts|apublier)__", "", f.name).split(".")[0]) == racine]
    return trouves


def _bouge(src: Path, dest: Path) -> None:
    """Renommage instantane sur le meme disque ; copie puis suppression seulement si les disques different."""
    try:
        os.replace(src, dest)
    except OSError:
        shutil.move(str(src), str(dest))


def _archive(racine: str) -> None:
    """Archive = un dossier Archives\\<video>_<date> (zero copie : la video est deja compressee, un zip n'y gagne rien).
    Le derush video est jete s'il reste le rush (l'usine sait le refaire) ; ses sous-titres corriges sont gardes."""
    fichiers = fichiers_lies(racine)
    rushs = [f for f in fichiers if f.parent in (ZONES["amonter"], RANGES) and f.suffix.lower() in EXT_VIDEO]
    jetes = [f for f in fichiers if rushs and f.suffix.lower() in EXT_VIDEO and f.stem.endswith("_derush")]
    gardes = [f for f in fichiers if f not in jetes]
    dest = ZONES["archives"] / f"{racine}_{time.strftime('%Y-%m-%d_%Hh%M')}"
    k = 2
    while dest.exists():
        dest = ZONES["archives"] / f"{racine}_{time.strftime('%Y-%m-%d_%Hh%M')}_{k}"
        k += 1
    dest.mkdir(parents=True)
    faits, ok_ = [], True
    for i, f in enumerate(gardes, 1):
        _ajoute_ligne(f"📦 {i}/{len(gardes)} {f.name} ({f.stat().st_size / 1e6:.0f} Mo)")
        cible = dest / f.name
        if cible.exists():
            cible = dest / f"{f.parent.name}__{f.name}"
        try:
            _bouge(f, cible)
            faits.append({"nom": cible.name, "origine": str(f.parent.relative_to(VIDEOS))})
        except OSError as e:
            _ajoute_ligne(f"[ERREUR] {f.name} : {e} — je remets tout en place")
            ok_ = False
            break
    if not ok_:
        for x in reversed(faits):
            try:
                _bouge(dest / x["nom"], VIDEOS / x["origine"] / x["nom"].split("__", 1)[-1])
            except OSError:
                pass
        shutil.rmtree(dest, ignore_errors=True) if not any(dest.iterdir()) else None
    else:
        (dest / "archive.json").write_text(json.dumps({"video": racine, "fichiers": faits}, ensure_ascii=False, indent=1),
                                           encoding="utf-8")
        place = 0
        for f in jetes:
            try:
                place += f.stat().st_size
                f.unlink()
            except OSError as e:
                _ajoute_ligne(f"[ERREUR] {f.name} non supprimé : {e}")
        menage_caches(racine)
        _ajoute_ligne(f"✅ Rangé dans Archives\\{dest.name}" + (f" · derush jeté ({place / 1e9:.1f} Go libérés, l'usine sait le refaire)" if jetes else ""))
    with verrou:
        travail.update(etat="fini" if ok_ else "erreur", code=0 if ok_ else 1, fin=time.time(), etape=3)


def dossier_archive(nom: str) -> Path | None:
    if not nom or "/" in nom or "\\" in nom or nom in (".", ".."):
        return None
    d = ZONES["archives"] / nom
    return d if d.is_dir() and (d / "archive.json").is_file() and d.resolve().parent == ZONES["archives"].resolve() else None


def restaure(nom: str) -> tuple[bool, str]:
    """Remet une video archivee en place : le rush dans A monter, le reste la ou il etait."""
    d = dossier_archive(nom)
    if not d:
        return False, "Archive introuvable."
    with verrou:
        if travail["etat"] == "en_cours":
            return False, "Attends la fin du travail en cours."
    infos = json.loads((d / "archive.json").read_text(encoding="utf-8"))
    for x in infos.get("fichiers", []):
        src = d / Path(x["nom"]).name
        origine = VIDEOS / x["origine"]
        if origine.resolve() == RANGES.resolve():
            origine = ZONES["amonter"]
        if not src.is_file() or VIDEOS.resolve() not in origine.resolve().parents:
            continue
        origine.mkdir(parents=True, exist_ok=True)
        cible = origine / Path(x["nom"]).name.split("__", 1)[-1]
        if not cible.exists():
            _bouge(src, cible)
    restes = [f for f in d.iterdir() if f.name != "archive.json"]
    if not restes:
        (d / "archive.json").unlink()
        d.rmdir()
    return True, "Vidéo remise dans « À monter »."


def demarre_archive(racine: str) -> tuple[bool, str]:
    if not racine or not fichiers_lies(racine):
        return False, "Rien à archiver."
    with verrou:
        if travail["etat"] == "en_cours":
            return False, "Un travail tourne déjà."
        travail.update(etat="en_cours", video=f"Archive : {racine}", debut=time.time(), fin=None, code=None,
                       etape=0, lignes=[])
    threading.Thread(target=_archive, args=(racine,), daemon=True).start()
    return True, "Archivage lancé."


def deplace(zone: str, nom: str, vers: str) -> bool:
    if zone == "pretes" and vers == "apublier" and nom.rsplit(".", 1)[0].endswith("_derush"):
        return False  # passe par demarre_publication (fabrique la version YouTube)
    ok = _deplace(zone, nom, vers)
    if ok and vers == "pretes":
        nettoie_doublons()  # version YouTube retiree : le derush reprend sa place
    return ok


def _deplace(zone: str, nom: str, vers: str) -> bool:
    """Montées <-> A publier (avec la miniature du meme nom s'il y en a une)."""
    p = chemin_sur(zone, nom)
    if not p or vers not in ("apublier", "pretes") or zone == vers:
        return False
    dest = ZONES[vers if not (vers == "pretes" and "_short" in p.stem) else "shorts"]
    dest.mkdir(parents=True, exist_ok=True)
    if (dest / p.name).exists():
        return False
    p.replace(dest / p.name)
    if p.with_suffix(".srt").exists() and not (dest / p.name).with_suffix(".srt").exists():
        p.with_suffix(".srt").replace((dest / p.name).with_suffix(".srt"))
    if vers == "apublier":
        menage_caches(_racine(p.name))
    # Le rush suit : en "A publier", il quitte la liste "A monter" ; s'il revient en Montees, il y revient aussi
    racine = _racine(p.name)
    de, vers_dossier = (ZONES["amonter"], RANGES) if vers == "apublier" else (RANGES, ZONES["amonter"])
    if de.is_dir():
        for f in list(de.iterdir()):
            if f.is_file() and _racine(f.name.split(".")[0]) == racine and not (vers_dossier / f.name).exists():
                vers_dossier.mkdir(parents=True, exist_ok=True)
                f.replace(vers_dossier / f.name)
    return True


def chemin_sur(zone: str, nom: str) -> Path | None:
    """Seulement un fichier qui existe vraiment dans la zone, sans detour."""
    if zone not in ZONES or zone == "archives" and not nom.endswith(".zip") or not nom or "/" in nom or "\\" in nom or nom in (".", ".."):
        return None
    p = ZONES[zone] / nom
    try:
        if p.is_file() and p.resolve().parent == ZONES[zone].resolve():
            return p
    except OSError:
        return None
    return None


def ouvre(cible: Path, montrer: bool = False) -> None:
    if sys.platform.startswith("win"):
        if montrer:
            subprocess.Popen(["explorer", "/select,", str(cible)])
        else:
            os.startfile(str(cible))  # type: ignore[attr-defined]
    else:
        subprocess.Popen(["xdg-open", str(cible.parent if montrer else cible)])


# ---------------------------------------------------------------- serveur
class Studio(BaseHTTPRequestHandler):
    server_version = "StudioDarkTomato/1"

    def log_message(self, *a):  # pas de bruit dans la console
        pass

    def _hote_ok(self) -> bool:
        port = self.server.server_address[1]
        return self.headers.get("Host", "") in (f"127.0.0.1:{port}", f"localhost:{port}")

    def _json(self, obj, code=200):
        corps = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(corps)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(corps)

    def do_GET(self):
        if not self._hote_ok():
            return self._json({"erreur": "hote"}, 421)
        chemin = urlparse(self.path).path
        if chemin == "/":
            corps = PAGE.replace("__JETON__", JETON).replace("__PRENOM__", prenom()).encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(corps)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            return self.wfile.write(corps)
        if chemin == "/api/etat":
            return self._json(etat())
        if chemin == "/editeur":
            corps = EDITEUR.replace("__JETON__", JETON).encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(corps)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            return self.wfile.write(corps)
        if chemin == "/api/vfx":
            return self._json(vfx_statut())
        if chemin == "/api/infoshort":
            i = info_short_usine((parse_qs(urlparse(self.path).query).get("nom") or [""])[0])
            return self._json({"ok": bool(i), **(i or {})})
        if chemin == "/api/fondia":
            n = (parse_qs(urlparse(self.path).query).get("nom") or [""])[0]
            f = FONDS_IA / n
            if not re.fullmatch(r"fond_\d{8}_\d{6}\.png", n) or not f.is_file():
                return self._json({"erreur": "introuvable"}, 404)
            corps = f.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "image/png")
            self.send_header("Content-Length", str(len(corps)))
            self.end_headers()
            self.wfile.write(corps)
            return
        if chemin == "/api/memes":
            return self._json({"memes": liste_memes()})
        if chemin == "/api/intros":
            return self._json({"intros": liste_intros(), "defaut": habillage_defaut()})
        if chemin == "/api/piste":
            q = parse_qs(urlparse(self.path).query)
            try:
                k = max(0, min(7, int(q.get("piste", ["0"])[0])))
            except ValueError:
                k = 0
            f = piste_audio(q.get("zone", [""])[0], q.get("nom", [""])[0], k)
            return self._fichier(f) if f else self._json({"erreur": "introuvable"}, 404)
        if chemin == "/api/emoji3d":
            q = parse_qs(urlparse(self.path).query)
            f = emoji3d(q.get("e", [""])[0][:8])
            if f:
                return self._fichier(f)
            return self._json({"erreur": "introuvable"}, 404)
        if chemin == "/api/soustitres":
            q = parse_qs(urlparse(self.path).query)
            st = lit_soustitres(q.get("zone", [""])[0], q.get("nom", [""])[0])
            t = dict(transcrit)
            t["ici"] = t.get("cle") == f'{q.get("zone", [""])[0]}/{q.get("nom", [""])[0]}'
            return self._json({"soustitres": st, "transcription": t} if st is not None else {"erreur": "introuvable"}, 200 if st is not None else 404)
        if chemin == "/api/onde":
            q = parse_qs(urlparse(self.path).query)
            try:
                piste = int(q.get("piste", ["0"])[0])
            except ValueError:
                piste = 0
            o = onde(q.get("zone", [""])[0], q.get("nom", [""])[0], max(0, min(7, piste)))
            return self._json({"pics": o} if o is not None else {"erreur": "introuvable"}, 200 if o is not None else 404)
        if chemin == "/api/projet":
            q = parse_qs(urlparse(self.path).query)
            ch = charge_projet(q.get("zone", [""])[0], q.get("nom", [""])[0])
            if not ch:
                return self._json({"erreur": "introuvable"}, 404)
            pj, info = ch
            return self._json({"projet": pj, "info": info})
        m = re.fullmatch(r"/f/(amonter|pretes|shorts|apublier|memes|intros)/(.+)", chemin)
        if m:
            p = chemin_sur(m.group(1), unquote(m.group(2)))
            if p:
                return self._fichier(p)
        self._json({"erreur": "introuvable"}, 404)

    def _fichier(self, p: Path):
        taille = p.stat().st_size
        debut, fin = 0, taille - 1
        plage = self.headers.get("Range")
        m = re.fullmatch(r"bytes=(\d*)-(\d*)", plage or "")
        if m and (m.group(1) or m.group(2)):
            if m.group(1):
                debut = int(m.group(1))
                fin = int(m.group(2)) if m.group(2) else fin
            else:
                debut = max(0, taille - int(m.group(2)))
            fin = min(fin, taille - 1)
            if debut > fin:
                self.send_response(416)
                self.send_header("Content-Range", f"bytes */{taille}")
                return self.end_headers()
            self.send_response(206)
            self.send_header("Content-Range", f"bytes {debut}-{fin}/{taille}")
        else:
            self.send_response(200)
        type_ = mimetypes.guess_type(p.name)[0] or "application/octet-stream"
        if p.suffix.lower() == ".mkv":
            type_ = "video/webm"  # Edge/Chrome lisent mieux le mkv annonce ainsi
        self.send_header("Content-Type", type_)
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(fin - debut + 1))
        self.end_headers()
        try:
            with open(p, "rb") as f:
                f.seek(debut)
                reste = fin - debut + 1
                while reste > 0:
                    bloc = f.read(min(1 << 20, reste))
                    if not bloc:
                        break
                    self.wfile.write(bloc)
                    reste -= len(bloc)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass

    def do_POST(self):
        if not self._hote_ok() or self.headers.get("X-Studio") != JETON:
            return self._json({"erreur": "refuse"}, 403)
        if urlparse(self.path).path in ("/api/meme", "/api/intro"):  # depot d'un fichier (flux brut)
            try:
                n = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                n = -1
            if n <= 0:
                return self._json({"ok": False}, 400)
            nom = depose_meme(unquote(self.headers.get("X-Nom", "meme")), self.rfile, n,
                              "intros" if urlparse(self.path).path == "/api/intro" else "memes")
            return self._json({"ok": bool(nom), "nom": nom})
        try:
            n = int(self.headers.get("Content-Length", "0"))
            if n > 40_000_000:
                return self._json({"erreur": "trop long"}, 413)
            donnees = json.loads(self.rfile.read(n) or b"{}")
        except (ValueError, json.JSONDecodeError):
            return self._json({"erreur": "illisible"}, 400)
        chemin = urlparse(self.path).path

        if chemin == "/api/introdefaut":
            return self._json({"ok": True, "defaut": ecrit_habillage_defaut(donnees.get("intro"), donnees.get("outro"))})

        if chemin == "/api/maj":
            if donnees.get("action") == "chercher":
                cherche_maj()
                return self._json({"ok": True, "maj": maj})
            ok, msg = applique_maj()
            return self._json({"ok": ok, "message": msg})

        if chemin == "/api/quitter":  # un studio plus recent prend la place
            with verrou:
                occupe = travail["etat"] == "en_cours"
            if occupe:
                return self._json({"ok": False, "message": "montage en cours"})
            self._json({"ok": True})
            threading.Thread(target=self.server.shutdown, daemon=True).start()
            return

        if chemin == "/api/deplacer":
            z, n, ve = str(donnees.get("zone")), str(donnees.get("nom")), str(donnees.get("vers"))
            if z == "pretes" and ve == "apublier" and n.rsplit(".", 1)[0].endswith("_derush"):
                ok, msg = demarre_publication(n)
                return self._json({"ok": ok, "message": msg})
            return self._json({"ok": deplace(z, n, ve)})

        if chemin == "/api/archiver":
            racine = re.sub(r"[^\w\- .]", "", str(donnees.get("racine", "")))[:120]
            ok_, msg = demarre_archive(racine)
            return self._json({"ok": ok_, "message": msg})

        if chemin == "/api/projet":
            propre = sauve_projet(str(donnees.get("zone")), str(donnees.get("nom")), donnees.get("projet") or {})
            return self._json({"ok": bool(propre), "projet": propre})

        if chemin == "/api/transcrire":
            ok, msg = demarre_transcription(str(donnees.get("zone")), str(donnees.get("nom")))
            return self._json({"ok": ok, "message": msg})
        if chemin == "/api/soustitres":
            return self._json({"ok": ecrit_soustitres(str(donnees.get("zone")), str(donnees.get("nom")),
                                                      donnees.get("soustitres") or [])})

        if chemin == "/api/correction":
            return self._json({"ok": ajoute_correction(donnees.get("faux", ""), donnees.get("bon", ""))})

        if chemin == "/api/calque":
            try:
                depart = int(donnees.get("depart", 0))
            except (TypeError, ValueError):
                depart = -1
            return self._json({"ok": sauve_calque(str(donnees.get("zone")), str(donnees.get("nom")),
                                                  str(donnees.get("cle")), depart, donnees.get("images") or [])})

        if chemin == "/api/sticker":
            nomf = sauve_sticker(str(donnees.get("image", "")))
            return self._json({"ok": bool(nomf), "image": nomf})

        if chemin == "/api/miniature":
            nomf = sauve_miniature(str(donnees.get("zone")), str(donnees.get("nom")), str(donnees.get("image", "")))
            return self._json({"ok": bool(nomf), "fichier": nomf})

        if chemin == "/api/ia":
            pj = donnees.get("projet") or {}
            return self._json(demande_ia(str(donnees.get("zone")), str(donnees.get("nom")),
                                         str(donnees.get("message", "")), pj,
                                         _nombre(donnees.get("t"), 0, 36000, 0)))

        if chemin == "/api/exporter":
            zone, nom = str(donnees.get("zone")), str(donnees.get("nom"))
            if donnees.get("projet"):
                sauve_projet(zone, nom, donnees["projet"])
            sh = donnees.get("short")
            ok_, msg = demarre_export(zone, nom, sh if isinstance(sh, dict) else None)
            return self._json({"ok": ok_, "message": msg})

        if chemin == "/api/ajuster":
            zone, nom = str(donnees.get("zone")), str(donnees.get("nom"))
            pj = donnees.get("projet") if isinstance(donnees.get("projet"), dict) else None
            cible = _nombre(donnees.get("cible"), 10, 36000, 0)
            ch = charge_projet(zone, nom)
            if not ch or not cible:
                return self._json({"ok": False, "message": "Indique d'abord la durée visée."})
            pj = valide_projet(pj, ch[1]) if pj else ch[0]
            acc = pj.get("accroche")
            r = ajuste_auto(zone, nom, max(10, cible - (acc["fin"] - acc["debut"] if acc else 0)), pj["segments"])
            return self._json({"ok": bool(r), "segments": r or [], "message": "" if r else "Pas de son à analyser dans cette vidéo."})

        if chemin == "/api/accroche":
            zone, nom = str(donnees.get("zone")), str(donnees.get("nom"))
            ch = charge_projet(zone, nom)
            if not ch:
                return self._json({"ok": False, "message": "Vidéo introuvable."})
            pj = donnees.get("projet") if isinstance(donnees.get("projet"), dict) else None
            a = trouve_accroche(zone, nom, valide_projet(pj, ch[1])["segments"] if pj else None)
            return self._json({"ok": bool(a), "accroche": a, "message": "" if a else "Pas trouvé de bon extrait : choisis un passage toi-même."})

        if chemin == "/api/cible":
            nom = str(donnees.get("nom") or "")
            if not chemin_sur("amonter", nom):
                return self._json({"ok": False})
            c = lit_cibles()
            v = _nombre(donnees.get("cible"), 0, 36000, 0)
            if v >= 10:
                c[nom] = v
            else:
                c.pop(nom, None)
            ecrit_cibles(c)
            return self._json({"ok": True})

        if chemin == "/api/monter":
            nom = donnees.get("nom")
            if nom is not None and not chemin_sur("amonter", nom):
                return self._json({"ok": False, "message": "Video introuvable."})
            ok, msg = demarre(nom)
            return self._json({"ok": ok, "message": msg})

        if chemin == "/api/ouvrir":
            zone = donnees.get("zone")
            if zone == "archives" and dossier_archive(str(donnees.get("nom") or "")):
                ouvre(dossier_archive(donnees["nom"]))
                return self._json({"ok": True})
            if donnees.get("nom"):
                p = chemin_sur(zone, donnees["nom"])
                if not p:
                    return self._json({"ok": False})
                ouvre(p, montrer=bool(donnees.get("montrer")))
            elif zone in ZONES:
                ZONES[zone].mkdir(parents=True, exist_ok=True)
                ouvre(ZONES[zone])
            return self._json({"ok": True})

        if chemin == "/api/vfx":
            try:
                duree = float(donnees.get("duree") or 3)
            except (TypeError, ValueError):
                duree = 3
            ok, msg = demarre_vfx(str(donnees.get("action") or "effet"), str(donnees.get("idee") or ""), duree,
                                  donnees.get("rapide") is True)
            return self._json({"ok": ok, "message": msg})
        if chemin == "/api/publication":
            z, n, a = str(donnees.get("zone")), str(donnees.get("nom")), donnees.get("action")
            if a == "lire":
                i = infos_publication(z, n)
                return self._json({"ok": bool(i), "infos": i})
            if a == "ia":
                return self._json(textes_publication_ia(z, n))
            if a == "montrer":
                return self._json({"ok": montre_publication(z, n, str(donnees.get("quoi")))})
            return self._json({"ok": sauve_publication(z, n, donnees)})
        if chemin == "/api/titres":
            return self._json(titres_ia(str(donnees.get("zone")), str(donnees.get("nom"))))
        if chemin == "/api/restaurer":
            ok, msg = restaure(str(donnees.get("nom") or ""))
            return self._json({"ok": ok, "message": msg})

        if chemin == "/api/idee":
            texte = str(donnees.get("texte", "")).strip().replace("\r", " ").replace("\n", " ")[:500]
            if not texte:
                return self._json({"ok": False})
            with open(IDEES, "a", encoding="utf-8") as f:
                f.write(time.strftime("%Y-%m-%d %H:%M") + " | " + texte + "\n")
            return self._json({"ok": True})

        self._json({"erreur": "introuvable"}, 404)


def ouvre_fenetre(url: str) -> None:
    if sys.platform.startswith("win"):
        try:  # fenetre d'appli, sans barre d'adresse, agrandie, barre de titre sombre (theme-color)
            profil = Path(os.environ.get("LOCALAPPDATA") or MAISON) / "StudioDarkTomato" / "fenetre"
            # Edge a part (son propre profil) : sinon un Edge deja ouvert ignore ces options
            subprocess.Popen(["cmd", "/c", "start", "", "msedge", f"--app={url}", "--start-maximized",
                              f"--user-data-dir={profil}", "--no-first-run", "--no-default-browser-check",
                              "--disable-features=msEdgeSidebarV2,msHubApps,msImplicitSignin"],
                             creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
            return
        except OSError:
            pass
    webbrowser.open(url)


# ---------- Mises a jour (depot GitHub public, au bouton de Max) ----------
DEPOT_MAJ = "Adx51/studio-darktomato"
URL_MAJ = os.environ.get("STUDIO_URL_MAJ") or f"https://raw.githubusercontent.com/{DEPOT_MAJ}/main/"
FICHIERS_MAJ = ("studio.py", "emoji3d.json")   # jamais usine.py (l'usine de Max), jamais ses reglages
maj = {"etat": "rien", "version": "", "notes": "", "message": "", "vu": 0.0}


def _telecharge_maj(nom: str, limite: int) -> bytes:
    req = urllib.request.Request(URL_MAJ + nom, headers={"User-Agent": "StudioDarkTomato/" + VERSION,
                                                         "Cache-Control": "no-cache"})
    with urllib.request.urlopen(req, timeout=30) as r:
        donnees = r.read(limite + 1)
    if len(donnees) > limite:
        raise ValueError(f"{nom} trop gros")
    return donnees


def _manifeste() -> dict:
    m = json.loads(_telecharge_maj("version.json", 64_000))
    v = str(m.get("version", ""))
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}[a-z]{1,2}", v):
        raise ValueError("version illisible")
    fichiers = m.get("fichiers")
    if not isinstance(fichiers, dict) or set(fichiers) - set(FICHIERS_MAJ) or "studio.py" not in fichiers:
        raise ValueError("liste de fichiers refusee")
    for nom, f in fichiers.items():
        if not (isinstance(f, dict) and re.fullmatch(r"[0-9a-f]{64}", str(f.get("sha256", "")))
                and isinstance(f.get("taille"), int) and 0 < f["taille"] <= 30_000_000):
            raise ValueError(f"empreinte de {nom} refusee")
    return {"version": v, "notes": str(m.get("notes", ""))[:300], "fichiers": fichiers}


def _plus_recente(v: str) -> bool:
    cle = lambda x: (x[:10], len(x), x)  # 2026-12-22b > 2026-12-22a ; 2026-12-22aa > 2026-12-22z
    return cle(v) > cle(VERSION)


def cherche_maj() -> None:
    try:
        m = _manifeste()
        if _plus_recente(m["version"]):
            maj.update(etat="dispo", version=m["version"], notes=m["notes"], message="")
        elif maj["etat"] != "installation":
            maj.update(etat="a_jour", version=m["version"], notes="", message="")
    except Exception as e:  # noqa: BLE001  (pas d'Internet, GitHub absent : on reessaie plus tard)
        if maj["etat"] not in ("dispo", "installation"):
            maj.update(etat="inconnu", message=str(e)[:120])
    maj["vu"] = time.time()


def _boucle_maj() -> None:
    time.sleep(20)
    while True:
        cherche_maj()
        time.sleep(6 * 3600)


def _occupe() -> str:
    if travail["etat"] == "en_cours":
        return "Un travail tourne (usine, export ou archive) : attends qu'il finisse."
    if transcrit["etat"] == "en_cours":
        return "Des sous-titres sont en cours de création : attends qu'ils finissent."
    if vfx.get("etat") == "en_cours":
        return "L'IA d'images travaille : attends qu'elle finisse."
    return ""


def applique_maj() -> tuple[bool, str]:
    """Telecharge, verifie (empreintes + demarrage d'essai), remplace, puis relance le studio."""
    occupe = _occupe()
    if occupe:
        return False, occupe
    try:
        m = _manifeste()
    except Exception as e:  # noqa: BLE001
        return False, f"Mise à jour introuvable : {e}"[:200]
    if not _plus_recente(m["version"]):
        return False, "Le studio est déjà à jour."
    maj.update(etat="installation", message="Téléchargement…")
    dossier = ICI / "_maj"
    neuf, ancien = dossier / "neuf", dossier / "ancien"
    try:
        shutil.rmtree(neuf, ignore_errors=True)
        neuf.mkdir(parents=True, exist_ok=True)
        for nom, f in m["fichiers"].items():
            donnees = _telecharge_maj(nom, f["taille"])
            if len(donnees) != f["taille"] or hashlib.sha256(donnees).hexdigest() != f["sha256"]:
                raise ValueError(f"{nom} abîmé pendant le téléchargement")
            (neuf / nom).write_bytes(donnees)
        maj["message"] = "Vérification…"
        compile((neuf / "studio.py").read_bytes(), "studio.py", "exec")
        essai = subprocess.run([sys.executable, str(neuf / "studio.py"), "--auto-test"], cwd=str(ICI),
                               capture_output=True, text=True, timeout=60,
                               creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        if essai.returncode != 0 or "AUTO-TEST OK" not in essai.stdout:
            raise ValueError("la nouvelle version ne démarre pas, on garde l'actuelle")
        shutil.rmtree(ancien, ignore_errors=True)
        ancien.mkdir(parents=True, exist_ok=True)
        for nom in m["fichiers"]:
            if (ICI / nom).exists():
                shutil.copy2(ICI / nom, ancien / nom)   # retour possible : copier _maj\ancien\studio.py a la place
        for nom in m["fichiers"]:
            os.replace(neuf / nom, ICI / nom)
    except Exception as e:  # noqa: BLE001
        maj.update(etat="dispo", message=f"Mise à jour ratée : {e}"[:200])
        return False, maj["message"]
    maj["message"] = "Redémarrage…"
    pythonw = Path(sys.executable).with_name("pythonw.exe")
    exe = str(pythonw if pythonw.exists() else Path(sys.executable))
    subprocess.Popen([exe, str(ICI / "studio.py"), "--sans-fenetre"], cwd=str(ICI),
                     creationflags=getattr(subprocess, "DETACHED_PROCESS", 0) | getattr(subprocess, "CREATE_NO_WINDOW", 0))
    return True, f"✅ Version {m['version']} installée, le studio redémarre…"


def auto_test() -> int:
    """Demarrage d'essai d'une nouvelle version, sans rien toucher : la page et l'etat doivent repondre."""
    serveur = ThreadingHTTPServer(("127.0.0.1", 0), Studio)
    threading.Thread(target=serveur.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{serveur.server_address[1]}"
    try:
        for chemin in ("/", "/api/etat"):
            req = urllib.request.Request(base + chemin, headers={"Host": f"127.0.0.1:{serveur.server_address[1]}"})
            with urllib.request.urlopen(req, timeout=30) as r:
                if r.status != 200:
                    return 1
                r.read()
    except Exception as e:  # noqa: BLE001
        print("AUTO-TEST KO", e)
        return 1
    finally:
        serveur.shutdown()
    print("AUTO-TEST OK", VERSION)
    return 0


def ferme_ancien() -> bool:
    """Demande au studio deja lance (version precedente) de laisser la place."""
    try:
        jeton = FICHIER_JETON.read_text(encoding="utf-8").strip()
        req = urllib.request.Request(f"http://127.0.0.1:{PORT}/api/quitter", data=b"{}", method="POST",
                                     headers={"X-Studio": jeton, "Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=3) as r:
            if not json.load(r).get("ok"):
                return False
    except Exception:
        return False
    time.sleep(1.5)
    return True


def main() -> None:
    if "--auto-test" in sys.argv:
        sys.exit(auto_test())
    serveur = None
    ferme_ancien()
    for port in PORTS:  # 8765 d'abord ; si un tres vieux studio le garde, le suivant
        try:
            serveur = ThreadingHTTPServer(("127.0.0.1", port), Studio)
            break
        except OSError:
            continue
    if serveur is None:
        ouvre_fenetre(f"http://127.0.0.1:{PORT}/")
        return
    url = f"http://127.0.0.1:{serveur.server_address[1]}/"
    try:
        FICHIER_JETON.write_text(JETON, encoding="utf-8")
    except OSError:
        pass
    for d in ZONES.values():
        d.mkdir(parents=True, exist_ok=True)
    threading.Thread(target=nettoie_doublons, daemon=True).start()
    threading.Thread(target=_boucle_maj, daemon=True).start()
    print("Studio DarkTomato : " + url + "  (laisse cette fenetre ouverte)")
    if "--sans-fenetre" not in sys.argv:
        threading.Timer(0.6, ouvre_fenetre, args=(url,)).start()
    serveur.serve_forever()


PAGE = r"""<!DOCTYPE html>
<html lang="fr"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#0f0c13"><meta name="color-scheme" content="dark">
<title>Studio DarkTomato</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'%3E%3Ccircle cx='32' cy='36' r='24' fill='%23ff4a3d'/%3E%3Cpath d='M32 14l5 7 8-3-5 7 8 3-10 1-6 6-6-6-10-1 8-3-5-7 8 3z' fill='%233ddc84'/%3E%3C/svg%3E">
<style>
:root{--fond:#0d0b10;--carte:#17131c;--carte2:#201a27;--ligne:#2e2636;--texte:#f3eef6;--doux:#a99db3;
--tomate:#ff4a3d;--tomate2:#ff7a45;--feuille:#3ddc84;--jaune:#ffd23f;--r:16px}
*{box-sizing:border-box}
html,body{margin:0;background:var(--fond);color:var(--texte);
font-family:"Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;font-size:15px}
body{background:radial-gradient(1200px 500px at 85% -10%,#ff4a3d22,transparent 60%),
radial-gradient(900px 400px at -10% 110%,#3ddc8414,transparent 60%),var(--fond);min-height:100vh}
h1,h2,.gros{font-family:Bahnschrift,"Segoe UI Variable Display","Segoe UI",sans-serif;letter-spacing:.3px}
.bandeau{display:flex;align-items:center;gap:16px;padding:22px 32px 10px}
.bandeau svg{width:58px;height:58px;filter:drop-shadow(0 6px 18px #ff4a3d55)}
.bandeau h1{margin:0;font-size:30px;font-weight:700}
.bandeau h1 b{color:var(--tomate)}
.bandeau .salut{color:var(--doux);margin-top:2px}
.bandeau .compteurs{margin-left:auto;display:flex;gap:10px}
.pastille{background:var(--carte);border:1px solid var(--ligne);border-radius:999px;padding:8px 14px;color:var(--doux);white-space:nowrap}
.pastille b{color:var(--texte);font-size:17px;margin-right:4px}
main{padding:10px 32px 40px;display:grid;grid-template-columns:minmax(320px,400px) 1fr;gap:24px;align-items:start}
section{background:var(--carte);border:1px solid var(--ligne);border-radius:var(--r);padding:18px}
section+section{margin-top:24px}
h2{margin:0 0 12px;font-size:19px;display:flex;align-items:center;gap:10px}
h2 .num{background:var(--tomate);color:#fff;border-radius:8px;width:26px;height:26px;display:grid;place-items:center;font-size:15px}
h2 .act{margin-left:auto}
button{font:inherit;cursor:pointer;border:0;border-radius:12px;padding:9px 14px;color:var(--texte);background:var(--carte2);
border:1px solid var(--ligne);transition:transform .08s,background .15s}
button:hover{background:#2a2232}button:active{transform:scale(.97)}
button.go{background:linear-gradient(135deg,var(--tomate),var(--tomate2));border:0;font-weight:700;color:#fff;box-shadow:0 6px 18px #ff4a3d44}
button.go:hover{filter:brightness(1.08)}
button:disabled{opacity:.45;cursor:not-allowed;transform:none}
button.petit{padding:6px 10px;font-size:13px;border-radius:10px}
.rush{display:flex;align-items:center;gap:12px;padding:12px;border-radius:12px;background:var(--carte2);margin-bottom:10px}
.rush .nom{font-weight:600;word-break:break-all}.rush .info{color:var(--doux);font-size:13px;margin-top:3px}
.rush .droite{margin-left:auto;display:flex;gap:6px;flex-shrink:0}
.etiq{display:inline-block;font-size:12px;padding:2px 8px;border-radius:999px;background:#3ddc8422;color:var(--feuille);margin-left:6px}
.vide{color:var(--doux);text-align:center;padding:18px 8px;border:2px dashed var(--ligne);border-radius:12px}
.travail{margin-top:4px}
.etapes{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin:12px 0}
.etape{background:var(--carte2);border-radius:10px;padding:10px;text-align:center;color:var(--doux);font-size:13px;border:1px solid transparent}
.etape .ic{font-size:20px;display:block;margin-bottom:2px}
.etape.fait{color:var(--feuille);border-color:#3ddc8455}
.etape.encours{color:var(--texte);border-color:var(--tomate);animation:pulse 1.4s infinite}
@keyframes pulse{50%{box-shadow:0 0 0 4px #ff4a3d22}}
.journal{background:#09070c;border-radius:10px;padding:10px;height:170px;overflow:auto;font:12px/1.45 Consolas,monospace;color:#cfc3d8;white-space:pre-wrap}
.statut{font-weight:700}.statut.ok{color:var(--feuille)}.statut.ko{color:var(--tomate)}
.onglets{display:flex;gap:8px;margin-bottom:14px}
.onglets button.actif{background:var(--texte);color:var(--fond);border-color:var(--texte);font-weight:700}
.grille{display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:14px}
.grille.longues{grid-template-columns:repeat(auto-fill,minmax(340px,1fr))}
.vid{background:var(--carte2);border-radius:14px;overflow:hidden;border:1px solid var(--ligne)}
.vid video{width:100%;display:block;background:#000;aspect-ratio:9/16;object-fit:cover}
.longues .vid video{aspect-ratio:16/9;object-fit:contain}
.vid .bas{padding:10px}.vid .nom{font-size:13px;font-weight:600;word-break:break-all}
.vid .boutons{display:flex;gap:6px;margin-top:8px;flex-wrap:wrap}
.ia{background:var(--carte2);border-radius:12px;padding:12px;margin-bottom:12px}
.ia .titre{color:var(--jaune);font-weight:700;margin-bottom:6px}
.ia .l{display:flex;gap:8px;align-items:flex-start;padding:4px 0;border-bottom:1px solid #ffffff0d}
.ia .l span{flex:1;white-space:pre-wrap}
.idee{display:flex;gap:8px}.idee input{flex:1;font:inherit;padding:10px 12px;border-radius:12px;border:1px solid var(--ligne);background:#0b090e;color:var(--texte)}
.toast{position:fixed;left:50%;bottom:26px;transform:translateX(-50%) translateY(20px);background:var(--texte);color:var(--fond);padding:12px 18px;border-radius:12px;font-weight:700;opacity:0;transition:.25s;pointer-events:none;z-index:9}
.toast.vu{opacity:1;transform:translateX(-50%)}
canvas#fete{position:fixed;inset:0;pointer-events:none;z-index:8}
.verif{display:flex;align-items:flex-start;gap:10px;padding:7px 2px;border-bottom:1px solid #ffffff0a}
.verif:last-child{border-bottom:0}
.point{width:11px;height:11px;border-radius:50%;flex-shrink:0;margin-top:5px;background:var(--feuille);box-shadow:0 0 8px #3ddc8499}
.point.ko{background:var(--tomate);box-shadow:0 0 8px #ff4a3d99}.point.attention{background:var(--jaune);box-shadow:0 0 8px #ffd23f88}
.verif .aide{color:var(--doux);font-size:12.5px;margin-top:2px}
#resume{font-size:14px;font-weight:700}#resume.ok{color:var(--feuille)}#resume.ko{color:var(--tomate)}#resume.attention{color:var(--jaune)}
.alerte{background:#ff4a3d22;border:1px solid var(--tomate);border-radius:12px;padding:12px;margin:0 32px 10px}
@media (max-width:900px){main{grid-template-columns:1fr}.bandeau .compteurs{display:none}}
</style></head><body>
<canvas id="fete"></canvas>
<div class="bandeau">
 <svg viewBox="0 0 64 64" aria-hidden="true"><defs><radialGradient id="g" cx=".35" cy=".35"><stop offset="0" stop-color="#ff8a6a"/><stop offset=".55" stop-color="#ff4a3d"/><stop offset="1" stop-color="#c22a22"/></radialGradient></defs>
 <circle cx="32" cy="37" r="24" fill="url(#g)"/><ellipse cx="23" cy="28" rx="6" ry="4" fill="#fff" opacity=".35" transform="rotate(-30 23 28)"/>
 <path d="M32 13l4 8 9-3-6 7 9 3-11 1-5 6-5-6-11-1 9-3-6-7 9 3z" fill="#3ddc84"/><rect x="30.5" y="6" width="3" height="9" rx="1.5" fill="#2bb56b"/>
 <rect x="17" y="34" width="12" height="7" rx="3" fill="#111"/><rect x="35" y="34" width="12" height="7" rx="3" fill="#111"/><rect x="29" y="35.5" width="6" height="2" fill="#111"/></svg>
 <div><h1>Studio <b>DarkTomato</b></h1><div class="salut" id="salut"></div></div>
 <div class="compteurs"><div class="pastille"><b id="cShorts">0</b>Shorts prêts</div><div class="pastille"><b id="cRush">0</b>rushs à monter</div><div class="pastille" id="cDisque"></div></div>
</div>
<div id="alerte"></div>
<style>#fondPub input,#fondPub textarea{background:var(--carte2);color:var(--texte);border:1px solid var(--ligne);border-radius:10px;padding:9px 10px;font:inherit;box-sizing:border-box}#fondPub textarea{resize:vertical;line-height:1.45}</style>
<div id="fondPub" onclick="if(event.target===this)fermePub()" style="position:fixed;inset:0;background:#000b;display:none;align-items:center;justify-content:center;z-index:20">
 <div style="background:var(--carte);border:1px solid var(--ligne);border-radius:var(--r);padding:20px;width:min(760px,94vw);max-height:92vh;overflow:auto">
  <h2 style="margin-top:0">📋 Préparer la publication <button class="petit act" onclick="fermePub()">✕</button></h2>
  <div style="color:var(--doux);margin-bottom:12px">Rien n'est envoyé tout seul : tu copies chaque champ dans YouTube Studio, tu vérifies, et c'est toi qui publies.</div>
  <div id="pubCorps"></div>
 </div>
</div>
<main>
 <div>
  <section>
   <h2><span class="num">1</span>À monter <button class="petit act" onclick="ouvrirDossier('amonter')">📂 Dossier</button></h2>
   <div id="rushs"></div>
   <button class="go" id="toutMonter" style="width:100%;margin-top:4px" onclick="monter(null)">🍅 Tout monter</button>
  </section>
  <section>
   <h2>🩺 État du studio <span class="act" id="resume"></span></h2>
   <div id="verifs"></div>
  </section>
  <section class="travail">
   <h2><span class="num">2</span>L'usine <span class="act statut" id="statut"></span></h2>
   <div id="quoi" style="color:var(--doux)">En attente d'une vidéo.</div>
   <div class="etapes">
    <div class="etape" id="e1"><span class="ic">✂️</span>Dérush</div>
    <div class="etape" id="e2"><span class="ic">💬</span>Sous-titres</div>
    <div class="etape" id="e3"><span class="ic">📱</span>Shorts</div>
   </div>
   <div class="journal" id="journal"></div>
  </section>
  <section>
   <h2>💡 Une idée pour le studio ?</h2>
   <div class="idee"><input id="idee" maxlength="500" placeholder="Ex. : un bouton pour faire une miniature" onkeydown="if(event.key==='Enter')envoyerIdee()"><button class="go" onclick="envoyerIdee()">Envoyer</button></div>
   <div style="color:var(--doux);font-size:13px;margin-top:8px">Elle est notée ; bientôt l'IA pourra la fabriquer toute seule.</div>
  </section>
 </div>
 <div>
  <section>
   <h2><span class="num">3</span>Prêtes à publier <button class="petit act" onclick="ouvrirDossier('pretes')">📂 Dossier</button></h2>
   <div class="onglets"><button id="oS" class="actif" onclick="onglet('shorts')">📱 Shorts</button><button id="oL" onclick="onglet('longues')">🎬 Montées</button><button id="oP" onclick="onglet('apublier')">📤 À publier <b id="nP"></b></button><button id="oA" onclick="onglet('archives')">📦 Archives</button><button id="oI" onclick="onglet('ia')">✨ Idées de l'IA</button></div>
   <div id="contenu"></div>
  </section>
 </div>
</main>
<div class="toast" id="toast"></div>
<script>
const JETON="__JETON__",PRENOM="__PRENOM__";let E=null,vue="shorts",cleContenu="",dernierEtat="",premier=true;
const $=id=>document.getElementById(id);
const esc=s=>String(s).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const taille=o=>o>1e9?(o/1e9).toFixed(1)+" Go":(o/1e6).toFixed(0)+" Mo";
function quand(t){const d=new Date(t*1000),a=new Date();const h=d.toLocaleTimeString("fr-FR",{hour:"2-digit",minute:"2-digit"});
 if(d.toDateString()===a.toDateString())return"aujourd'hui "+h;const hier=new Date(a-864e5);if(d.toDateString()===hier.toDateString())return"hier "+h;
 return d.toLocaleDateString("fr-FR",{day:"numeric",month:"short"})+" "+h}
function toast( t){const e=$("toast");e.textContent=t;e.classList.add("vu");clearTimeout(e._t);e._t=setTimeout(()=>e.classList.remove("vu"),2600)}
async function post(u,d){const r=await fetch(u,{method:"POST",headers:{"Content-Type":"application/json","X-Studio":JETON},body:JSON.stringify(d||{})});return r.json()}
async function monter(nom){const r=await post("/api/monter",{nom});toast(r.ok?"🍅 L'usine démarre !":r.message);charger()}
function ouvrirDossier(z){post("/api/ouvrir",{zone:z})}
function ouvrir(z,n,m){post("/api/ouvrir",{zone:z,nom:n,montrer:m})}
function edite(z,n){location.href="/editeur?zone="+z+"&nom="+encodeURIComponent(n)}
function url(z,n){return"/f/"+z+"/"+encodeURIComponent(n)}
async function envoyerIdee(){const t=$("idee").value.trim();if(!t)return;const r=await post("/api/idee",{texte:t});if(r.ok){$("idee").value="";toast("💡 Idée envoyée, merci !")}}
function copier(t){navigator.clipboard.writeText(t).then(()=>toast("📋 Copié"))}
async function restaurer(n){if(!confirm("Remettre cette vidéo dans « À monter » ?"))return;const r=await post("/api/restaurer",{nom:n});toast(r.message);cleContenu=""}
function onglet(o){vue=o;cleContenu="";["oS","oL","oP","oA","oI"].forEach((id,i)=>$(id).classList.toggle("actif",["shorts","longues","apublier","archives","ia"][i]===o));rendreContenu()}
const racine=n=>n.replace(/\.[^.]+$/,"").split(/_(short\d*|derush|ia|youtube|1440p?|monte|miniature\d*)/)[0];
let PUB=null,PUBZ="",PUBN="",pubMinut=null;
async function preparePub(z,n){PUBZ=z;PUBN=n;const r=await post("/api/publication",{zone:z,nom:n,action:"lire"});if(!r.ok)return toast("Vidéo introuvable");PUB=r.infos;rendPub();$("fondPub").style.display="flex"}
function fermePub(){sauvePub();$("fondPub").style.display="none"}
function sauvePub(){if(!PUB)return;clearTimeout(pubMinut);post("/api/publication",{zone:PUBZ,nom:PUBN,titre:$("pTitre").value,description:$("pDesc").value,tags:$("pTags").value,fait:PUB.fait})}
function plusTard(){clearTimeout(pubMinut);pubMinut=setTimeout(sauvePub,800)}
async function copie(id,libelle){const t=$(id).value;try{await navigator.clipboard.writeText(t)}catch(e){$(id).select();document.execCommand("copy")}toast("📋 "+libelle+" copié")}
function coche(k,b){PUB.fait[k]=b;sauvePub();rendEtapes()}
const ETAPES=[["video","Vidéo envoyée dans YouTube Studio"],["titre","Titre et description collés"],["mini","Miniature ajoutée"],["srt","Sous-titres importés (Sous-titres > Importer un fichier)"],["verif","Vérifié : public visé, pas d'info perso, musique OK"]];
const ETAPES_SHORT=[["video","Short envoyé dans YouTube Studio"],["titre","Titre et description collés"],["associee","Vidéo associée choisie (Détails du Short > Vidéo associée) : elle emmène les gens vers ta vidéo longue"],["verif","Vérifié : public visé, pas d'info perso, musique OK"]];
function rendEtapes(){$("pEtapes").innerHTML=(PUB.short?ETAPES_SHORT:ETAPES).map(([k,l])=>`<label style="display:block;margin:4px 0"><input type="checkbox" ${PUB.fait[k]?"checked":""} onchange="coche('${k}',this.checked)"> ${l}</label>`).join("")}
function choixTitre(t){$("pTitre").value=t;$("pNb").textContent=t.length+" / 100";sauvePub()}
async function iaPub(b){b.disabled=true;b.textContent="⏳ Qwen lit la vidéo…";const r=await post("/api/publication",{zone:PUBZ,nom:PUBN,action:"ia"});b.disabled=false;b.textContent="🤖 Proposer avec l'IA";
 if(!r.ok)return toast(r.message||"Pas de réponse");$("pIdees").innerHTML=r.titres.map(t=>`<button class="petit" onclick='choixTitre(${JSON.stringify(t)})'>${esc(t)}</button>`).join(" ");
 if(r.accroche){const d=$("pDesc");if(!d.value.startsWith(r.accroche))d.value=r.accroche+"\n\n"+d.value.replace(/^\s+/,"")}if(r.tags)$("pTags").value=r.tags;sauvePub()}
function montrePub(q){post("/api/publication",{zone:PUBZ,nom:PUBN,action:"montrer",quoi:q}).then(r=>{if(!r.ok)toast("Fichier introuvable")})}
function rendPub(){const p=PUB,idees=[...p.titres_usine].map(t=>`<button class="petit" onclick='choixTitre(${JSON.stringify(t)})'>${esc(t)}</button>`).join(" ");
 $("pubCorps").innerHTML=`<b>Titre</b> <span id="pNb" style="color:var(--doux);font-size:12px">${p.titre.length} / 100</span>
  <div style="display:flex;gap:6px;margin:6px 0"><input id="pTitre" maxlength="100" value="${esc(p.titre)}" style="flex:1" oninput="$('pNb').textContent=this.value.length+' / 100';plusTard()"><button class="petit" onclick="copie('pTitre','Titre')">📋 Copier</button></div>
  <div id="pIdees" style="margin-bottom:6px">${idees}</div><button class="petit" onclick="iaPub(this)">🤖 Proposer avec l'IA</button>
  <div style="margin-top:14px"><b>Description</b> <button class="petit" onclick="copie('pDesc','Description')">📋 Copier</button></div>
  <textarea id="pDesc" rows="8" style="width:100%;margin-top:6px" oninput="plusTard()">${esc(p.description)}</textarea>
  <div style="margin-top:10px"><b>Tags</b> <button class="petit" onclick="copie('pTags','Tags')">📋 Copier</button></div>
  <input id="pTags" maxlength="500" value="${esc(p.tags)}" style="width:100%;margin-top:6px" oninput="plusTard()">
  <div style="margin-top:14px"><b>Fichiers à envoyer</b><br>
   <button class="petit" onclick="montrePub('video')">🎬 Montrer la vidéo</button>
   ${p.short?"":`<button class="petit" onclick="montrePub('mini')" ${p.miniatures.length?"":"disabled title='Fais une miniature dans l’éditeur (bouton Miniature)'"}>🖼 Montrer la miniature${p.miniatures.length?"":" (aucune)"}</button>
   <button class="petit" onclick="montrePub('srt')" ${p.srt?"":"disabled title='Pas de sous-titres pour cette vidéo'"}>💬 Montrer les sous-titres (.srt)</button>`}</div>
  <div style="margin-top:14px"><b>Étapes</b><div id="pEtapes"></div></div>
  <div style="margin-top:14px;display:flex;gap:8px"><a href="https://studio.youtube.com" target="_blank" rel="noopener"><button class="go">▶️ Ouvrir YouTube Studio</button></a></div>`;rendEtapes()}
async function versPublier(z,n,vers){const r=await post("/api/deplacer",{zone:z,nom:n,vers});toast(r.message||(r.ok?(vers==="apublier"?"📤 Rangée dans « À publier »":"↩️ Remise dans Montées"):"Déplacement impossible"));charger()}
async function archiver(n){const ra=racine(n);if(!confirm(`Archiver « ${ra} » ?\n\nTout ce qui va avec (rush, montage, sous-titres, Shorts, miniatures, projet) est rangé d'un coup dans un dossier de Vidéos\\Archives, sans copie. Le derush est jeté (l'usine sait le refaire). Bouton « Remonter » pour tout remettre.`))return;
 const r=await post("/api/archiver",{racine:ra});toast(r.ok?"📦 Archivage lancé":r.message);charger()}
function salut(){const h=new Date().getHours(),p=PRENOM;$("salut").textContent=(h<6?`Encore debout, ${p} ? 🌙`:h<12?`Bonjour ${p} ☀️`:h<18?`Salut ${p} 👋`:`Bonsoir ${p} 🎮`)+" Prêt à envoyer du lourd ?"}
function rendreVerifs(){const v=E.verifs||[];const ko=v.filter(x=>!x.ok&&x.bloquant).length,att=v.filter(x=>!x.ok&&!x.bloquant).length;
 const r=$("resume");r.textContent=ko?"❌ à réparer":att?"⚠️ presque":"✅ tout est prêt";r.className="act "+(ko?"ko":att?"attention":"ok");
 $("verifs").innerHTML=v.map(x=>`<div class="verif"><span class="point ${x.ok?"":x.bloquant?"ko":"attention"}"></span><div><div>${esc(x.nom)}</div>${x.aide?`<div class="aide">${esc(x.aide)}</div>`:""}</div></div>`).join("")}
function bloque(){return(E.verifs||[]).some(x=>!x.ok&&x.bloquant)}
let voirMontes=false;
const mmss=t=>t?Math.floor(t/60)+":"+String(Math.round(t%60)).padStart(2,"0"):"";
function litMmss(x){x=String(x||"").trim();if(!x)return 0;const p=x.split(/[:h]/).map(Number);if(p.some(isNaN))return NaN;return p.length>1?p[0]*60+p[1]:p[0]*60}
async function cibleRush(nom,txt){const c=litMmss(txt);if(isNaN(c)||(c&&c<10))return toast("Écris la durée voulue, par ex. 8 ou 8:00 (= 8 minutes)");
 await post("/api/cible",{nom,cible:c});toast(c?`⏱ Après le montage, le montage sera ramené à ${mmss(c)} (modifiable dans l'éditeur)`:"Durée visée retirée")}
function rendreRushs(){const tous=E.amonter,montes=tous.filter(r=>r.monte),l=voirMontes?tous:tous.filter(r=>!r.monte);$("cRush").textContent=tous.length-montes.length;
 const occupe=E.job.etat==="en_cours"||bloque();$("toutMonter").disabled=occupe||!l.some(r=>!r.monte);
 $("rushs").innerHTML=(l.length?l.map(r=>`<div class="rush"><div style="font-size:26px">🎮</div><div><div class="nom">${esc(r.nom)}${r.monte?'<span class="etiq">✓ monté</span>':""}</div>
 <div class="info">${taille(r.taille)} · ${quand(r.date)}</div>${r.monte?"":`<div class="info" style="margin-top:4px">⏱ durée visée <input value="${mmss(r.cible)}" placeholder="optionnel, ex. 8:00" style="width:120px;background:var(--carte2);border:1px solid var(--ligne);color:inherit;border-radius:6px;padding:2px 6px" onchange='cibleRush(${JSON.stringify(r.nom)},this.value)'></div>`}</div><div class="droite">
 <button class="petit" title="Éditer à la main" onclick='edite("amonter",${JSON.stringify(r.nom)})'>✂️</button><button class="petit" title="Archiver (zip)" onclick='archiver(${JSON.stringify(r.nom)})'>📦</button>
 <button class="petit go" ${occupe?"disabled":""} onclick='monter(${JSON.stringify(r.nom)})'>${r.monte?"Refaire":"Monter"}</button></div></div>`).join("")
 :`<div class="vide">${montes.length?"Tout est monté ✅":"Aucun rush.<br>Enregistre une partie avec Streamlabs, elle arrivera ici toute seule."}</div>`)
  +(montes.length?`<div style="text-align:center;margin-top:6px"><button class="petit" onclick="voirMontes=!voirMontes;rendreRushs()">${voirMontes?"▴ Cacher les déjà montés":"▾ Déjà montés ("+montes.length+")"}</button></div>`:"")}
function rendreJob(){const j=E.job,st=$("statut");
 const noms={repos:"",en_cours:"⚙️ En cours",fini:"✅ Terminé",souci:"⚠️ Fini, avec un souci",erreur:"❌ Problème"};st.textContent=noms[j.etat]||"";st.className="act statut "+(j.etat==="fini"?"ok":j.etat==="repos"||j.etat==="en_cours"?"":"ko");
 if(j.etat==="repos")$("quoi").textContent="En attente d'une vidéo.";
 else{let t=j.video;const dur=((j.fin||Date.now()/1000)-j.debut);const mn=Math.floor(dur/60),s=Math.floor(dur%60);
  $("quoi").innerHTML=`<b>${esc(t)}</b> · ${mn} min ${String(s).padStart(2,"0")} s`}
 for(let i=1;i<=3;i++){const e=$("e"+i);e.className="etape"+(j.etape>i||j.etat==="fini"||j.etat==="souci"?" fait":j.etape===i&&j.etat==="en_cours"?" encours":"")}
 if(j.etat==="en_cours"&&j.etape===0)$("e1").className="etape encours";
 const jr=$("journal"),bas=jr.scrollTop+jr.clientHeight>=jr.scrollHeight-8;jr.textContent=j.lignes.join("\n");if(bas)jr.scrollTop=jr.scrollHeight}
function carteVideo(v,z){return`<div class="vid"><video src="${url(z,v.nom)}#t=3" preload="metadata" controls playsinline></video><div class="bas"><div class="nom">${esc(v.nom)}</div>
 <div style="color:var(--doux);font-size:12px;margin-top:2px">${taille(v.taille)} · ${quand(v.date)}</div><div class="boutons">
 <button class="petit go" onclick='edite("${z}",${JSON.stringify(v.nom)})'>✂️ Éditer</button><button class="petit" onclick='ouvrir("${z}",${JSON.stringify(v.nom)})'>Ouvrir</button><button class="petit" onclick='ouvrir("${z}",${JSON.stringify(v.nom)},true)'>📂</button>
 ${z==="apublier"?`<button class="petit go" onclick='preparePub("${z}",${JSON.stringify(v.nom)})'>📋 Préparer la publication</button><button class="petit" onclick='versPublier("${z}",${JSON.stringify(v.nom)},"pretes")'>↩️ Retirer</button>`:z==="shorts"?`<button class="petit go" onclick='preparePub("${z}",${JSON.stringify(v.nom)})'>📋 Publier ce Short</button>`:`<button class="petit" onclick='versPublier("${z}",${JSON.stringify(v.nom)},"apublier")'>📤 À publier</button>`}
 <button class="petit" title="Ranger dans un zip" onclick='archiver(${JSON.stringify(v.nom)})'>📦</button></div></div></div>`}
function rendreContenu(){if(!E)return;$("nP").textContent=E.apublier.length||"";const enCours=E.job.etat==="en_cours";let cle=vue+"|"+enCours+"|"+JSON.stringify(vue==="ia"?E.ia.map(i=>i.nom+i.texte.length):E[vue].map(v=>enCours?v.nom:v.nom+v.date));if(cle===cleContenu)return;cleContenu=cle;
 const c=$("contenu");
 if(vue==="ia"){c.innerHTML=E.ia.length?E.ia.map(i=>`<div class="ia"><div class="titre">✨ ${esc(i.racine)}</div>${i.texte.split(/\n/).filter(l=>l.trim()).map(l=>`<div class="l"><span>${esc(l)}</span><button class="petit" onclick='copier(${JSON.stringify(l.replace(/^[-*•\d.)\s]+/,""))})'>📋</button></div>`).join("")}</div>`).join("")
  :`<div class="vide">Les titres et idées proposés par l'IA apparaîtront ici après un montage.</div>`;return}
 if(vue==="archives"){c.innerHTML=E.archives.length?E.archives.map(a=>`<div class="rush"><div style="font-size:24px">📦</div><div><div class="nom">${esc(a.nom)}</div><div class="info">${taille(a.taille)} · ${quand(a.date)}</div></div><div class="droite"><button class="petit" onclick='ouvrir("archives",${JSON.stringify(a.nom)},${!a.dossier})'>📂 Voir</button>${a.dossier?`<button class="petit" onclick='restaurer(${JSON.stringify(a.nom)})'>↩ Remonter</button>`:""}</div></div>`).join("")
  :`<div class="vide">Aucune archive. Le bouton 📦 range une vidéo terminée et tout ce qui va avec dans un zip.</div>`;return}
 const l=E[vue];const zv={shorts:"shorts",longues:"pretes",apublier:"apublier"}[vue];c.className="";
 c.innerHTML=l.length?`<div class="grille ${vue==="shorts"?"":"longues"}">${l.map(v=>carteVideo(v,zv)).join("")}</div>`
  :`<div class="vide">${{shorts:"Pas encore de Short. Lance un montage à gauche 🍅",longues:"Pas encore de vidéo montée.",apublier:"Rien à publier. Le bouton 📤 sur une vidéo montée la range ici."}[vue]}</div>`}
function fete(){const cv=$("fete"),x=cv.getContext("2d");cv.width=innerWidth;cv.height=innerHeight;const cols=["#ff4a3d","#3ddc84","#ffd23f","#ff7a45","#fff"];
 const P=Array.from({length:160},()=>({x:innerWidth/2,y:innerHeight/3,vx:(Math.random()-.5)*16,vy:Math.random()*-14-4,r:Math.random()*6+4,c:cols[Math.random()*5|0],a:Math.random()*6,t:Math.random()<.25}));
 let n=0;(function f(){x.clearRect(0,0,cv.width,cv.height);P.forEach(p=>{p.vy+=.35;p.x+=p.vx;p.y+=p.vy;p.vx*=.99;p.a+=.2;x.save();x.translate(p.x,p.y);x.rotate(p.a);
 if(p.t){x.font=p.r*3+"px serif";x.fillText("🍅",0,0)}else{x.fillStyle=p.c;x.fillRect(-p.r/2,-p.r/4,p.r,p.r/2)}x.restore()});if(++n<170)requestAnimationFrame(f);else x.clearRect(0,0,cv.width,cv.height)})()}
const DERNIER={};let minuterieCharger=null;
function siChange(nom,donnees,fn){const k=JSON.stringify(donnees);if(DERNIER[nom]===k)return;DERNIER[nom]=k;fn()}
async function metsAJour(b){b.disabled=true;toast("⏳ Téléchargement de la nouvelle version…");const r=await post("/api/maj",{});toast(r.message||"…");
 if(!r.ok){b.disabled=false;return}clearTimeout(minuterieCharger);const avant=E.version;
 for(let i=0;i<40;i++){await new Promise(x=>setTimeout(x,1500));try{const t=await (await fetch("/api/etat",{cache:"no-store"})).json();if(t.version&&t.version!==avant){location.reload();return}}catch(e){}}
 toast("Le studio ne revient pas : ferme cette fenêtre et relance-le avec l’icône du bureau.")}
async function charger(){try{const r=await fetch("/api/etat");E=await r.json()}catch(e){$("alerte").innerHTML='<div class="alerte">Le studio ne répond plus. Relance-le avec l’icône du bureau.</div>';clearTimeout(minuterieCharger);minuterieCharger=setTimeout(charger,4000);return}
 const mj=E.maj||{};const al=(E.usine?"":'<div class="alerte">⚠️ usine.py est introuvable : le studio doit être dans le même dossier (Vidéos\\usine).</div>')
  +(mj.etat==="dispo"?`<div class="alerte" style="border-color:var(--feuille)">🆕 Nouvelle version du studio : <b>${esc(mj.version)}</b>${mj.notes?" — "+esc(mj.notes):""} <button class="go" onclick="metsAJour(this)" ${E.job&&E.job.etat==="en_cours"?"disabled title='Attends la fin du travail en cours'":""}>Mettre à jour</button>${mj.message?`<br><span style="color:var(--doux)">${esc(mj.message)}</span>`:""}</div>`:"")
  +(mj.etat==="installation"?`<div class="alerte">⏳ Mise à jour : ${esc(mj.message||"…")}</div>`:"");if($("alerte").innerHTML!==al)$("alerte").innerHTML=al;
 $("cShorts").textContent=E.shorts.length;$("cDisque").innerHTML=E.libre!=null?`<b>${Math.round(E.libre/1e9)}</b>Go libres`:"";
 siChange("verifs",E.verifs,rendreVerifs);
 const tape=document.activeElement&&document.activeElement.closest&&document.activeElement.closest("#rushs");
 if(!tape)siChange("rushs",[E.amonter,E.job.etat==="en_cours",bloque(),voirMontes],rendreRushs);
 siChange("job",[E.job.etat,E.job.etape,E.job.lignes.length,E.job.lignes[E.job.lignes.length-1],E.job.video,Math.floor(Date.now()/5000)],rendreJob);rendreContenu();
 const e=E.job.etat;if(!premier&&dernierEtat==="en_cours"&&e==="fini"){fete();toast("🔥 Montage terminé !");onglet("shorts")}
 if(!premier&&dernierEtat==="en_cours"&&(e==="erreur"||e==="souci"))toast(e==="souci"?"⚠️ Fini, mais une étape a raté : regarde le journal":"❌ L'usine a rencontré un problème, regarde le journal");
 dernierEtat=e;premier=false;clearTimeout(minuterieCharger);minuterieCharger=setTimeout(charger,e==="en_cours"?1500:4000)}
salut();charger();
</script></body></html>"""

EDITEUR = r"""<!DOCTYPE html>
<html lang="fr"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#0f0c13"><meta name="color-scheme" content="dark">
<title>Éditeur — Studio DarkTomato</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'%3E%3Ccircle cx='32' cy='36' r='24' fill='%23ff4a3d'/%3E%3Cpath d='M32 14l5 7 8-3-5 7 8 3-10 1-6 6-6-6-10-1 8-3-5-7 8 3z' fill='%233ddc84'/%3E%3C/svg%3E">
<style>
:root{--fond:#0d0b10;--carte:#17131c;--carte2:#201a27;--ligne:#2e2636;--texte:#f3eef6;--doux:#a99db3;
--tomate:#ff4a3d;--tomate2:#ff7a45;--feuille:#3ddc84;--jaune:#ffd23f;--violet:#a77bff}
*{box-sizing:border-box}html,body{margin:0;height:100%;background:var(--fond);color:var(--texte);
font-family:"Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;font-size:14px;overflow:hidden}
h1,.gros{font-family:Bahnschrift,"Segoe UI Variable Display","Segoe UI",sans-serif}
button{font:inherit;cursor:pointer;border:1px solid var(--ligne);border-radius:10px;padding:7px 11px;color:var(--texte);background:var(--carte2);white-space:nowrap}
button:hover{background:#2a2232}button:active{transform:scale(.97)}button:disabled{opacity:.4;cursor:not-allowed}
button.go{background:linear-gradient(135deg,var(--tomate),var(--tomate2));border:0;font-weight:700}
input{font:inherit;color:var(--texte);background:#0b090e;border:1px solid var(--ligne);border-radius:10px;padding:7px 10px}
.app{display:grid;grid-template-columns:1fr 360px;grid-template-rows:auto 1fr;height:100vh}
header{grid-column:1/3;display:flex;align-items:center;gap:12px;padding:10px 16px;border-bottom:1px solid var(--ligne);background:#120f16}
header h1{margin:0;font-size:18px}header select{font:inherit;color:var(--texte);background:var(--carte2);border:1px solid var(--ligne);border-radius:10px;padding:7px 8px}header .nom{color:var(--doux);overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:28vw}
.duree{margin-left:auto;display:flex;align-items:center;gap:8px;background:var(--carte);border:1px solid var(--ligne);border-radius:12px;padding:5px 10px}
.duree b{font-size:16px}.jauge{width:110px;height:8px;border-radius:9px;background:#2a2232;overflow:hidden}.jauge i{display:block;height:100%;background:var(--feuille);width:0}
.duree input{width:70px;text-align:center;padding:4px 6px}
#etatExport{color:var(--doux);font-size:12px;max-width:220px;overflow:hidden;white-space:nowrap;text-overflow:ellipsis}
.gauche{display:flex;flex-direction:column;min-width:0;min-height:0}
.scene{flex:1;min-height:0;display:flex;align-items:center;justify-content:center;background:#000;position:relative;overflow:hidden}
.cadre{position:relative;overflow:hidden;max-width:100%;max-height:100%;aspect-ratio:16/9;height:100%}
.cadre video{width:100%;height:100%;display:block;object-fit:contain;transition:transform .05s linear}
.txt{position:absolute;left:0;right:0;text-align:center;font-family:Arial,sans-serif;font-weight:900;pointer-events:none;
-webkit-text-stroke:0;text-shadow:0 0 4px #000,2px 2px 0 #000,-2px -2px 0 #000,2px -2px 0 #000,-2px 2px 0 #000;padding:0 4%}
.coupe{position:absolute;inset:0;display:none;align-items:center;justify-content:center;background:#000a;color:var(--doux);font-weight:700}
.outils{display:flex;flex-wrap:wrap;gap:6px;padding:8px 12px;border-top:1px solid var(--ligne);background:#120f16;align-items:center}
.outils .sep{width:1px;height:24px;background:var(--ligne);margin:0 4px}
.temps{font-variant-numeric:tabular-nums;color:var(--texte);min-width:190px;font-family:Consolas,monospace;background:#0b090e;border:1px solid var(--ligne);border-radius:8px;padding:5px 8px}
.frise{height:150px;flex-shrink:0;border-top:1px solid var(--ligne);background:#0f0c12;position:relative;overflow-x:auto;overflow-y:hidden}
.piste{position:relative;height:100%}
.regle{position:absolute;top:0;left:0;right:0;height:18px;border-bottom:1px solid var(--ligne)}
.regle span{position:absolute;top:2px;font-size:10px;color:var(--doux);transform:translateX(3px)}
.regle span::before{content:"";position:absolute;left:-3px;top:-2px;width:1px;height:18px;background:#3a3044}
.coupee{position:absolute;top:24px;height:52px;background:repeating-linear-gradient(45deg,#1b1520,#1b1520 6px,#231b29 6px,#231b29 12px);border-radius:6px}
.morceau{position:absolute;top:24px;height:52px;background:linear-gradient(180deg,#ff6a4d,#d8352a);border-radius:6px;border:1px solid #ff9a85;overflow:hidden;font-size:11px;padding:3px 5px;cursor:pointer}
.morceau.choisi{outline:2px solid #fff}.morceau.lent{background:linear-gradient(180deg,#5aa0ff,#2f6fd8);border-color:#9cc4ff}.morceau.rapide{background:linear-gradient(180deg,#ffb347,#e08a1a);border-color:#ffd08a}
.effet{position:absolute;height:22px;border-radius:6px;font-size:11px;padding:3px 6px;overflow:hidden;white-space:nowrap;cursor:pointer;color:#111;font-weight:700}
.effet.zoom{top:84px;background:var(--violet)}.effet.fx{top:84px;background:#ff7ab8}.effet.sticker{top:84px;background:#7ee0ff}
#fx{position:absolute;inset:0;pointer-events:none}#fx .voile{position:absolute;inset:0}#fx .st{position:absolute;transform:translate(-50%,-50%);line-height:1;font-family:"Segoe UI Emoji","Apple Color Emoji","Noto Color Emoji",sans-serif}
.outils select{font:inherit;color:var(--texte);background:var(--carte2);border:1px solid var(--ligne);border-radius:10px;padding:6px 8px}.effet.texte{top:110px;background:var(--jaune)}.effet.choisi{outline:2px solid #fff}
.pg{position:absolute;top:0;bottom:0;width:10px;background:#fff;opacity:.9;cursor:ew-resize;z-index:3;border-radius:3px;touch-action:none}
.pg.g{left:-3px}.pg.d{right:-3px}.pg:hover{background:var(--jaune)}
.regle{cursor:pointer}
.tete{position:absolute;top:0;bottom:0;width:2px;background:#fff;box-shadow:0 0 6px #fff;pointer-events:none}
.tete::before{content:"";position:absolute;top:0;left:-5px;border:6px solid transparent;border-top-color:#fff}
.droite{border-left:1px solid var(--ligne);display:flex;flex-direction:column;min-height:0;background:var(--carte)}
.droite h2{margin:0;padding:12px 14px;font-size:16px;border-bottom:1px solid var(--ligne);font-family:Bahnschrift,sans-serif}
.fil{flex:1;overflow:auto;padding:12px;display:flex;flex-direction:column;gap:10px}
.msg{padding:9px 11px;border-radius:12px;max-width:92%;line-height:1.35;white-space:pre-wrap}
.msg.moi{align-self:flex-end;background:#3a2330;border:1px solid #5a2f3d}.msg.ia{align-self:flex-start;background:var(--carte2);border:1px solid var(--ligne)}
.msg .acts{margin-top:6px;font-size:12px;color:var(--doux)}.msg .acts button{margin-top:6px;padding:4px 8px;font-size:12px}
.saisie{display:flex;gap:6px;padding:10px;border-top:1px solid var(--ligne)}
.onglets2{display:flex;border-bottom:1px solid var(--ligne)}.onglets2 button{flex:1;border:0;border-radius:0;padding:12px;background:transparent;font-family:Bahnschrift,sans-serif;font-size:15px;color:var(--doux)}
.onglets2 button.actif{color:var(--texte);box-shadow:inset 0 -3px 0 var(--tomate)}
.onglet{display:none;flex-direction:column;flex:1;min-height:0}.onglet.vu{display:flex}
.stbar{display:flex;flex-wrap:wrap;gap:8px;padding:10px;border-bottom:1px solid var(--ligne);font-size:12.5px;align-items:center}
.stliste{flex:1;overflow:auto;padding:6px}
.stl{display:grid;grid-template-columns:62px 1fr auto;gap:6px;padding:6px;border-radius:10px;align-items:start}
.stl.actif{background:#3a2330}.stl .tps{font:12px Consolas,monospace;color:var(--doux);background:none;border:0;padding:4px 0;text-align:left}
.stl textarea{font:inherit;color:var(--texte);background:#0b090e;border:1px solid var(--ligne);border-radius:8px;padding:5px 7px;resize:none;min-height:32px;width:100%}
.stl .bt{display:flex;flex-direction:column;gap:3px}.stl .bt button{padding:2px 6px;font-size:12px}
.stv{position:absolute;left:5%;right:5%;bottom:5%;text-align:center;font-family:Arial,sans-serif;font-weight:800;color:#fff;pointer-events:none;
text-shadow:0 0 3px #000,1px 1px 0 #000,-1px -1px 0 #000,1px -1px 0 #000,-1px 1px 0 #000}
.vfxbox{margin:8px 10px;padding:10px;border:1px solid var(--ligne);border-radius:12px;background:linear-gradient(135deg,#2a1840,#1a1424)}
.vfxbox input{min-width:0}.vfxbox input,.vfxbox select{background:var(--carte2);border:1px solid var(--ligne);color:var(--texte);border-radius:8px;padding:6px 8px}
.meme{background:var(--carte2);border:1px solid var(--ligne);border-radius:10px;padding:4px;cursor:pointer;text-align:center;font-size:11px;color:var(--doux);overflow:hidden}
.meme:hover{border-color:var(--tomate)}.meme img,.meme video{width:100%;height:70px;object-fit:contain;background:#000;border-radius:6px;display:block}
.meme div{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;margin-top:3px}
.depot{outline:3px dashed var(--tomate);outline-offset:-8px}
.effet.media{top:84px;background:#ffb347}
.effet.st{top:136px;background:#d9d2e3;color:#222;font-weight:600}.saisie input{flex:1}
.idees{display:flex;flex-wrap:wrap;gap:6px;padding:0 10px 10px}.idees button{font-size:12px;padding:5px 8px;border-radius:999px}
.panneau{padding:8px 12px;border-top:1px solid var(--ligne);font-size:13px;display:flex;gap:8px;align-items:center;flex-wrap:wrap;background:#120f16;height:76px;overflow-y:auto;flex:none;box-sizing:border-box;align-content:flex-start}
.panneau:not(.vu){color:var(--doux)}.panneau input{width:90px}
.voie{position:absolute;left:0;height:40px;border-top:1px solid #241d2a}
.voie canvas{position:absolute;left:0;top:2px;height:36px}
.voie .etiq{position:sticky;left:4px;top:2px;font-size:11px;color:var(--doux);background:#0f0c12cc;padding:1px 6px;border-radius:6px;z-index:2;display:inline-block}
.pistes{display:flex;gap:14px;align-items:center;padding:6px 12px;border-top:1px solid var(--ligne);background:#120f16;font-size:13px;flex-wrap:wrap}
.pistes .p{display:flex;gap:6px;align-items:center;background:var(--carte);border:1px solid var(--ligne);border-radius:10px;padding:4px 8px}
.pistes input[type=range]{width:110px;accent-color:var(--tomate)}.pistes .muet{opacity:.45}
.fond{position:fixed;inset:0;background:#000b;display:none;align-items:center;justify-content:center;z-index:8}
.fond.vu{display:flex}.boite{background:var(--carte);border:1px solid var(--ligne);border-radius:16px;padding:16px;width:min(980px,94vw);display:grid;grid-template-columns:1fr 260px;gap:14px}
.boite canvas{width:100%;border-radius:10px;background:#000}.boite .reglages{display:flex;flex-direction:column;gap:9px}
.boite label{font-size:12px;color:var(--doux);display:flex;flex-direction:column;gap:4px}
.toast{position:fixed;left:50%;bottom:24px;transform:translateX(-50%);background:var(--texte);color:var(--fond);padding:10px 16px;border-radius:12px;font-weight:700;opacity:0;transition:.25s;pointer-events:none;z-index:9}
.toast.vu{opacity:1}
</style></head><body>
<div class="app">
<header>
 <button onclick="location.href='/'">← Studio</button>
 <h1>✂️ Éditeur</h1><div class="nom" id="nom"></div>
 <div class="duree" title="Durée de la vidéo finale">
  <span>Finale</span><b id="dFinale">0:00</b><span class="jauge"><i id="jauge"></i></span>
  <span>visée</span><input id="cible" placeholder="ex. 8 (minutes)" title="Durée finale voulue : 8 = 8 minutes. Les meilleurs moments sont gardés tout de suite (↶ pour annuler)." onchange="changeCible()">
  <button onclick="ajusterIA()" title="Garde les meilleurs moments (son, cris, kills, parole) jusqu'à la durée visée">🎯 Ajuster</button>
  <button onclick="toutRemettre()" title="Annule toutes les coupes : la vidéo entière revient (effets et textes gardés)">↺</button>
 </div>
 <button id="btnAcc" onclick="accrocheAuto()" title="Met le meilleur extrait (4 à 10 s) tout au début, avant l'intro, pour donner envie de rester">🎣 Accroche</button>
 <button onclick="effetsAuto()" title="L'IA place toute seule les effets aux meilleurs moments">🪄 Effets auto</button>
 <div style="display:none">
 </div>
 <span id="etatExport"></span>
 <button onclick="ouvreShort()">📱 En faire un Short</button>
 <button onclick="ouvreMiniature()">🖼 Miniature</button>
 <select id="format" onchange="modifie(()=>{P.export=this.value})" title="Réglages YouTube (H.264 High, débit conseillé par YouTube, son AAC 384 kbps)"><option value="1440">YouTube 1440p (recommandé)</option><option value="1080">YouTube 1080p</option><option value="source">Taille d'origine</option></select>
 <button class="go" id="btnExport" onclick="exporter()">⬇ Exporter</button>
</header>
<div class="gauche">
 <div class="scene"><div class="cadre" id="cadre"><video id="v" preload="auto" playsinline></video><div id="fx"></div><canvas id="vfx" style="position:absolute;inset:0;width:100%;height:100%;pointer-events:none"></canvas><div class="stv" id="stv"></div><div id="textes"></div><div class="coupe" id="coupe">✂️ passage coupé</div></div></div>
 <div class="outils">
  <button onclick="lecture()" id="btnLecture" title="Espace">▶</button>
  <button onclick="saut(-5)">−5 s</button><button onclick="saut(5)">+5 s</button>
  <span class="temps" id="temps">0:00.0</span><span class="sep"></span>
  <button onclick="couperIci()" title="Touche S">✂️ Couper ici</button>
  <button onclick="supprimerMorceau()" title="Touche Suppr">🗑 Supprimer le morceau</button>
  <button onclick="vitesseMorceau(0.5)">🐢 Ralenti</button><button onclick="vitesseMorceau(2)">⚡ Accéléré</button><button onclick="vitesseMorceau(1)">Vitesse normale</button>
  <span class="sep"></span>
  <button onclick="ajoutZoom()">🔍 Zoom ici</button><button onclick="ajoutTexte()">🅣 Texte ici</button>
  <select onchange="if(this.value){ajoutFx(this.value);this.value=''}"><option value="">✨ Effet ici…</option><option value="explosion">💥 Explosion</option><option value="flash">⚡ Flash</option><option value="tremblement">📳 Tremblement</option><option value="glitch">👾 Glitch</option><option value="noir_blanc">⚫ Noir et blanc</option><option value="rage">😡 Rage</option><option value="impact">💢 Impact manga</option><option value="emoji">😂 Emoji 3D…</option></select>
  <span class="sep"></span>
  <button onclick="annuler()" title="Ctrl+Z">↶</button><button onclick="retablir()" title="Ctrl+Y">↷</button>
  <span class="sep"></span><button onclick="echelle(1/1.6)">−</button><button onclick="echelle(1.6)">＋</button>
 </div>
 <div class="panneau" id="panneau"></div>
 <div class="pistes" id="pistes"></div>
 <div class="frise" id="frise"><div class="piste" id="piste"></div></div>
</div>
<div class="droite">
 <div class="onglets2"><button class="actif" id="tIA" onclick="onglet2('IA')">🤖 IA</button><button id="tMM" onclick="onglet2('MM')">😂 Mèmes</button><button id="tST" onclick="onglet2('ST')">💬 Sous-titres</button><button id="tIO" onclick="onglet2('IO')">🎬 Intro</button></div>
 <div class="onglet" id="oIO">
  <div class="stbar"><button onclick="post('/api/ouvrir',{zone:'intros'})">📂 Dossier Intro Outro</button><button onclick="$('choixIntro').click()">＋ Ajouter une vidéo</button><input type="file" id="choixIntro" multiple accept="video/*" style="display:none" onchange="deposeIntros(this.files)"></div>
  <div id="ioCorps" style="padding:10px 12px;overflow:auto"></div>
 </div>
 <div class="onglet" id="oMM">
  <div class="stbar"><button onclick="post('/api/ouvrir',{zone:'memes'})">📂 Dossier Mèmes</button><button onclick="$('choixMeme').click()">＋ Ajouter des fichiers</button><input type="file" id="choixMeme" multiple accept="image/*,video/*" style="display:none" onchange="deposeFichiers(this.files)"><span style="color:var(--doux)">ou glisse-les sur la vidéo</span></div>
  <div class="vfxbox"><b>🎆 Créer un effet avec l'IA</b> <span style="color:var(--doux);font-size:12px">sur ta carte graphique, gratuit</span>
   <div style="display:flex;gap:6px;margin-top:6px"><input id="vfxIdee" maxlength="200" placeholder="ex : explosion de feu, éclair bleu, portail violet" style="flex:1" onkeydown="if(event.key==='Enter')creeVfx()">
   <select id="vfxDuree"><option value="2">2 s</option><option value="3" selected>3 s</option><option value="4">4 s</option></select><select id="vfxQualite" title="Rapide : environ 40 % plus vite, rendu un peu moins fin"><option value="qualite">✨ Qualité</option><option value="rapide">⚡ Rapide</option></select><button class="go" id="vfxBtn" onclick="creeVfx()">Créer</button></div>
   <div id="vfxInfo" style="font-size:12px;color:var(--doux);margin-top:6px"></div></div>
  <div class="stliste" id="memes" style="display:grid;grid-template-columns:repeat(auto-fill,minmax(100px,1fr));gap:8px;align-content:start"></div>
 </div>
 <div class="onglet" id="oST">
  <div class="stbar"><label><input type="checkbox" id="voirSt" onchange="modifie(()=>{P.voirSt=this.checked})"> Voir sur la vidéo</label>
   <label><input type="checkbox" id="incruster" onchange="modifie(()=>{P.incruster=this.checked})"> Incruster à l'export</label>
   <button onclick="ajoutST()">＋ Phrase ici</button><span id="stInfo" style="color:var(--doux)"></span></div>
  <div id="stBandeau"></div>
  <div class="stliste" id="stliste"></div>
 </div>
 <div class="onglet vu" id="oIA">
 <div class="fil" id="fil"><div class="msg ia">Salut ! Dis-moi ce que tu veux changer, je le fais et tu le vois tout de suite. Exemples : « zoom sur le kill à 3:42 », « mets NOOON en rouge quand je meurs », « coupe le passage dans l'avion », « ralenti de 2:10 à 2:15 ».</div></div>
 <div class="idees"><button onclick="suggere('Zoom ici pendant 2 secondes')">🔍 zoom ici</button><button onclick="suggere('Ajoute un texte NOOON en rouge ici')">💬 NOOON ici</button><button onclick="suggere('Coupe les passages où il ne se passe rien')">✂️ couper le vide</button><button onclick="suggere('Explosion ici')">💥 explosion ici</button><button onclick="effetsAuto()">🪄 effets auto</button></div>
 <div class="saisie"><input id="question" placeholder="Ta demande…" onkeydown="if(event.key==='Enter')envoyer()"><button class="go" onclick="envoyer()">➤</button></div>
 </div>
</div>
</div>
<div class="toast" id="toast"></div>
<div class="fond" id="fond3d" onclick="if(event.target===this)this.classList.remove('vu')"><div class="boite" style="display:block;width:min(760px,94vw)">
 <b class="gros" style="font-size:17px">😂 Choisis un emoji 3D</b> <span style="color:var(--doux);font-size:12px">(ou tape n'importe quel emoji :)</span> <input id="emojiLibre" style="width:70px" maxlength="8" onkeydown="if(event.key==='Enter'&&this.value.trim())choisit3d(this.value.trim())">
 <div id="grille3d" style="display:grid;grid-template-columns:repeat(auto-fill,minmax(64px,1fr));gap:8px;margin-top:12px;max-height:60vh;overflow:auto"></div></div></div>
<div class="fond" id="fondShort" onclick="if(event.target===this)this.classList.remove('vu')"><div class="boite" style="max-width:520px">
 <div class="reglages" style="width:100%"><b class="gros" style="font-size:17px">📱 En faire un Short</b>
  <span style="color:var(--doux);font-size:13px">Le Short reprend ton montage (coupes, effets, mèmes, zooms, son) sur le passage choisi, en vertical 1080×1920.</span>
  <label>Début<input id="shDebut" style="width:110px"> <button class="petit" onclick="$('shDebut').value=hms(v.currentTime,1);infoShort()">⏱ ici</button></label>
  <label>Fin<input id="shFin" style="width:110px"> <button class="petit" onclick="$('shFin').value=hms(v.currentTime,1);infoShort()">⏱ ici</button></label>
  <div id="shInfo" style="font-size:13px"></div>
  <label>Mise en page<select id="shMise"><option value="tomate">ma tête (tomate) en haut + jeu en dessous</option><option value="centre">plein écran, recadré au centre</option></select></label>
  <label><input type="checkbox" id="shSt" checked> sous-titres (ceux que tu as corrigés)</label>
  <button class="go" onclick="lanceShort()">📱 Fabriquer le Short</button>
 </div></div></div>
<div class="fond" id="fondMini" onclick="if(event.target===this)this.classList.remove('vu')"><div class="boite">
 <canvas id="mini" width="1280" height="720"></canvas>
 <div class="reglages"><b class="gros" style="font-size:17px">🖼 Miniature YouTube</b>
  <label>Titre<input id="mTexte" maxlength="40" value="NOOON 😱" oninput="dessineMini()"></label>
  <label>Couleur<select id="mCouleur" onchange="dessineMini()"><option value="#FFD23F">jaune</option><option value="#FFFFFF">blanc</option><option value="#FF4A3D">rouge</option><option value="#3DDC84">vert</option></select></label>
  <label>Taille<input type="range" id="mTaille" min="60" max="220" value="150" oninput="dessineMini()"></label>
  <label>Position<select id="mPos" onchange="dessineMini()"><option value="bas">bas</option><option value="haut">haut</option><option value="milieu">milieu</option></select></label>
  <label>Image plus vive<input type="range" id="mVif" min="100" max="160" value="125" oninput="dessineMini()"></label>
  <div class="vfxbox" style="margin:4px 0"><b>🎨 Fond par IA</b>
   <div style="display:flex;gap:6px;margin-top:6px"><input id="mIdee" maxlength="200" placeholder="ex : soldat dans une ville en ruines, coucher de soleil rouge" style="flex:1" onkeydown="if(event.key==='Enter')fondIA()"><button class="go" id="mIaBtn" onclick="fondIA()">Peindre</button></div>
   <div id="mIaInfo" style="font-size:12px;color:var(--doux);margin-top:6px"></div>
   <label style="margin-top:6px"><input type="checkbox" id="mMedaillon" onchange="dessineMini()" checked> ma tête de la vidéo en médaillon</label></div>
  <button onclick="titresIA()">✨ Titres par IA</button><div id="mTitres" style="display:flex;gap:6px;flex-wrap:wrap"></div>
  <button onclick="captureMini()">📸 Reprendre l'image du lecteur</button>
  <button class="go" onclick="enregistreMini()">💾 Enregistrer la miniature</button>
  <span style="font-size:12px;color:var(--doux)">Astuce : mets le lecteur sur ta meilleure tête, puis reprends l'image.</span>
 </div></div></div>
<script>
const JETON="__JETON__";const $=i=>document.getElementById(i);
const Q=new URLSearchParams(location.search),ZONE=Q.get("zone"),NOM=Q.get("nom");
let P={segments:[],effets:[],cible:0},I={duree:0,largeur:1920,hauteur:1080},AV=[],AP=[],pps=1,choisi=null,minuterie=null;
const v=$("v");
const esc=s=>String(s).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
function hms(t,dec){t=Math.max(0,t);const m=Math.floor(t/60),s=t-m*60;return m+":"+(dec?s.toFixed(1).padStart(4,"0"):String(Math.floor(s)).padStart(2,"0"))}
function lit(x){x=String(x||"").trim().replace(",",".");if(!x)return 0;const p=x.split(":").map(Number);if(p.some(isNaN))return NaN;return p.reduce((a,b)=>a*60+b,0)}
function tc(t){t=Math.max(0,t);const f=Math.floor((t%1)*(I.fps||30)),s=Math.floor(t);return [Math.floor(s/3600),Math.floor(s/60)%60,s%60,f].map(x=>String(x).padStart(2,"0")).join(":")}
let ONDES=[],imgMini=document.createElement("canvas"),dernierT=0,audioCtx=null,AUD=[],GAINS=[],mixPret=false;
// ---- mixage en direct : chaque piste joue a part, avec son volume (jusqu'a 200 %)
function preparePistes(){AUD=(P.pistes||[]).map((r,i)=>{const a=new Audio(`/api/piste?zone=${encodeURIComponent(ZONE)}&nom=${encodeURIComponent(NOM)}&piste=${i}`);a.preload="auto";return a})}
function activeMix(){if(mixPret||!AUD.length)return;try{audioCtx=audioCtx||new AudioContext();audioCtx.resume();
 GAINS=AUD.map(a=>{const g=audioCtx.createGain();audioCtx.createMediaElementSource(a).connect(g).connect(audioCtx.destination);return g});mixPret=true}catch(e){}}
function mixe(){const p=P.pistes||[];const prets=mixPret&&AUD.every(a=>a.readyState>=2);
 if(!prets){const p0=p[0];if(p0){v.muted=p0.muet;v.volume=Math.min(1,p0.volume)}AUD.forEach(a=>{if(!a.paused)a.pause()});return}
 v.muted=true;AUD.forEach((a,i)=>{const r=p[i]||{volume:1,muet:false};GAINS[i].gain.value=r.muet?0:r.volume;if(a.playbackRate!==v.playbackRate)a.playbackRate=v.playbackRate;
  if(Math.abs(a.currentTime-v.currentTime)>.15)a.currentTime=v.currentTime;if(v.paused){if(!a.paused)a.pause()}else if(a.paused)a.play().catch(()=>{})})}
function boum(f){try{audioCtx=audioCtx||new AudioContext();const a=audioCtx,n=a.sampleRate*1.6|0,b=a.createBuffer(1,n,a.sampleRate),d=b.getChannelData(0);let last=0;
 for(let i=0;i<n;i++){const w=Math.random()*2-1;last=(last+.02*w)/1.02;d[i]=last*3.5}const s=a.createBufferSource();s.buffer=b;const lp=a.createBiquadFilter();lp.type="lowpass";lp.frequency.value=140;
 const g=a.createGain();g.gain.setValueAtTime(0,a.currentTime);g.gain.linearRampToValueAtTime(Math.min(1.5,1.1*(f||1)),a.currentTime+.01);g.gain.exponentialRampToValueAtTime(.001,a.currentTime+1.5);
 s.connect(lp).connect(g).connect(a.destination);s.start()}catch(err){}}
function nomPiste(i){return (I.pistes>=2?["Tout le son","Micro seul","Jeu"][i]:"Son")||("Piste "+(i+1))}
function rendPistes(){const p=P.pistes||[];$("pistes").innerHTML=p.length?"🔊 "+p.map((r,i)=>`<span class="p ${r.muet?"muet":""}"><b>${i+1}</b> ${nomPiste(i)} <button onclick="muet(${i})">${r.muet?"🔇":"🔈"}</button><input type="range" min="0" max="200" value="${Math.round(r.volume*100)}" onchange="volume(${i},this.value/100)" title="Volume"> ${Math.round(r.volume*100)} %</span>`).join("")+(p.length>1?`<span style="color:var(--doux);font-size:12px">mixage en direct : ce que tu entends = l'export</span>`:""):"🔇 Pas de son dans cette vidéo"}
function muet(i){modifie(()=>{P.pistes[i].muet=!P.pistes[i].muet})}
function volume(i,x){modifie(()=>{P.pistes[i].volume=x})}
async function chargeOndes(){for(let i=0;i<(I.pistes||0);i++){try{const r=await (await fetch(`/api/onde?zone=${encodeURIComponent(ZONE)}&nom=${encodeURIComponent(NOM)}&piste=${i}`)).json();ONDES[i]=r.pics||[]}catch(e){ONDES[i]=[]}}dessine()}
function dessineOndes(L){(P.pistes||[]).forEach((r,i)=>{const c=$("onde"+i);if(!c)return;const W=Math.min(L,30000);c.width=W;c.height=36;c.style.width=L+"px";
 const x=c.getContext("2d"),pk=ONDES[i]||[];x.clearRect(0,0,W,36);x.fillStyle=r.muet?"#4a3f55":i===0?"#3ddc84":"#5aa0ff";
 const n=pk.length;if(!n)return;for(let px=0;px<W;px++){const k=Math.floor(px/W*n),h=Math.max(1,pk[k]*34*Math.min(1,r.volume));x.fillRect(px,18-h/2,1,h)}})}
function ouvreShort(){v.pause();const sg=P.segments[choisiSeg],a=sg?sg.debut:v.currentTime,b=sg?sg.fin:Math.min(I.duree,v.currentTime+30);
 $("shDebut").value=hms(a,1);$("shFin").value=hms(b,1);infoShort();$("fondShort").classList.add("vu")}
function dureeShort(a,b){let d=0;for(const s of P.segments){const x=Math.max(a,s.debut),y=Math.min(b,s.fin);if(y>x)d+=(y-x)/s.vitesse}return d}
function infoShort(){const a=lit($("shDebut").value),b=lit($("shFin").value);if(isNaN(a)||isNaN(b)||b<=a)return $("shInfo").innerHTML="⚠️ La fin doit être après le début";
 const d=dureeShort(a,b);$("shInfo").innerHTML=`Durée du Short : <b>${hms(d,1)}</b> ${d>60?"<span style='color:var(--jaune)'>· plus de 60 s : YouTube le classera peut-être en vidéo normale</span>":"✅"}`}
async function lanceShort(){const a=lit($("shDebut").value),b=lit($("shFin").value);if(isNaN(a)||isNaN(b)||b<=a)return toast("Vérifie le début et la fin");
 try{await post("/api/projet",{zone:ZONE,nom:NOM,projet:P});await preparerCalques()}catch(e){return toast("Préparation des effets ratée")}
 const r=await post("/api/exporter",{zone:ZONE,nom:NOM,projet:P,short:{debut:a,fin:b,mise:$("shMise").value,soustitres:$("shSt").checked}});
 toast(r.ok?"📱 Short lancé : il arrivera dans l'onglet Shorts":r.message);if(r.ok){$("fondShort").classList.remove("vu");suivi()}}
["shDebut","shFin"].forEach(i=>setTimeout(()=>$(i)&&$(i).addEventListener("input",infoShort)));
function ouvreMiniature(){v.pause();captureMini();$("fondMini").classList.add("vu");etatVfx()}
let fondIa=null,capture=document.createElement("canvas");
async function fondIA(){const idee=$("mIdee").value.trim();if(!idee)return toast("Décris la scène");vfxCible="image";
 const r=await post("/api/vfx",{action:"image",idee,rapide:$("vfxQualite")?.value==="rapide"});toast(r.message);etatVfx()}
function chargeFondIA(n){const im=new Image();im.onload=()=>{fondIa=im;dessineMini();toast("🎨 Fond prêt !")};im.src="/api/fondia?nom="+encodeURIComponent(n)}
async function titresIA(){$("mTitres").innerHTML="<span style='color:var(--doux)'>⏳ Qwen réfléchit…</span>";const r=await post("/api/titres",{zone:ZONE,nom:NOM});
 $("mTitres").innerHTML=r.ok&&r.titres.length?r.titres.map(t=>`<button class="petit" onclick='$("mTexte").value=${JSON.stringify(t)};dessineMini()'>${esc(t)}</button>`).join(""):esc(r.message||"Pas d'idée")}
function captureMini(){for(const c of [imgMini,capture]){c.width=1280;c.height=720;const x=c.getContext("2d"),r=Math.max(1280/v.videoWidth,720/v.videoHeight)||1;
 const w=v.videoWidth*r,h=v.videoHeight*r;x.fillStyle="#000";x.fillRect(0,0,1280,720);try{x.drawImage(v,(1280-w)/2,(720-h)/2,w,h)}catch(e){}}fondIa=null;dessineMini()}
function dessineMini(){const c=$("mini"),x=c.getContext("2d"),vif=$("mVif").value/100;x.filter=`saturate(${vif}) contrast(${1+(vif-1)/2})`;
 if(fondIa){const r=Math.max(1280/fondIa.width,720/fondIa.height),w=fondIa.width*r,h=fondIa.height*r;x.drawImage(fondIa,(1280-w)/2,(720-h)/2,w,h)}else x.drawImage(imgMini,0,0);x.filter="none";
 if(fondIa&&$("mMedaillon").checked){const W=560,H=315,X=40,Y=360-H/2-40;x.save();x.shadowColor="#000";x.shadowBlur=30;x.fillStyle="#FF4A3D";x.beginPath();x.roundRect(X-10,Y-10,W+20,H+20,26);x.fill();x.restore();
  x.save();x.beginPath();x.roundRect(X,Y,W,H,18);x.clip();x.filter=`saturate(${vif})`;x.drawImage(capture,X,Y,W,H);x.restore()}
 const g=x.createLinearGradient(0,0,0,720);g.addColorStop(0,"#0000");g.addColorStop(.6,"#0000");g.addColorStop(1,"#000a");x.fillStyle=g;x.fillRect(0,0,1280,720);
 const t=$("mTexte").value.toUpperCase(),taille=+$("mTaille").value;x.font=`900 ${taille}px Impact, "Arial Black", sans-serif`;x.textAlign="center";x.textBaseline="middle";
 const y={haut:taille*.75,milieu:360,bas:720-taille*.75}[$("mPos").value];x.lineJoin="round";x.lineWidth=taille*.16;x.strokeStyle="#000";x.strokeText(t,640,y,1220);x.fillStyle=$("mCouleur").value;x.fillText(t,640,y,1220)}
async function enregistreMini(){const img=$("mini").toDataURL("image/jpeg",.92);const r=await post("/api/miniature",{zone:ZONE,nom:NOM,image:img});
 toast(r.ok?"🖼 Miniature enregistrée dans Pretes / Miniatures":"Échec de l'enregistrement");if(r.ok)$("fondMini").classList.remove("vu")}
// ================= moteur d'effets dessines (meme rendu pour l'apercu et l'export)
const CALQUES=["texte","sticker","explosion","impact"],FPSC=30;
const IMG3D={};function img3d(em){if(!IMG3D[em]){const i=new Image();i.ok=false;i.onload=()=>{i.ok=true};i.onerror=()=>{i.ko=true};i.src="/api/emoji3d?e="+encodeURIComponent(em);IMG3D[em]=i}return IMG3D[em]}
function hasard(graine){let a=0;for(const c of String(graine))a=(a*31+c.charCodeAt(0))|0;return()=>{a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
const rebond=x=>{const c1=1.70158,c3=c1+1;return 1+c3*Math.pow(x-1,3)+c1*Math.pow(x-1,2)};
const TEINTES={blanc:["#ffffff","#d9dfef","#4b5470"],jaune:["#fff7b0","#ffd23f","#9a6a06"],rouge:["#ffb4a8","#ff4a3d","#7d140c"],vert:["#c9ffdc","#3ddc84","#11683a"]};
function dessineFx(x,W,H,e,tl){const d=e.duree;if(tl<0||tl>d)return;x.save();
 if(e.type==="explosion"){const R=hasard(e.id),cx=e.x*W,cy=e.y*H,s=H*.42*e.force;
  x.globalCompositeOperation="source-over";
  for(let i=0;i<16;i++){const dep=.1+R()*.25,a=R()*6.283,di=s*(.15+R()*.55),r0=s*(.22+R()*.25),lt=tl-dep;if(lt<=0)continue;
   const al=.5*Math.min(1,lt*5)*Math.max(0,1-lt/(d-dep)),px=cx+Math.cos(a)*di*(1+lt*.6),py=cy+Math.sin(a)*di*(1+lt*.6)-lt*s*.35,r=r0*(1+lt*.9);
   const g=x.createRadialGradient(px,py,0,px,py,r);g.addColorStop(0,`rgba(55,48,46,${al})`);g.addColorStop(.6,`rgba(35,30,30,${al*.6})`);g.addColorStop(1,"rgba(20,18,18,0)");x.fillStyle=g;x.beginPath();x.arc(px,py,r,0,6.283);x.fill()}
  x.globalCompositeOperation="lighter";
  const g0=Math.min(1,tl/.32),rad=s*(.2+.8*(1-Math.pow(1-g0,3))),fd=tl<.22?1:Math.max(0,1-(tl-.22)/(d*.55));
  const boules=[[0,0,1]];for(let i=0;i<7;i++)boules.push([(R()-.5)*1.1,(R()-.5)*.9,.45+R()*.35]);
  for(const [ox,oy,k] of boules){const px=cx+ox*rad*.6,py=cy+oy*rad*.6-tl*s*.15;
   for(const [m,c] of [[1,"255,70,10"],[.72,"255,150,30"],[.42,"255,235,170"]]){const r=rad*k*m*(.9+.2*Math.sin(tl*20+ox*9));if(r<=0)continue;
    const g=x.createRadialGradient(px,py,0,px,py,r);g.addColorStop(0,`rgba(${c},${.85*fd})`);g.addColorStop(.55,`rgba(${c},${.45*fd})`);g.addColorStop(1,`rgba(${c},0)`);x.fillStyle=g;x.beginPath();x.arc(px,py,r,0,6.283);x.fill()}}
  for(let i=0;i<80;i++){const a=R()*6.283,v=s*(1.3+R()*2.6),vie=.35+R()*.9;if(tl>vie)continue;const p=v*(1-Math.exp(-tl*3.2)),q=Math.max(0,p-v*.09*(1-tl/vie));
   x.strokeStyle=`rgba(255,${190+R()*60|0},${80+R()*80|0},${1-tl/vie})`;x.lineWidth=H*(.002+R()*.004);x.lineCap="round";x.beginPath();x.moveTo(cx+Math.cos(a)*q,cy+Math.sin(a)*q+tl*tl*s*.3);x.lineTo(cx+Math.cos(a)*p,cy+Math.sin(a)*p+tl*tl*s*.4);x.stroke()}
  if(tl<.5){x.strokeStyle=`rgba(255,235,210,${(.5-tl)*1.3})`;x.lineWidth=H*.012*(1-tl*2);x.beginPath();x.arc(cx,cy,s*(.15+tl*3.4),0,6.283);x.stroke()}}
 else if(e.type==="impact"){const R=hasard(e.id+Math.floor(tl*24)),cx=e.x*W,cy=e.y*H,L=Math.hypot(W,H);x.globalCompositeOperation="source-over";
  const fd=Math.min(1,tl/.06)*Math.min(1,(d-tl)/.15);for(let i=0;i<90;i++){const a=R()*6.283,r1=H*(.28+R()*.18),w=H*(.003+R()*.012);
   x.fillStyle=`rgba(255,255,255,${(.55+R()*.45)*fd})`;x.beginPath();x.moveTo(cx+Math.cos(a)*r1,cy+Math.sin(a)*r1);x.lineTo(cx+Math.cos(a+w/L*6)*L,cy+Math.sin(a+w/L*6)*L);x.lineTo(cx+Math.cos(a-w/L*6)*L,cy+Math.sin(a-w/L*6)*L);x.closePath();x.fill()}}
 else if(e.type==="sticker"){const im=img3d(e.emoji),t=H*e.taille;let sc=rebond(Math.min(1,tl/.3));if(tl>d-.18)sc*=Math.max(0,(d-tl)/.18);
  x.translate(e.x*W,e.y*H-Math.sin(tl*3)*t*.04);x.rotate(Math.sin(tl*4.5)*.09);x.scale(sc,sc);x.shadowColor="rgba(0,0,0,.5)";x.shadowBlur=t*.1;x.shadowOffsetY=t*.06;
  if(im.ok)x.drawImage(im,-t/2,-t/2,t,t);else{x.font=`${t*.85}px "Segoe UI Emoji","Noto Color Emoji",sans-serif`;x.textAlign="center";x.textBaseline="middle";x.fillText(e.emoji,0,0)}}
 else if(e.type==="texte"){const tx=String(e.texte||"").toUpperCase(),[cl,cm,cs]=TEINTES[e.couleur]||TEINTES.blanc;let t=H*.11*(e.taille||1);
  x.font=`900 ${t}px "Arial Black",Impact,sans-serif`;const lw=x.measureText(tx).width;if(lw>W*.9){t*=W*.9/lw;x.font=`900 ${t}px "Arial Black",Impact,sans-serif`}
  let sc=rebond(Math.min(1,tl/.28));if(tl>d-.15)sc*=Math.max(0,(d-tl)/.15);const ps=posDe(e,tl);
  x.translate(ps.x*W,ps.y*H);x.scale(sc,sc);x.rotate(Math.sin(tl*3)*.02);x.textAlign="center";x.textBaseline="middle";x.lineJoin="round";
  if(e.style==="neon"){x.shadowColor=cm;x.shadowBlur=t*.35;x.strokeStyle=cm;x.lineWidth=t*.09;x.strokeText(tx,0,0);x.fillStyle=cl;x.fillText(tx,0,0)}
  else if(e.style==="simple"){x.strokeStyle="#000";x.lineWidth=t*.14;x.strokeText(tx,0,0);x.fillStyle=cm;x.fillText(tx,0,0)}
  else{const p=Math.max(2,t*.1|0);for(let i=p;i>0;i--){x.fillStyle=i===p?"rgba(0,0,0,.55)":cs;x.fillText(tx,i*.55,i)}
   x.strokeStyle="#000";x.lineWidth=t*.13;x.strokeText(tx,0,0);const g=x.createLinearGradient(0,-t*.5,0,t*.5);g.addColorStop(0,cl);g.addColorStop(.55,cm);g.addColorStop(1,cs);x.fillStyle=g;x.fillText(tx,0,0);
   x.globalCompositeOperation="lighter";x.fillStyle="rgba(255,255,255,.18)";x.fillText(tx,0,-t*.04)}}
 x.restore()}
async function preparerCalques(){const fx=P.effets.filter(e=>CALQUES.includes(e.type));const W=I.largeur,H=I.hauteur,c=document.createElement("canvas");c.width=W;c.height=H;const x=c.getContext("2d");
 for(const e of fx)if(e.type==="sticker"){const im=img3d(e.emoji);for(let k=0;k<50&&!im.ok&&!im.ko;k++)await new Promise(r=>setTimeout(r,100))}
 let n0=0;for(const [j,e] of fx.entries()){const n=Math.max(1,Math.ceil(e.duree*FPSC));
  for(let dep=0;dep<n;dep+=12){const imgs=[];for(let i=dep;i<Math.min(n,dep+12);i++){x.clearRect(0,0,W,H);dessineFx(x,W,H,e,i/FPSC);imgs.push(c.toDataURL("image/png"))}
   $("etatExport").textContent=`🎨 Effets ${j+1}/${fx.length} : ${Math.round(Math.min(n,dep+12)/n*100)} %`;
   const r=await post("/api/calque",{zone:ZONE,nom:NOM,cle:e.id,depart:dep,images:imgs});if(!r.ok)throw new Error("calque")}}}
// ================= intro et outro (vrais bouts de video colles avant / apres)
let INTROS=[],IODEF={intro:"",outro:""};
async function chargeIntros(){try{const r=await (await fetch("/api/intros")).json();INTROS=r.intros||[];IODEF=r.defaut||IODEF}catch(e){INTROS=[]}rendIntros()}
function ioEffectif(k){return P[k]||""}
function ioDuree(n){const x=INTROS.find(i=>i.nom===n);return x?x.duree:0}
function rendIntros(){const opts=k=>{const cur=ioEffectif(k);return `<option value="">— Aucune —</option>`+INTROS.map(i=>`<option value="${esc(i.nom)}"${i.nom===cur?" selected":""}>${esc(i.nom)} (${Math.round(i.duree)} s)</option>`).join("")};
 const bloc=(k,titre)=>{const cur=ioEffectif(k);return `<div style="margin-bottom:14px"><b>${titre}</b><br><select style="width:100%;margin:6px 0" onchange="choixIO('${k}',this.value)">${opts(k)}</select>${cur?`<video src="/f/intros/${encodeURIComponent(cur)}" controls preload="metadata" style="width:100%;border-radius:8px;max-height:150px;background:#000"></video>`:""}</div>`};
 const total=(I.duree||0)>0?(P.segments||[]).reduce((t,x)=>t+(x.fin-x.debut)/x.vitesse,0)+ioDuree(ioEffectif("intro"))+ioDuree(ioEffectif("outro")):0;
 $("ioCorps").innerHTML=(INTROS.length?"":`<div style="color:var(--doux);margin-bottom:12px">Pas encore d'intro ni d'outro. Clique « ＋ Ajouter une vidéo » ou mets tes vidéos dans Vidéos\\Intro Outro.</div>`)
  +bloc("intro","▶️ Intro (au début)")+bloc("outro","⏹ Outro (à la fin)")
  +`<div style="color:var(--doux);font-size:12px;margin-top:4px">Rien n'est ajouté tout seul : choisis-les pour cette vidéo seulement si tu en veux. Elles sont collées à l'export et au clic « À publier », jamais dans les Shorts.${total?` Durée finale avec elles : <b>${hms(total)}</b>.`:""}</div>`}
function choixIO(k,val){modifie(()=>{P[k]=val});rendIntros()}
async function ioDefaut(){const r=await post("/api/introdefaut",{intro:ioEffectif("intro"),outro:ioEffectif("outro")});if(r.ok){IODEF=r.defaut;toast("⭐ Retenu pour tes prochaines vidéos")}}
async function deposeIntros(fs){let dernier="";for(const f of fs){if(!/^video\//.test(f.type)&&!/\.(mp4|mkv|mov|webm|m4v)$/i.test(f.name)){toast("Seulement des vidéos ici");continue}
 toast("⏳ Envoi de "+f.name+"…");const r=await (await fetch("/api/intro",{method:"POST",headers:{"X-Studio":JETON,"X-Nom":encodeURIComponent(f.name)},body:f})).json();if(r.ok)dernier=r.nom;else toast("Vidéo refusée : "+f.name)}
 await chargeIntros();if(dernier)toast("🎬 Ajoutée : "+dernier+". Choisis-la en intro ou en outro.")}
// ================= memes (images, GIF, videos de Max)
let MEMES=[];const MEDIA={};
async function chargeMemes(){try{MEMES=(await (await fetch("/api/memes")).json()).memes||[]}catch(e){MEMES=[]}
 $("memes").innerHTML=MEMES.length?MEMES.map(m=>`<div class="meme" title="${esc(m.nom)}" onclick='ajoutMeme(${JSON.stringify(m.nom)})'>${m.type==="video"?`<video src="/f/memes/${encodeURIComponent(m.nom)}#t=0.5" muted preload="metadata"></video>`:`<img src="/f/memes/${encodeURIComponent(m.nom)}">`}<div>${m.type==="video"?"🎬 ":m.type==="gif"?"🎞 ":"🖼 "}${esc(m.nom)}</div></div>`).join("")
 :`<div style="grid-column:1/-1;padding:14px;color:var(--doux)">Pas encore de mème. Glisse tes images, GIF ou vidéos sur la vidéo, ou mets-les dans le dossier Vidéos\\Memes. Astuce : les mèmes sur fond vert deviennent transparents (case « fond vert »).</div>`}
// ---- effets et fonds generes par l IA locale (stable-diffusion.cpp, Vulkan)
let VFX={},vfxMinut=null,vfxCible="effet";
async function etatVfx(){try{VFX=await (await fetch("/api/vfx")).json()}catch(e){return}const t=VFX.travail||{};
 const txt=VFX.bientot?"🛠 Bientôt : nouveau moteur d'IA d'images, plus stable, en préparation.":!VFX.pret?`🧩 IA d'images pas encore installée. <button onclick="installeModeles()">⬇ Installer l'IA d'images (≈14 Go, une seule fois)</button>`:"🟢 IA d'images prête";
 const enCours=t.etat==="en_cours",dt=enCours?Math.round(Date.now()/1000-t.debut):0;
 const ligne=enCours?`⏳ ${esc(t.message)}${t.progres>0&&t.progres<1?` · ${Math.round(t.progres*100)} %`:""} <b>${Math.floor(dt/60)}:${String(dt%60).padStart(2,"0")}</b>`:t.etat==="erreur"?esc(t.message)+" · "+txt:txt;
 ["vfxInfo","mIaInfo"].forEach(i=>{if($(i))$(i).innerHTML=ligne});["vfxBtn","mIaBtn"].forEach(i=>{if($(i))$(i).disabled=enCours||!VFX.pret});
 if(enCours){clearTimeout(vfxMinut);vfxMinut=setTimeout(etatVfx,1500);return}
 if(t.etat==="fini"&&t.fichier&&vfxCible==="effet"&&VFX._vu!==t.fichier){VFX._vu=t.fichier;vfxCible="";await chargeMemes();ajoutMeme(t.fichier);toast("🎆 Effet créé et posé sur la vidéo !")}
 if(t.etat==="fini"&&t.image&&vfxCible==="image"){vfxCible="";chargeFondIA(t.image)}}
async function creeVfx(){const idee=$("vfxIdee").value.trim();if(!idee)return toast("Décris ton effet");vfxCible="effet";
 const r=await post("/api/vfx",{action:"effet",idee,duree:+$("vfxDuree").value,rapide:$("vfxQualite").value==="rapide"});toast(r.message);etatVfx()}
async function installeModeles(){const r=await post("/api/vfx",{action:"modeles"});toast(r.message);etatVfx()}
// ---- placement a la main : on clique-glisse sur la video ; molette = taille
const POSABLES=["texte","sticker","explosion","impact","media","zoom"];
function posDe(e,tl){if(e.type==="zoom"&&e.points&&e.points.length){const q=e.points;if(tl<=q[0][0])return {x:q[0][1],y:q[0][2]};
  for(let i=1;i<q.length;i++)if(tl<q[i][0]){const a=q[i-1],b=q[i],r=(tl-a[0])/Math.max(.01,b[0]-a[0]);return {x:a[1]+(b[1]-a[1])*r,y:a[2]+(b[2]-a[2])*r}}
  const l=q[q.length-1];return {x:l[1],y:l[2]}}
 if(e.type==="texte"&&e.x==null)return {x:.5,y:{haut:.14,milieu:.5,bas:.8}[e.position]||.5};return {x:e.x??.5,y:e.y??.5}}
let glisse=null;
function ptCadre(ev){const r=$("cadre").getBoundingClientRect();return {x:Math.max(0,Math.min(1,(ev.clientX-r.left)/r.width)),y:Math.max(0,Math.min(1,(ev.clientY-r.top)/r.height))}}
function actifs(t){return P.effets.filter(e=>POSABLES.includes(e.type)&&t>=e.debut&&t<e.debut+e.duree)}
function posePoint(e,tl,p){e.points=(e.points||[]).filter(q=>Math.abs(q[0]-tl)>.08);e.points.push([+tl.toFixed(2),+p.x.toFixed(4),+p.y.toFixed(4)]);e.points.sort((a,b)=>a[0]-b[0])}
$("cadre").addEventListener("pointerdown",ev=>{const t=v.currentTime,p=ptCadre(ev),liste=actifs(t);if(!liste.length)return;
 let e=null,mieux=1e9;for(const x of liste){const q=posDe(x,t-x.debut),d=Math.hypot(q.x-p.x,q.y-p.y)-(x.id===choisi?.08:0);if(d<mieux){mieux=d;e=x}}
 const sz=P.effets.find(x=>x.id===choisi&&x.type==="zoom"&&x.suivi&&t>=x.debut&&t<x.debut+x.duree);if(sz)e=sz,mieux=0;
 if(!e||mieux>.3)return;
 ev.preventDefault();$("cadre").setPointerCapture(ev.pointerId);AV.push(clone(P));if(AV.length>200)AV.shift();AP=[];choisi=e.id;choisiSeg=-1;
 const q=posDe(e,t-e.debut),suit=e.type==="zoom"&&e.suivi;glisse={id:e.id,dx:suit?0:q.x-p.x,dy:suit?0:q.y-p.y};bougePlace(ev);dessine()});
function bougePlace(ev){if(!glisse)return;const e=P.effets.find(x=>x.id===glisse.id);if(!e)return;const p=ptCadre(ev),n={x:Math.max(0,Math.min(1,p.x+glisse.dx)),y:Math.max(0,Math.min(1,p.y+glisse.dy))};
 if(e.type==="zoom"&&e.suivi){const tl=v.currentTime-e.debut;if(tl>=0&&tl<=e.duree)posePoint(e,tl,n)}else{e.x=+n.x.toFixed(4);e.y=+n.y.toFixed(4)}}
$("cadre").addEventListener("pointermove",bougePlace);
["pointerup","pointercancel"].forEach(k=>$("cadre").addEventListener(k,()=>{if(!glisse)return;glisse=null;sauve();dessine()}));
$("cadre").addEventListener("wheel",ev=>{const e=P.effets.find(x=>x.id===choisi);if(!e||!["texte","sticker","media","explosion","zoom"].includes(e.type))return;ev.preventDefault();
 const f=ev.deltaY<0?1.08:1/1.08;modifie(()=>{if(e.type==="texte")e.taille=Math.max(.3,Math.min(3,(e.taille||1)*f));else if(e.type==="explosion")e.force=Math.max(.3,Math.min(2,e.force*f));
  else if(e.type==="zoom")e.force=Math.max(1.05,Math.min(3,e.force*f));else e.taille=Math.max(.05,Math.min(1,e.taille*f))})},{passive:false});
function infoMeme(n){return MEMES.find(m=>m.nom===n)||{type:"image"}}
function ajoutMeme(n,x,y){const m=infoMeme(n),d=m.type==="image"?2.5:Math.max(.5,Math.min(m.duree||3,8)),id=nid();setTimeout(()=>autoFond(id),100);
 modifie(()=>P.effets.push({id,type:"media",fichier:n,debut:v.currentTime,duree:d,x:x??.5,y:y??.5,taille:/^IA_/.test(n)?.8:.5,vert:!/^IA_/.test(n)&&/green|vert|gs|chroma/i.test(n),noir:/^IA_(?!M_)/.test(n),magenta:/^IA_M_/.test(n),son:true,volume:1,decalage:0}));toast("😂 Mème ajouté : "+n)}
async function deposeFichiers(liste,x,y){let dernier=null;for(const f of liste){if(!/^(image|video)\//.test(f.type)&&!/\.(mkv|mov|webp|gif)$/i.test(f.name))continue;
 toast("⏳ Envoi de "+f.name+"…");const r=await (await fetch("/api/meme",{method:"POST",headers:{"X-Studio":JETON,"X-Nom":encodeURIComponent(f.name)},body:f})).json();if(r.ok)dernier=r.nom}
 await chargeMemes();if(dernier){ajoutMeme(dernier,x,y);onglet2("MM")}}
["dragover","dragenter"].forEach(ev=>document.addEventListener(ev,e=>{if([...e.dataTransfer.types].includes("Files")){e.preventDefault();$("cadre").classList.add("depot")}}));
document.addEventListener("dragleave",e=>{if(!e.relatedTarget)$("cadre").classList.remove("depot")});
document.addEventListener("drop",e=>{e.preventDefault();$("cadre").classList.remove("depot");if(!e.dataTransfer.files.length)return;
 const r=$("cadre").getBoundingClientRect();const dans=e.clientX>=r.left&&e.clientX<=r.right&&e.clientY>=r.top&&e.clientY<=r.bottom;
 deposeFichiers(e.dataTransfer.files,dans?(e.clientX-r.left)/r.width:.5,dans?(e.clientY-r.top)/r.height:.5)});
function sourceMedia(e){const m=infoMeme(e.fichier),cle=e.fichier;if(!MEDIA[cle]){let el;
  if(m.type==="video"){el=document.createElement("video");el.preload="auto";el.playsInline=true;el.src="/f/memes/"+encodeURIComponent(cle)}else{el=new Image();el.src="/f/memes/"+encodeURIComponent(cle)}
  MEDIA[cle]={el,video:m.type==="video",c:document.createElement("canvas")}}return MEDIA[cle]}
function dessineMedia(x,W,H,e,tl,direct){const s=sourceMedia(e),el=s.el;
 if(s.video){const voulu=e.decalage+tl;if(direct){el.muted=!e.son;el.volume=Math.min(1,e.volume);if(Math.abs(el.currentTime-voulu)>.25)el.currentTime=voulu;if(v.paused){if(!el.paused)el.pause()}else if(el.paused)el.play().catch(()=>{})}
  if(el.readyState<2)return}else if(!el.complete||!el.naturalWidth)return;
 const iw=s.video?el.videoWidth:el.naturalWidth,ih=s.video?el.videoHeight:el.naturalHeight;if(!iw)return;
 const h=H*e.taille,w=h*iw/ih;let src=el;
 if(e.vert||e.magenta||e.cle){const c=s.c,cw=Math.min(480,Math.round(w)),ch=Math.round(cw*ih/iw);if(c.width!==cw||c.height!==ch){c.width=cw;c.height=ch}
  const cx=c.getContext("2d",{willReadFrequently:true});cx.clearRect(0,0,cw,ch);cx.drawImage(el,0,0,cw,ch);const d=cx.getImageData(0,0,cw,ch),p=d.data;
  if(e.magenta)for(let i=0;i<p.length;i+=4){const k=Math.min(p[i],p[i+2])-p[i+1];if(k>110&&p[i]>150&&p[i+2]>150)p[i+3]=0;else if(k>70&&p[i]>120&&p[i+2]>120)p[i+3]=Math.min(p[i+3],255-(k-70)*6)}
  if(e.cle){const R=parseInt(e.cle.slice(1,3),16),G=parseInt(e.cle.slice(3,5),16),B=parseInt(e.cle.slice(5,7),16);
   const t=e.tol||1,s1=Math.min(.9,.16*t),s2=s1+Math.min(.5,.08*t);for(let i=0;i<p.length;i+=4){const d=Math.hypot(p[i]-R,p[i+1]-G,p[i+2]-B)/441.7;if(d<s1)p[i+3]=0;else if(d<s2)p[i+3]=Math.min(p[i+3],(d-s1)/(s2-s1)*255)}}
  if(e.vert){const t=e.tol||1;for(let i=0;i<p.length;i+=4){const r=p[i],g=p[i+1],b=p[i+2];const k=g-Math.max(r,b);if(k>40/t&&g>90/t)p[i+3]=0;else if(k>15/t&&g>70/t)p[i+3]=Math.min(p[i+3],255-(k-15/t)*10*t),p[i+1]=Math.max(r,b)}}
  cx.putImageData(d,0,0);src=c}
 else if(e.noir){const c=s.c,cw=Math.min(480,Math.round(w)),ch=Math.round(cw*ih/iw);if(c.width!==cw||c.height!==ch){c.width=cw;c.height=ch}
  const cx=c.getContext("2d",{willReadFrequently:true});cx.clearRect(0,0,cw,ch);cx.drawImage(el,0,0,cw,ch);const d=cx.getImageData(0,0,cw,ch),p=d.data;
  for(let i=0;i<p.length;i+=4){const m=Math.max(p[i],p[i+1],p[i+2]),a=Math.min(255,1.9*Math.max(0,m-26)),k=255/Math.max(1,a),px=(i/4)%cw,py=(i/4)/cw|0;
   const bo=Math.min(1,px/(.12*cw))*Math.min(1,(cw-1-px)/(.12*cw))*Math.min(1,py/(.12*ch))*Math.min(1,(ch-1-py)/(.12*ch));
   p[i]=Math.min(255,p[i]*k);p[i+1]=Math.min(255,p[i+1]*k);p[i+2]=Math.min(255,p[i+2]*k);p[i+3]=a*bo}
  cx.putImageData(d,0,0);src=c}
 x.globalAlpha=e.opacite??1;x.drawImage(src,e.x*W-w/2,e.y*H-h/2,w,h);x.globalAlpha=1}
function couleurCoins(e){const s=sourceMedia(e),el=s.el,iw=s.video?el.videoWidth:el.naturalWidth,ih=s.video?el.videoHeight:el.naturalHeight;if(!iw||(s.video&&el.readyState<2))return null;
 const c=document.createElement("canvas");c.width=64;c.height=Math.max(8,Math.round(64*ih/iw));const x=c.getContext("2d",{willReadFrequently:true});x.drawImage(el,0,0,c.width,c.height);
 const pts=[[1,1],[c.width-2,1],[1,c.height-2],[c.width-2,c.height-2],[c.width>>1,1],[1,c.height>>1]];const v=pts.map(([px,py])=>x.getImageData(px,py,1,1).data);
 const m=[0,1,2].map(k=>v.reduce((a,d)=>a+d[k],0)/v.length),ecart=Math.max(...v.map(d=>Math.hypot(d[0]-m[0],d[1]-m[1],d[2]-m[2])));
 const h=n=>Math.round(n).toString(16).padStart(2,"0");return {cle:"#"+h(m[0])+h(m[1])+h(m[2]),uni:ecart<18,noir:Math.max(...m)<40}}
function fondUni(on){const e=P.effets.find(x=>x.id===choisi);if(!e)return;if(!on)return regle("cle","");
 const r=couleurCoins(e);if(!r)return toast("Le mème n'est pas encore chargé, réessaie");regle("cle",r.cle);toast("✨ Fond retiré (couleur détectée dans les coins)")}
function autoFond(id,essai=0){const e=P.effets.find(x=>x.id===id);if(!e||e.vert||e.noir||e.magenta||e.cle)return;const r=couleurCoins(e);
 if(!r){if(essai<20)setTimeout(()=>autoFond(id,essai+1),150);return}if(r.uni&&!r.noir){const R=parseInt(r.cle.slice(1,3),16),G=parseInt(r.cle.slice(3,5),16),B=parseInt(r.cle.slice(5,7),16);
  if(G>R+60&&G>B+60)e.vert=true;else e.cle=r.cle;sauve();dessine();toast(e.vert?"✨ Fond vert détecté et retiré automatiquement":"✨ Fond uni détecté et retiré automatiquement (case à décocher si besoin)")}}
function arreteMedias(t){for(const e of P.effets)if(e.type==="media"&&(t<e.debut||t>=e.debut+e.duree)){const s=MEDIA[e.fichier];if(s&&s.video&&!s.el.paused)s.el.pause()}}
let ST=[],ST0=[],stMinut=null,stActif=-1;
function onglet2(o){if(o==="MM"){chargeMemes();etatVfx()}if(o==="IO")chargeIntros();["IA","MM","ST","IO"].forEach(x=>{$("t"+x).classList.toggle("actif",x===o);$("o"+x).classList.toggle("vu",x===o)})}
let TR={},trMinut=null;
async function chargeST(){try{const r=await (await fetch(`/api/soustitres?zone=${encodeURIComponent(ZONE)}&nom=${encodeURIComponent(NOM)}`)).json();ST=r.soustitres||[];TR=r.transcription||{}}catch(e){ST=[]}
 ST0=ST.map(x=>x.texte);rendST();dessine();clearTimeout(trMinut);
 if(TR.ici&&TR.etat==="en_cours")trMinut=setTimeout(chargeST,5000);
 else if(TR.ici&&TR.etat==="fini"&&ST.length&&!chargeST.vu){chargeST.vu=1;toast("💬 Sous-titres prêts : "+ST.length+" phrases")}}
async function creeST(){const r=await post("/api/transcrire",{zone:ZONE,nom:NOM});toast(r.message||"…");if(r.ok)chargeST()}
function rendST(){$("stInfo").textContent=ST.length?ST.length+" phrases":"";
 $("stliste").innerHTML=ST.length?ST.map((x,i)=>`<div class="stl" id="stl${i}"${REFAIT&&x.fin>REFAIT.debut&&x.debut<REFAIT.fin?' style="outline:2px solid var(--jaune);border-radius:8px"':""}><button class="tps" onclick="v.currentTime=${x.debut};v.pause()">${hms(x.debut,1)}</button>
 <textarea rows="1" oninput="ST[${i}].texte=this.value;sauveST()">${esc(x.texte)}</textarea>
 <div class="bt"><button title="Caler le début ici" onclick="ST[${i}].debut=Math.min(v.currentTime,ST[${i}].fin-0.2);sauveST();rendST();dessine()">⏱</button><button title="Retenir la correction pour les prochaines vidéos" onclick="retenir(${i})">📌</button><button title="Supprimer" onclick="ST.splice(${i},1);ST0.splice(${i},1);sauveST();rendST();dessine()">🗑</button></div></div>`).join("")
 :(TR.ici&&TR.etat==="en_cours")?`<div style="padding:14px;color:var(--doux)">⏳ ${esc(TR.message||"Création des sous-titres…")}<br>Tu peux continuer à monter pendant ce temps.</div>`
 :`<div style="padding:14px;color:var(--doux)">${TR.ici&&TR.etat==="erreur"?esc(TR.message)+"<br><br>":""}Pas encore de sous-titres pour cette vidéo.<br><br><button class="go" onclick="creeST()">📝 Créer les sous-titres</button><br><br>Tu peux aussi en ajouter à la main avec « ＋ Phrase ici ».</div>`;stActif=-1}
function sauveST(){clearTimeout(stMinut);stMinut=setTimeout(async()=>{const r=await post("/api/soustitres",{zone:ZONE,nom:NOM,soustitres:ST});if(!r.ok)toast("Sous-titres non enregistrés")},700)}
function ajoutST(){const t=v.currentTime;ST.push({debut:t,fin:Math.min(I.duree,t+2),texte:"..."});ST.sort((a,b)=>a.debut-b.debut);ST0=ST.map(x=>x.texte);sauveST();rendST();dessine();
 const i=ST.findIndex(x=>x.debut===t);const el=document.querySelector(`#stl${i} textarea`);if(el){el.focus();el.select()}}
function retenir(i){const a=(ST0[i]||"").split(/\s+/),b=(ST[i].texte||"").split(/\s+/);let k=0;while(k<a.length&&k<b.length&&a[k]===b[k])k++;
 let j=0;while(j<a.length-k&&j<b.length-k&&a[a.length-1-j]===b[b.length-1-j])j++;
 const fa=a.slice(k,a.length-j).join(" "),fb=b.slice(k,b.length-j).join(" ");const prop=fa&&fb?`${fa} => ${fb}`:" => ";const r=prompt("Correction à retenir pour les prochaines vidéos (mot faux => bon mot) :",prop);if(!r||!r.includes("=>"))return;
 const [f,bn]=r.split("=>").map(x=>x.trim());post("/api/correction",{faux:f,bon:bn}).then(x=>toast(x.ok?"📌 Retenu : l'usine corrigera « "+f+" » en « "+bn+" »":"Correction refusée"))}
function toast(t){const e=$("toast");e.textContent=t;e.classList.add("vu");clearTimeout(e._t);e._t=setTimeout(()=>e.classList.remove("vu"),2400)}
async function post(u,d){const r=await fetch(u,{method:"POST",headers:{"Content-Type":"application/json","X-Studio":JETON},body:JSON.stringify(d)});return r.json()}
const clone=o=>JSON.parse(JSON.stringify(o));
// ---------- modifications (toutes annulables)
function modifie(fn,silence){AV.push(clone(P));if(AV.length>200)AV.shift();AP=[];fn();normalise();dessine();sauve();}
function annuler(){if(!AV.length)return;AP.push(clone(P));P=AV.pop();dessine();sauve();toast("↶ Annulé")}
function retablir(){if(!AP.length)return;AV.push(clone(P));P=AP.pop();dessine();sauve()}
function normalise(){P.segments=P.segments.filter(s=>s.fin-s.debut>=0.05).sort((a,b)=>a.debut-b.debut)}
function retire(a,b){const r=[];for(const s of P.segments){if(s.fin<=a||s.debut>=b){r.push(s);continue}
 if(s.debut<a)r.push({...s,fin:a});if(s.fin>b)r.push({...s,debut:b})}P.segments=r}
function coupeA(t){const r=[];for(const s of P.segments){if(t>s.debut+0.05&&t<s.fin-0.05){r.push({...s,fin:t},{...s,debut:t})}else r.push(s)}P.segments=r}
function appliqueAction(a){
 if(a.type==="couper")retire(a.debut,a.fin);
 else if(a.type==="garder"){retire(a.debut,a.fin);P.segments.push({debut:a.debut,fin:a.fin,vitesse:1})}
 else if(a.type==="vitesse"){coupeA(a.debut);coupeA(a.fin);P.segments.forEach(s=>{if(s.debut>=a.debut-0.01&&s.fin<=a.fin+0.01)s.vitesse=a.facteur})}
 else if(a.type==="zoom")P.effets.push({id:Math.random().toString(16).slice(2,10),type:"zoom",debut:a.debut,duree:a.duree,force:a.force,x:a.x,y:a.y});
 else if(a.type==="texte")P.effets.push({id:nid(),type:"texte",debut:a.debut,duree:a.duree,texte:a.texte,position:a.position,couleur:a.couleur,style:"relief"});
 else if(a.type==="explosion"){const d=a.duree||1.6;P.effets.push({id:nid(),type:"flash",debut:a.debut,duree:.25,couleur:"orange"},{id:nid(),type:"tremblement",debut:a.debut,duree:.8,force:1.3},
  {id:nid(),type:"explosion",debut:a.debut,duree:d,x:a.x??.5,y:a.y??.5,force:a.force||1,son:true})}
 else if(a.type==="meme")P.effets.push({id:nid(),type:"media",fichier:a.fichier,debut:a.debut,duree:a.duree||2.5,x:a.x??.5,y:a.y??.5,taille:a.taille||.55,vert:!/^IA_/.test(a.fichier)&&/green|vert|gs|chroma/i.test(a.fichier),noir:/^IA_(?!M_)/.test(a.fichier),magenta:/^IA_M_/.test(a.fichier),son:true,volume:1,decalage:0});
 else if(a.type==="impact")P.effets.push({id:nid(),type:"impact",debut:a.debut,duree:a.duree||.6,x:a.x??.5,y:a.y??.5,force:1});
 else if(a.type==="emoji")P.effets.push({id:nid(),type:"sticker",debut:a.debut,duree:a.duree||1.5,emoji:a.emoji,x:a.x??.5,y:a.y??.5,taille:.3});
 else if(["flash","tremblement","glitch","noir_blanc","rage"].includes(a.type))P.effets.push({id:nid(),type:a.type,debut:a.debut,duree:a.duree||1,couleur:a.couleur||"blanc",force:a.force||1});
 normalise()}
const nid=()=>Math.random().toString(16).slice(2,10);
const POP3D="💥🔥💀😂🤣😱😡🤬🤯😎👑🏆🎯💣⚡🚀💯👀😭🥶🤡👻💎🎮🧨🎉💔🙏👏💪😈🍅⭐✨🤖🫡🥵😤🤔🐐🎊🩸🧠🦴🎃";
function ajoutFx(t){const d=v.currentTime;if(t==="emoji"){ouvre3d();return}modifie(()=>appliqueAction({type:t,debut:d}));toast("✨ Effet ajouté")}
function ouvre3d(){v.pause();$("grille3d").innerHTML=[...POP3D].filter(c=>c.trim()&&c!=="\ufe0f").map(c=>`<button style="padding:6px" onclick="choisit3d('${c}')"><img src="/api/emoji3d?e=${encodeURIComponent(c)}" style="width:44px;height:44px" alt="${c}" onerror="this.replaceWith('${c}')"></button>`).join("");$("fond3d").classList.add("vu")}
function choisit3d(em){$("fond3d").classList.remove("vu");modifie(()=>appliqueAction({type:"emoji",debut:v.currentTime,emoji:em}));toast("😂 Emoji 3D ajouté")}
function effetsAuto(){envoyer("Ajoute toi-même des effets aux meilleurs moments de la vidéo, en t'appuyant sur la transcription et sur les moments les plus forts au son : explosion sur les kills et les gros moments, glitch quand ça bug, rage quand je m'énerve, tremblement sur les chocs, emoji sur les moments drôles, texte en majuscules sur les réactions. Pas plus d'un effet toutes les 20 secondes environ.")}
const morceauA=t=>P.segments.find(s=>t>=s.debut&&t<s.fin);
function couperIci(){const t=v.currentTime;if(!morceauA(t))return toast("Ici, c'est déjà coupé");modifie(()=>coupeA(t));toast("✂️ Coupé à "+hms(t,1))}
function supprimerMorceau(){const s=morceauA(v.currentTime);if(!s)return;modifie(()=>{P.segments=P.segments.filter(x=>x!==s)});toast("🗑 Morceau supprimé")}
function vitesseMorceau(f){const t=v.currentTime,s=morceauA(t);if(!s)return toast("Place-toi sur un passage gardé");
 if(f===1&&s.vitesse!==1){modifie(()=>{s.vitesse=1});return toast("Vitesse normale")}
 const fin=Math.min(s.fin,t+3);modifie(()=>appliqueAction({type:"vitesse",debut:t,fin:fin,facteur:f}));choisiSeg=P.segments.findIndex(x=>Math.abs(x.debut-t)<.01);choisi=null;dessine();
 toast((f<1?"🐢 Ralenti":"⚡ Accéléré")+" de "+hms(t,1)+" à "+hms(fin,1)+" (clique la zone pour la régler)")}
let choisiSeg=-1;
function choisitSeg(ev,i){ev.stopPropagation();if(tirage.fini>Date.now()-250)return;choisiSeg=i;choisi=null;const r=$("piste").getBoundingClientRect();v.currentTime=Math.max(0,(ev.clientX-r.left)/pps);dessine()}
function calerSeg(bord,tt,sansHist){const s=P.segments[choisiSeg];if(!s)return;const t=tt??v.currentTime;(sansHist?f=>{f();dessine()}:modifie)(()=>{
 if(bord==="debut"){const avant=P.segments[choisiSeg-1];const t2=Math.min(t,s.fin-.1);const ca=avant&&Math.abs(avant.fin-s.debut)<.01;s.debut=Math.max(avant?(ca?avant.debut+.1:avant.fin):0,t2);if(ca)avant.fin=s.debut}
 else{const apres=P.segments[choisiSeg+1];const t2=Math.max(t,s.debut+.1);const cp=apres&&Math.abs(apres.debut-s.fin)<.01;s.fin=Math.min(apres?(cp?apres.fin-.1:apres.debut):I.duree,t2);if(cp)apres.debut=s.fin}})}
function ajoutZoom(){const t=v.currentTime;modifie(()=>appliqueAction({type:"zoom",debut:t,duree:2,force:1.5,x:.5,y:.5}));toast("🔍 Zoom ajouté")}
function ajoutTexte(){const txt=prompt("Texte à afficher :","NOOON");if(!txt)return;const t=v.currentTime;
 modifie(()=>appliqueAction({type:"texte",debut:t,duree:2,texte:txt.slice(0,80).toUpperCase(),position:"milieu",couleur:"jaune"}))}
// ---------- lecture en direct
function lecture(){activeMix();if(v.paused){if(!morceauA(v.currentTime)){const n=P.segments.find(s=>s.debut>v.currentTime)||P.segments[0];if(n)v.currentTime=n.debut}v.play()}else v.pause()}
function saut(d){v.currentTime=Math.max(0,Math.min(I.duree,v.currentTime+d))}
function fen(e,t){const a=e.debut,b=e.debut+e.duree;return Math.max(0,Math.min(1,(t-a)/.3))*Math.max(0,Math.min(1,(b-t)/.3))}
function boucle(){const t=v.currentTime,s=morceauA(t);
 if(!v.paused){if(!s){const n=P.segments.find(x=>x.debut>t);if(n)v.currentTime=n.debut;else{v.pause()}}else if(v.playbackRate!==s.vitesse)v.playbackRate=s.vitesse}
 $("coupe").style.display=s||!v.paused?"none":"flex";
 let z=1,cx=0,cy=0,som=0;for(const e of P.effets)if(e.type==="zoom"){const w=fen(e,t),p=posDe(e,t-e.debut);z+=(e.force-1)*w;cx+=p.x*w;cy+=p.y*w;som+=w}
 som=Math.min(1,som);cx+=.5*(1-som);cy+=.5*(1-som);
 let dx=0,dy=0,filtre=[],voiles="",stick="";const W=$("cadre").clientWidth,H=$("cadre").clientHeight;
 for(const e of P.effets){if(t<e.debut||t>=e.debut+e.duree)continue;const r=(t-e.debut)/e.duree;
  if(e.type==="tremblement"){dx+=W*.012*e.force*Math.sin(t*57);dy+=H*.012*e.force*Math.cos(t*43)}
  else if(e.type==="glitch"){filtre.push("hue-rotate("+(Math.sin(t*30)*90).toFixed(0)+"deg) saturate(2)");dx+=Math.sin(t*90)*W*.006}
  else if(e.type==="noir_blanc")filtre.push("grayscale(1)");
  else if(e.type==="rage")voiles+=`<div class="voile" style="background:radial-gradient(ellipse at center,transparent 45%,rgba(255,0,0,${(.35+.15*Math.sin(t*8)).toFixed(2)}) 100%)"></div>`;
  else if(e.type==="flash")voiles+=`<div class="voile" style="background:${{blanc:"#fff",orange:"#FF8A1E",rouge:"#FF2A1E"}[e.couleur]||"#fff"};opacity:${r<.5?.85:.4}"></div>`;
  }
 v.style.transformOrigin=(cx*100)+"% "+(cy*100)+"%";v.style.transform=`translate(${dx.toFixed(1)}px,${dy.toFixed(1)}px) scale(${z.toFixed(3)})`;v.style.filter=filtre.join(" ");
 const fxh=voiles+stick;if($("fx").innerHTML!==fxh)$("fx").innerHTML=fxh;
 const si=ST.findIndex(x=>t>=x.debut&&t<x.fin),stTxt=si>=0&&P.voirSt!==false?ST[si].texte:"";const sv=$("stv");if(sv.textContent!==stTxt){sv.textContent=stTxt;sv.style.fontSize=(H*.055).toFixed(0)+"px"}
 if(si!==stActif){const a=$("stl"+stActif);if(a)a.classList.remove("actif");const n=$("stl"+si);if(n){n.classList.add("actif");if(!v.paused&&document.activeElement.tagName!=="TEXTAREA")n.scrollIntoView({block:"nearest"})}stActif=si}
 const cv=$("vfx"),dpr=window.devicePixelRatio||1;if(cv.width!==Math.round(W*dpr)||cv.height!==Math.round(H*dpr)){cv.width=Math.round(W*dpr);cv.height=Math.round(H*dpr)}
 const cx2=cv.getContext("2d");cx2.setTransform(dpr,0,0,dpr,0,0);cx2.clearRect(0,0,W,H);
 for(const e of P.effets)if(e.type==="media"&&t>=e.debut&&t<e.debut+e.duree)dessineMedia(cx2,W,H,e,t-e.debut,true);arreteMedias(t);
 for(const e of P.effets)if(CALQUES.includes(e.type))dessineFx(cx2,W,H,e,t-e.debut);
 const sel=P.effets.find(e=>e.id===choisi);if(sel&&POSABLES.includes(sel.type)&&t>=sel.debut&&t<sel.debut+sel.duree){const p=posDe(sel,t-sel.debut);
  cx2.save();cx2.setLineDash([6,5]);cx2.lineWidth=2;cx2.strokeStyle="#fff";cx2.shadowColor="#000";cx2.shadowBlur=4;cx2.beginPath();cx2.arc(p.x*W,p.y*H,18,0,6.283);cx2.stroke();
  cx2.setLineDash([]);cx2.beginPath();cx2.moveTo(p.x*W-26,p.y*H);cx2.lineTo(p.x*W+26,p.y*H);cx2.moveTo(p.x*W,p.y*H-26);cx2.lineTo(p.x*W,p.y*H+26);cx2.stroke();
  if(sel.type==="zoom"&&sel.points){cx2.strokeStyle="#FFD23F";cx2.beginPath();sel.points.forEach((q,i)=>i?cx2.lineTo(q[1]*W,q[2]*H):cx2.moveTo(q[1]*W,q[2]*H));cx2.stroke()}cx2.restore()}
 if(!v.paused){for(const e of P.effets)if(e.type==="explosion"&&e.son!==false&&dernierT<e.debut&&t>=e.debut&&t-e.debut<.3)boum(e.force)}dernierT=t;
 const act=[];
 const html=act.map(e=>`<div class="txt" style="font-size:${(h*.085).toFixed(0)}px;color:${{blanc:"#fff",jaune:"#FFD23F",rouge:"#FF4A3D",vert:"#3DDC84"}[e.couleur]};${e.position==="haut"?"top:8%":e.position==="bas"?"bottom:12%":"top:50%;transform:translateY(-50%)"}">${esc(e.texte)}</div>`).join("");
 if($("textes").innerHTML!==html)$("textes").innerHTML=html;
 $("temps").textContent=tc(t)+" / "+tc(I.duree);
 mixe();$("btnLecture").textContent=v.paused?"▶":"⏸";
 $("tete").style.left=(t*pps)+"px";
 if(!v.paused){const f=$("frise"),x=t*pps;if(x<f.scrollLeft||x>f.scrollLeft+f.clientWidth-40)f.scrollLeft=x-60}
 requestAnimationFrame(boucle)}
// ---------- frise
function echelle(k){pps=Math.max(.05,Math.min(200,pps*k));dessine()}
function dureeAcc(){return P.accroche?P.accroche.fin-P.accroche.debut:0}
function dureeFinale(){return P.segments.reduce((a,s)=>a+(s.fin-s.debut)/s.vitesse,0)+dureeAcc()}
function dessine(){const L=Math.max(I.duree*pps,$("frise").clientWidth),p=$("piste");p.style.width=L+"px";
 const pas=[1,2,5,10,15,30,60,120,300,600,900,1800].find(x=>x*pps>=70)||3600;let regle="";
 for(let t=0;t<=I.duree;t+=pas)regle+=`<span style="left:${t*pps}px">${hms(t)}</span>`;
 let h=`<div class="regle">${regle}</div><div class="coupee" style="left:0;width:${I.duree*pps}px"></div>`;
 P.segments.forEach((s,i)=>{const cl=s.vitesse<1?"lent":s.vitesse>1?"rapide":"";
  h+=`<div class="morceau ${cl}${i===choisiSeg?" choisi":""}" style="left:${s.debut*pps}px;width:${Math.max(2,(s.fin-s.debut)*pps)}px" onclick="choisitSeg(event,${i})">${s.vitesse!==1?"×"+s.vitesse:""}${i===choisiSeg?`<i class="pg g" title="Tire pour régler le début" onpointerdown="tire(event,'seg','debut')"></i><i class="pg d" title="Tire pour régler la fin" onpointerdown="tire(event,'seg','fin')"></i>`:""}</div>`});
 P.effets.forEach(e=>{const cl=["zoom","texte","sticker","media"].includes(e.type)?e.type:"fx",lib={zoom:"🔍 ×"+(+e.force||1).toFixed(1),texte:esc(e.texte||""),sticker:esc(e.emoji||"✨"),flash:"⚡",tremblement:"📳",glitch:"👾",noir_blanc:"⚫",rage:"😡",explosion:"💥 BOOM",impact:"💢",media:"🖼 "+esc(e.fichier||"")}[e.type];
  h+=`<div class="effet ${cl}${choisi===e.id?" choisi":""}" style="left:${e.debut*pps}px;width:${Math.max(14,e.duree*pps)}px" onclick="choisit(event,'${e.id}')">${lib}${choisi===e.id?`<i class="pg g" title="Tire pour régler le début" onpointerdown="tire(event,'fx','debut')"></i><i class="pg d" title="Tire pour régler la fin" onpointerdown="tire(event,'fx','fin')"></i>`:""}</div>`});
 if(P.accroche)h+=`<div title="Accroche : cet extrait ouvre la vidéo. Clique pour le revoir." onclick="event.stopPropagation();voirAcc()" style="position:absolute;top:22px;height:7px;border-radius:4px;background:var(--jaune);cursor:pointer;z-index:3;left:${P.accroche.debut*pps}px;width:${Math.max(8,dureeAcc()*pps)}px"></div>`;
 $("btnAcc").innerHTML=P.accroche?"🎣 "+hms(P.accroche.debut)+" ✕":"🎣 Accroche";$("btnAcc").title=P.accroche?"Cet extrait de "+Math.round(dureeAcc())+" s ouvre la vidéo. Clique pour l'enlever.":"Met le meilleur extrait (4 à 10 s) tout au début, avant l'intro, pour donner envie de rester";
 ST.forEach((x,i)=>{h+=`<div class="effet st" style="left:${x.debut*pps}px;width:${Math.max(6,(x.fin-x.debut)*pps)}px" title="${esc(x.texte)}" onclick="event.stopPropagation();v.currentTime=${x.debut};onglet2('ST');const e=document.querySelector('#stl${i} textarea');if(e)e.focus()">${esc(x.texte)}</div>`});
 (P.pistes||[]).forEach((r,i)=>{h+=`<div class="voie" style="top:${164+i*44}px;width:${L}px"><span class="etiq">🔊 ${i+1} · ${nomPiste(i)}${r.muet?" (muet)":""}</span><canvas id="onde${i}"></canvas></div>`});
 h+=`<div class="tete" id="tete"></div>`;p.innerHTML=h;$("frise").style.height=(164+44*(P.pistes||[]).length+6)+"px";dessineOndes(L);rendPistes();
 const d=dureeFinale(),c=P.cible||0;$("dFinale").textContent=hms(d);
 const j=$("jauge");if(c){const r=d/c;j.style.width=Math.min(100,r*100)+"%";j.style.background=Math.abs(r-1)<=.1?"var(--feuille)":r>1?"var(--tomate)":"var(--jaune)"}else{j.style.width="100%";j.style.background="#4a3f55"}
 panneau()}
function va(ev,t){ev.stopPropagation();const r=$("piste").getBoundingClientRect();v.currentTime=Math.max(0,(ev.clientX-r.left)/pps)}
function tempsA(x){const r=$("piste").getBoundingClientRect();return Math.max(0,Math.min(I.duree,(x-r.left)/pps))}
$("frise").addEventListener("click",ev=>{if(tirage.fini>Date.now()-250)return;v.currentTime=tempsA(ev.clientX);
 if(ev.target.closest(".regle"))return;choisi=null;choisiSeg=-1;dessine()});
// Poignees : on tire le bord d'un passage ou d'un effet, comme dans un vrai logiciel de montage
const tirage={fini:0};
function tire(ev,quoi,bord){ev.preventDefault();ev.stopPropagation();AV.push(clone(P));if(AV.length>200)AV.shift();AP=[];
 const bouge=m=>{const t=tempsA(m.clientX);v.currentTime=t;
  if(quoi==="seg")return calerSeg(bord,t,true);
  const e=P.effets.find(x=>x.id===choisi);if(!e)return;
  if(bord==="debut"){const fin=e.debut+e.duree;e.debut=Math.min(t,fin-.3);e.duree=+(fin-e.debut).toFixed(2)}else e.duree=+Math.max(.3,t-e.debut).toFixed(2);dessine()};
 const fin=()=>{document.removeEventListener("pointermove",bouge);document.removeEventListener("pointerup",fin);tirage.fini=Date.now();normalise();dessine();sauve()};
 document.addEventListener("pointermove",bouge);document.addEventListener("pointerup",fin)}
function finEffetIci(){const e=P.effets.find(x=>x.id===choisi);if(!e)return;const t=v.currentTime;
 if(t<=e.debut+.2)return toast("La tête de lecture doit être après le début de l'effet");modifie(()=>{e.duree=+(t-e.debut).toFixed(2)})}
function debutEffetIci(){const e=P.effets.find(x=>x.id===choisi);if(!e)return;const fin=e.debut+e.duree,t=v.currentTime;
 if(t>=fin-.2)return toast("La tête de lecture doit être avant la fin de l'effet");modifie(()=>{e.debut=t;e.duree=+(fin-t).toFixed(2)})}
function choisit(ev,id){ev.stopPropagation();if(tirage.fini>Date.now()-250)return;choisi=id;choisiSeg=-1;v.currentTime=tempsA(ev.clientX);dessine()}
function panneau(){const p=$("panneau"),e=P.effets.find(x=>x.id===choisi),sg=P.segments[choisiSeg];
 if(!e&&sg){p.classList.add("vu");p.innerHTML=`<b>🎬 Passage</b> ${hms(sg.debut,1)} → ${hms(sg.fin,1)} · vitesse <select onchange="const s=P.segments[choisiSeg];modifie(()=>{s.vitesse=+this.value})">${[0.25,0.5,0.75,1,1.5,2,3,4].map(x=>`<option value="${x}" ${x===sg.vitesse?"selected":""}>×${x}</option>`).join("")}</select>
  <span style="color:var(--doux)">tire les bords blancs, ou place la tête de lecture (clic sur la règle) puis</span> <button onclick="calerSeg('debut')">⏱ Début ici</button><button onclick="calerSeg('fin')">⏱ Fin ici</button><button onclick="const i=choisiSeg;modifie(()=>{P.segments.splice(i,1)});choisiSeg=-1;dessine()">🗑 Couper ce passage</button><button onclick="segEnAcc()" title="Cet extrait ouvrira la vidéo (1 à 20 s)">🎣 En accroche</button>`;return}
 if(!e){p.classList.remove("vu");p.innerHTML="👆 Clique un élément sur la frise ou sur la vidéo pour le régler · glisse-le sur la vidéo pour le placer";return}p.classList.add("vu");
 const noms={media:"🖼 Mème",explosion:"💥 Explosion",impact:"💢 Impact",zoom:"🔍 Zoom",texte:"🅣 Texte",sticker:"😂 Emoji 3D",flash:"⚡ Flash",tremblement:"📳 Tremblement",glitch:"👾 Glitch",noir_blanc:"⚫ Noir et blanc",rage:"😡 Rage"};
 let h=`<b>${noms[e.type]}</b> à ${hms(e.debut,1)} · durée <input type="number" step="0.5" min="0.3" max="20" value="${e.duree}" onchange="regle('duree',+this.value)"> s`;
 if(e.type==="zoom")h+=` · force <input type="number" step="0.1" min="1.05" max="3" value="${e.force}" onchange="regle('force',+this.value)">
  <label title="Lance la lecture et garde le clic sur la cible : le zoom la suit"><input type="checkbox" ${e.suivi?"checked":""} onchange="regle('suivi',this.checked)"> 🎯 suivi</label>
  ${e.points&&e.points.length?`<span style="color:var(--doux)">${e.points.length} points</span> <button onclick="modifie(()=>{delete P.effets.find(x=>x.id===choisi).points})">Effacer le suivi</button>`:""}
  <span style="color:var(--doux)">glisse sur la vidéo pour viser · molette = force${e.suivi?" · en lecture, garde le clic sur la cible et suis-la":""}</span>`;
 else if(e.type==="media")h+=` « ${esc(e.fichier)} » · taille <input type="number" step="0.05" min="0.05" max="1" value="${e.taille}" onchange="regle('taille',+this.value)"> · x <input type="number" step="0.05" min="0" max="1" value="${e.x}" onchange="regle('x',+this.value)"> y <input type="number" step="0.05" min="0" max="1" value="${e.y}" onchange="regle('y',+this.value)">
  <button onclick="modifie(()=>{const e=P.effets.find(x=>x.id===choisi);e.x=.5;e.y=.5;e.taille=1})">⛶ Plein écran</button>
  <label><input type="checkbox" ${e.vert?"checked":""} onchange="regle('vert',this.checked)"> fond vert → transparent</label>
  <label><input type="checkbox" ${e.noir?"checked":""} onchange="regle('noir',this.checked)"> fond noir → transparent</label>
  ${e.vert||e.cle||e.magenta?`· tolérance <input type="range" min="30" max="250" value="${Math.round((e.tol||1)*100)}" oninput="const x=P.effets.find(y=>y.id===choisi);x.tol=this.value/100;this.nextElementSibling.textContent=this.value+' %'" onchange="regle('tol',this.value/100)" title="Plus fort : retire aussi les nuances proches du fond. Plus faible : protège le sujet."> <span>${Math.round((e.tol||1)*100)} %</span>`:""}
  <label title="Détecte la couleur du fond dans les coins (blanc, gris…) et la retire"><input type="checkbox" ${e.cle?"checked":""} onchange="fondUni(this.checked)"> fond uni (blanc…) → transparent${e.cle?` <span style="display:inline-block;width:12px;height:12px;border:1px solid #888;background:${e.cle};vertical-align:middle"></span>`:""}</label>
  ${/^IA_M_/.test(e.fichier)?`<label><input type="checkbox" ${e.magenta?"checked":""} onchange="regle('magenta',this.checked)"> fond magenta → transparent</label>`:""}
  · on voit la vidéo à travers <input type="range" min="10" max="100" value="${Math.round((e.opacite??1)*100)}" onchange="regle('opacite',this.value/100)" title="Opacité"> ${Math.round((e.opacite??1)*100)} %
  ${infoMeme(e.fichier).type==="video"?`<label><input type="checkbox" ${e.son?"checked":""} onchange="regle('son',this.checked)"> son</label> vol. <input type="number" step="0.1" min="0" max="2" value="${e.volume}" onchange="regle('volume',+this.value)"> · début dans le clip <input type="number" step="0.5" min="0" value="${e.decalage}" onchange="regle('decalage',+this.value)"> s`:""}`;
 else if(e.type==="explosion")h+=` · force <input type="number" step="0.1" min="0.3" max="2" value="${e.force}" onchange="regle('force',+this.value)"> · x <input type="number" step="0.05" min="0" max="1" value="${e.x}" onchange="regle('x',+this.value)"> y <input type="number" step="0.05" min="0" max="1" value="${e.y}" onchange="regle('y',+this.value)"> <label><input type="checkbox" ${e.son!==false?"checked":""} onchange="regle('son',this.checked)"> son BOOM</label>`;
 else if(e.type==="impact")h+=` · x <input type="number" step="0.05" min="0" max="1" value="${e.x}" onchange="regle('x',+this.value)"> y <input type="number" step="0.05" min="0" max="1" value="${e.y}" onchange="regle('y',+this.value)">`;
 else if(e.type==="tremblement")h+=` · force <input type="number" step="0.1" min="0.2" max="3" value="${e.force}" onchange="regle('force',+this.value)">`;
 else if(e.type==="sticker")h+=` · taille <input type="number" step="0.05" min="0.05" max="1" value="${e.taille}" onchange="regle('taille',+this.value)"> · position x <input type="number" step="0.05" min="0" max="1" value="${e.x}" onchange="regle('x',+this.value)"> y <input type="number" step="0.05" min="0" max="1" value="${e.y}" onchange="regle('y',+this.value)">`;
 else if(e.type==="flash")h+=` · <select onchange="regle('couleur',this.value)">${["blanc","orange","rouge"].map(c=>`<option ${c===e.couleur?"selected":""}>${c}</option>`).join("")}</select>`;
 else if(e.type==="texte")h+=` · <input style="width:180px" value="${esc(e.texte)}" onchange="regle('texte',this.value.slice(0,80))"> <select onchange="regle('couleur',this.value)">${["blanc","jaune","rouge","vert"].map(c=>`<option ${c===e.couleur?"selected":""}>${c}</option>`).join("")}</select><select onchange="const e=P.effets.find(x=>x.id===choisi);modifie(()=>{e.position=this.value;delete e.x;delete e.y})">${["haut","milieu","bas"].map(c=>`<option ${c===e.position&&e.x==null?"selected":""}>${c}</option>`).join("")}${e.x!=null?"<option selected>placé à la main</option>":""}</select><select onchange="regle('style',this.value)">${[["relief","3D relief"],["neon","néon"],["simple","simple"]].map(([c,l])=>`<option value="${c}" ${c===(e.style||"relief")?"selected":""}>${l}</option>`).join("")}</select>`;
 if(POSABLES.includes(e.type)&&e.type!=="zoom")h+=` <span style="color:var(--doux)">✋ glisse-le sur la vidéo · molette = taille</span>`;
 h+=` <button onclick="debutEffetIci()">⏱ Début ici</button><button onclick="finEffetIci()">⏱ Fin ici</button><button onclick="regle('debut',v.currentTime)">↔ Déplacer ici</button> <button onclick="supprimeEffet()">🗑 Supprimer</button> <span style="color:var(--doux)">(ou tire ses bords blancs sur la frise)</span>`;p.innerHTML=h}
function regle(k,val){const e=P.effets.find(x=>x.id===choisi);if(!e)return;modifie(()=>{e[k]=val})}
function supprimeEffet(){modifie(()=>{P.effets=P.effets.filter(x=>x.id!==choisi)});choisi=null;dessine()}
// ---------- duree visee
function litCible(x){x=String(x||"").trim().replace(",",".");if(!x)return 0;if(/^\d+(\.\d+)?$/.test(x))return Math.round(parseFloat(x)*60);const p=x.split(/[:h]/).map(Number);if(p.some(isNaN))return NaN;return p.length===3?p[0]*3600+p[1]*60+p[2]:p[0]*60+p[1]}
async function changeCible(){const c=litCible($("cible").value);if(isNaN(c)||(c&&c<10))return toast("Écris la durée voulue, par ex. 8 ou 8:00 (= 8 minutes)");
 modifie(()=>{P.cible=c});if(!c)return toast("Durée visée retirée");$("cible").value=hms(c);
 if(dureeFinale()>c+2)await ajusterIA();else toast(`🎯 Durée visée ${hms(c)} : la vidéo fait déjà ${hms(dureeFinale())}`)}
function toutRemettre(){modifie(()=>{P.segments=[{debut:0,fin:I.duree,vitesse:1}];P.cible=0});$("cible").value="";toast("↺ Vidéo entière remise. Tape la durée voulue pour refaire la coupe (↶ pour annuler)")}
let finAcc=0;
function voirAcc(){if(!P.accroche)return;v.currentTime=P.accroche.debut;finAcc=P.accroche.fin;v.play()}
v.addEventListener("timeupdate",()=>{if(finAcc&&v.currentTime>=finAcc){finAcc=0;v.pause()}});
async function accrocheAuto(){if(P.accroche){modifie(()=>{P.accroche=null});return toast("🎣 Accroche enlevée")}
 $("btnAcc").disabled=true;toast("🎣 Je cherche le meilleur extrait…");const r=await post("/api/accroche",{zone:ZONE,nom:NOM,projet:P});$("btnAcc").disabled=false;
 if(!r.ok)return toast(r.message||"Rien trouvé");modifie(()=>{P.accroche=r.accroche});voirAcc();toast("🎣 Cet extrait ouvrira ta vidéo. Pas le bon ? Choisis un passage, puis « En accroche »")}
function segEnAcc(){const s=P.segments[choisiSeg];if(!s)return;const d=s.fin-s.debut;if(d<1||d>20)return toast("Une accroche dure de 1 à 20 s : coupe d'abord un petit passage (touche S)");
 modifie(()=>{P.accroche={debut:s.debut,fin:s.fin}});voirAcc();toast("🎣 Ce passage ouvrira la vidéo")}
async function ajusterIA(){if(!P.cible)return toast("Indique d'abord la durée visée");
 const r=await post("/api/ajuster",{zone:ZONE,nom:NOM,cible:P.cible,projet:P});if(!r.ok||!r.segments.length)return toast(r.message||"Rien à couper");
 modifie(()=>{P.segments=r.segments});toast(`🎯 Ramenée à ${hms(dureeFinale())} : des moments entiers, là où tu réagis le plus (↶ pour annuler)`)}
// ---------- IA
function bulle(cl,html){const d=document.createElement("div");d.className="msg "+cl;d.innerHTML=html;$("fil").appendChild(d);$("fil").scrollTop=1e9;return d}
function suggere(t){$("question").value=t;$("question").focus()}
const nomsAct={couper:"✂️ coupe",garder:"↩️ remet",vitesse:"⏩ vitesse",zoom:"🔍 zoom",texte:"🅣 texte",explosion:"💥 explosion",flash:"⚡ flash",tremblement:"📳 tremblement",glitch:"👾 glitch",noir_blanc:"⚫ noir et blanc",rage:"😡 rage",emoji:"😂 emoji",meme:"🖼 mème"};
async function envoyer(force){const q=force||$("question").value.trim();if(!q)return;$("question").value="";bulle("moi",esc(q));
 const att=bulle("ia","⏳ Je réfléchis…");
 try{const r=await post("/api/ia",{zone:ZONE,nom:NOM,message:q,projet:P,t:v.currentTime});
  if(!r.ok){att.innerHTML=esc(r.reponse||"Erreur");return}
  const acts=r.actions||[];let aide="";
  if(acts.length){const avant=AV.length;modifie(()=>acts.forEach(appliqueAction));
   aide=`<div class="acts">${acts.map(a=>nomsAct[a.type]+" "+hms(a.debut,1)+(a.fin!=null?"→"+hms(a.fin,1):"")+(a.texte?" « "+esc(a.texte)+" »":"")+(a.emoji?" "+esc(a.emoji):"")+(a.fichier?" "+esc(a.fichier):"")).join("<br>")}<br><button onclick="annuler();this.disabled=true">↶ Annuler</button></div>`;
   const prem=acts[0];if(prem&&prem.debut!=null){v.currentTime=Math.max(0,prem.debut-1)}}
  att.innerHTML=esc(r.reponse||"C'est fait.")+aide}catch(e){att.textContent="L'IA ne répond pas."}}
// ---------- sauvegarde / export
function sauve(){clearTimeout(minuterie);minuterie=setTimeout(()=>post("/api/projet",{zone:ZONE,nom:NOM,projet:P}),600)}
async function exporter(){$("btnExport").disabled=true;try{await post("/api/projet",{zone:ZONE,nom:NOM,projet:P});await preparerCalques()}catch(e){$("btnExport").disabled=false;return toast("Préparation des effets ratée")}
 const r=await post("/api/exporter",{zone:ZONE,nom:NOM,projet:P});$("btnExport").disabled=false;toast(r.ok?"⬇ Export lancé":r.message);if(r.ok)suivi()}
async function suivi(){const e=await (await fetch("/api/etat")).json(),j=e.job;
 $("etatExport").textContent=j.etat==="en_cours"?"⏳ "+(j.lignes.slice(-1)[0]||"export…"):j.etat==="fini"?"✅ "+(j.lignes.slice(-1)[0]||"exporté"):j.etat==="erreur"?"❌ export raté":"";
 $("btnExport").disabled=j.etat==="en_cours";if(j.etat==="en_cours")setTimeout(suivi,1500);else if(j.etat==="fini")toast("🔥 Vidéo exportée dans Pretes")}
document.addEventListener("keydown",ev=>{if(["INPUT","SELECT","TEXTAREA"].includes(document.activeElement.tagName))return;
 if(ev.code==="Space"){ev.preventDefault();lecture()}else if(ev.key==="s"||ev.key==="S")couperIci();else if(ev.key==="Delete")choisi?supprimeEffet():supprimerMorceau();
 else if(ev.ctrlKey&&ev.key==="z"){ev.preventDefault();annuler()}else if(ev.ctrlKey&&ev.key==="y"){ev.preventDefault();retablir()}
 else if(ev.key==="ArrowLeft")saut(-1);else if(ev.key==="ArrowRight")saut(1)});
(async()=>{const r=await fetch(`/api/projet?zone=${encodeURIComponent(ZONE)}&nom=${encodeURIComponent(NOM)}`);if(!r.ok){document.body.innerHTML="<p style='padding:30px'>Vidéo introuvable. <a href='/' style='color:#ff7a45'>Retour</a></p>";return}
 const d=await r.json();P=d.projet;I=d.info;$("nom").textContent=NOM;$("cadre").style.aspectRatio=I.largeur+"/"+I.hauteur;
 if(P.cible)$("cible").value=hms(P.cible);$("format").value=P.export||"1440";$("voirSt").checked=P.voirSt!==false;$("incruster").checked=!!P.incruster;pps=Math.max(.05,($("frise").clientWidth-20)/Math.max(1,I.duree));
 v.src="/f/"+ZONE+"/"+encodeURIComponent(NOM);dessine();requestAnimationFrame(boucle);suivi();chargeOndes();chargeST();preparePistes();chargeMemes();bandeauShort()})();
// ---- Short de l'usine : ses sous-titres sont dans l'image ; on les corrige sur la video montee puis on le refait
let REFAIT=null;
async function bandeauShort(){const b=$("stBandeau");
 if(ZONE==="shorts"){const i=await (await fetch("/api/infoshort?nom="+encodeURIComponent(NOM))).json();if(!i.ok)return;
  b.innerHTML=`<div class="vfxbox">Les sous-titres de ce Short sont <b>incrustés dans l'image</b> par l'usine.<br><button class="go" style="margin-top:6px" onclick='location.href="/editeur?zone=pretes&nom="+encodeURIComponent(${JSON.stringify(i.derush)})+"&refaire="+encodeURIComponent(${JSON.stringify(i.short)})'>✏️ Corriger les sous-titres de ce Short</button></div>`;return}
 const r=Q.get("refaire");if(!r||ZONE!=="pretes")return;const i=await (await fetch("/api/infoshort?nom="+encodeURIComponent(r))).json();if(!i.ok||i.derush!==NOM)return;REFAIT=i;
 b.innerHTML=`<div class="vfxbox">✏️ <b>Short ${i.numero}</b> (${hms(i.debut)} → ${hms(i.fin)}) : corrige ses phrases ci-dessous (elles sont surlignées), puis<br><button class="go" style="margin-top:6px" onclick="refaireShort()">🔁 Refaire le Short ${i.numero}</button> <span style="color:var(--doux);font-size:12px">il remplace l'ancien, mot en couleur : ${esc(i.mot||"aucun")}</span></div>`;
 onglet2("ST");const aller=()=>{v.currentTime=i.debut;rendST();const k=ST.findIndex(x=>x.fin>i.debut);const e=$("stl"+k);if(e)e.scrollIntoView({block:"start"})};if(v.readyState>=1)aller();else v.addEventListener("loadedmetadata",aller,{once:true})}
async function refaireShort(){const i=REFAIT;if(!i)return;try{await post("/api/projet",{zone:ZONE,nom:NOM,projet:P});await preparerCalques()}catch(e){return toast("Préparation des effets ratée")}
 const r=await post("/api/exporter",{zone:ZONE,nom:NOM,projet:P,short:{debut:i.debut,fin:i.fin,mise:"tomate",soustitres:true,mot:i.mot,remplace:i.short}});
 toast(r.ok?`🔁 Short ${i.numero} en cours de refabrication : il remplacera l'ancien`:r.message);if(r.ok)suivi()}
v.addEventListener("play",activeMix);
window.addEventListener("resize",dessine);
</script></body></html>"""


if __name__ == "__main__":
    main()
