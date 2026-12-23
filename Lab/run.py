#!/usr/bin/env python3
"""Runner local para GNU Make, sin dependencias externas de Python."""
import filecmp
import json
import os
from pathlib import Path
import resource
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / "Work"
LAB = ROOT / "Lab"
BENCH = LAB / "bench"
CACHE = Path("/tmp") / ("codes-" + str(os.getuid()))
LIMIT = 45


def arg(name, default=""):
    return os.environ.get(name) or default


def colored(stream):
    return stream.isatty() and not arg("NO_COLOR") and arg("TERM") != "dumb"


def paint(text, code, stream):
    return f"\033[{code}m{text}\033[0m" if colored(stream) else text


def heading(title):
    print(paint(title, "1;36", sys.stdout), flush=True)


def note(label, detail, code="1;36"):
    print(paint(label.ljust(12), code, sys.stderr), detail, file=sys.stderr, flush=True)


def toolkit(cmd):
    flags = ["--color"] if colored(sys.stdout) else []
    run([ROOT / "tk", *flags, *cmd])


def help_menu():
    groups = {
        "Compilar y ejecutar": [
            ("ac | cf | main", "Compilar y ejecutar con in"),
            ("run P=ac IN=sample.in FMT=0", "Usar otra entrada sin formatear"),
            ("build P=ac", "Solo compilar"),
            ("new P=ronda T=ntt", "Crear Work/ronda.cpp"),
            ("reset P=cf", "Respaldar y restaurar la base")],
        "Plantillas": [
            ("list [texto]", "Buscar por nombre, alias o categoría"),
            ("deps ntt", "Ver el orden de inserción"),
            ("lazy P=cf", "Insertar lazy en cf.cpp"),
            ("tk lazy dsu P=cf", "Insertar varias plantillas")],
        "Rendimiento y pruebas": [
            ("benches", "Listar generadores y pruebas"),
            ("bench P=ac IN=in REPEAT=3", "Medir tiempo y memoria"),
            ("bench P=cf GEN=gen.py REF=brute", "Comparar con una referencia"),
            ("stress P=cf GEN=gen N=100 SEED=1", "Comparar con brute por semilla"),
            ("lab CASE=number_theory ARGS=100000", "Ejecutar una prueba del laboratorio"),
            ("check", "Verificar plantillas y C++17")],
        "Soluciones aceptadas": [
            ("find 914F", "Buscar por número o título"),
            ("find Codeforces 2400", "Filtrar por juez y rating"),
            ("save P=ac URL=... SUB=...", "Guardar un AC local"),
            ("import-ac [DIR=/ruta]", "Importar JSON de AtCoder y SPOJ"),
            ("export-ac", "Preparar la extensión de Chrome"),
            ("atcoder | yosupo", "Actualizar el historial del juez")],
        "Mantenimiento": [
            ("sync", "Regenerar índices locales"),
            ("status", "Consultar el estado de Git"),
            ("clean", "Eliminar ejecutables generados"),
            ("help", "Mostrar esta guía")],
    }
    width = max(len(cmd) for rows in groups.values() for cmd, _ in rows)
    for title, rows in groups.items():
        heading(title)
        for cmd, description in rows:
            print(f"  make {cmd:<{width}}  {description}")
        print()


def number(name, default):
    n = int(arg(name, str(default)))
    if n < 1:
        raise ValueError(name + " debe ser positivo")
    return n


def locate(name, folders):
    p = Path(name)
    if p.is_file() or p.is_absolute():
        return p.resolve()
    for folder in folders:
        if (folder / p).is_file():
            return (folder / p).resolve()
    raise ValueError("No se encontró " + name)


def source(name):
    return locate(name if name.endswith(".cpp") else name + ".cpp", [WORK, ROOT / "Problems/Review"])


def run(cmd, limit=None, **options):
    subprocess.run([str(x) for x in cmd], check=True, timeout=limit, **options)


def compile_cpp(src, dest, fmt=False):
    if fmt and arg("FMT", "1") != "0":
        text = subprocess.check_output([arg("FORMAT", "clang-format"), str(src)])
        if text and src.read_bytes() != text:
            src.write_bytes(text)  # conservar los enlaces físicos de Work
    if dest.is_symlink() or (dest.exists() and not is_binary(dest)):
        raise ValueError("Se conserva el archivo existente " + str(dest))
    flags = shlex.split(arg("CXXFLAGS", "-O2 -std=c++17 -pipe"))
    note("Compilando", os.path.relpath(src))
    run([arg("CXX", "g++"), *flags, "-I", ROOT.parent, "-I", ROOT, src, "-o", dest])
    return dest.resolve()


def is_binary(file):
    if not file.is_file() or file.is_symlink():
        return False
    with file.open("rb") as stream:
        return stream.read(4) == b"\x7fELF"


def timed(cmd, **kwargs):
    # timeout termina también los hijos del generador o del programa.
    run(["timeout", "--kill-after=1s", str(LIMIT), *cmd], **kwargs)


def generator(name, folder):
    if not name:
        return None
    path = None
    for candidate in (name, "bench_" + name + "_gen.py", name + ".py", name + ".cpp", name + ".sh"):
        try:
            path = locate(candidate, [WORK, BENCH, LAB / "scripts/generators"])
            break
        except ValueError:
            pass
    if not path:
        raise ValueError("Generador desconocido. Consulta make benches.")
    if path.suffix == ".cpp":
        return [compile_cpp(path, folder / "generator")]
    return {".py": [sys.executable, path], ".sh": ["bash", path]}.get(path.suffix, [path])


def bench(src, stress):
    folder = Path(tempfile.mkdtemp(prefix=src.stem + "-", dir=CACHE))
    heading(("Stress" if stress else "Benchmark") + "  ·  " + src.name)
    print("  Resultados  ", folder, flush=True)
    gen = generator(arg("GEN", "gen" if stress else ""), folder)
    if gen and arg("IN"):
        raise ValueError("Usa IN o GEN, uno por ejecución.")
    ref = arg("REF", "brute" if stress else "")
    if ref and source(ref) == src:
        raise ValueError("REF debe ser otra implementación.")
    binary = compile_cpp(src, folder / "solution")
    brute = compile_cpp(source(ref), folder / "reference") if ref else None
    args = shlex.split(arg("ARGS"))
    rounds = number("N", 100) if stress else 1
    repeat = 1 if stress else number("REPEAT", 1)
    start = int(arg("SEED", "1"))
    metadata = dict(source=str(src), generator=arg("GEN", "gen" if stress else ""),
                    input=arg("IN", "" if gen else "in"), reference=ref,
                    args=args, seed=start, rounds=rounds, repeat=repeat,
                    compiler=arg("CXX", "g++"), flags=arg("CXXFLAGS"), timeout=LIMIT)
    (folder / "run.json").write_text(json.dumps(metadata, indent=2) + "\n")
    inp, out, expected = [folder / f for f in ("case.in", "case.out", "expected.out")]
    stats = []
    for seed in range(start, start + rounds):
        if gen:
            params = [x.replace("{seed}", str(seed)) for x in args]
            if stress and "{seed}" not in arg("ARGS"):
                params.append(str(seed))
            (folder / "generator.txt").write_text(shlex.join([str(x) for x in gen + params]) + "\n")
            with inp.open("wb") as f:
                timed([*gen, *params], stdout=f)
        else:
            shutil.copyfile(locate(arg("IN", "in"), [WORK]), inp)
        if brute:
            with inp.open("rb") as f, expected.open("wb") as g:
                timed([brute], stdin=f, stdout=g)
        for _ in range(repeat):
            with inp.open("rb") as f, out.open("wb") as g:
                timed(["/usr/bin/time", "-f", "%e %M", "-o", folder / "last.time", binary], stdin=f, stdout=g)
            secs, kib = (folder / "last.time").read_text().split()
            stats.append((float(secs), int(kib)))
            if brute and not filecmp.cmp(out, expected, shallow=False):
                raise ValueError(f"WA en semilla {seed}. Compara {expected} y {out}")
    median = statistics.median(s for s, _ in stats)
    maximum = max(s for s, _ in stats)
    peak = max(k for _, k in stats)
    summary = (f"OK · {len(stats)} ejecuciones · mediana {median:.3f} s"
               f" · máximo {maximum:.3f} s · pico {peak} KiB")
    (folder / "summary.txt").write_text(summary + "\n")
    print(paint("OK", "1;32", sys.stdout), f" ·  Ejecuciones {len(stats)}")
    print(f"  Mediana      {median:.3f} s")
    print(f"  Máximo       {maximum:.3f} s")
    print(f"  Memoria pico {peak} KiB")


def main():
    mode = sys.argv[1]
    p = arg("P", "main")
    if mode == "help":
        help_menu()
        return
    if mode == "benches":
        generators = sorted(f.stem[6:-4] for f in BENCH.glob("bench_*_gen.py"))
        cases = sorted(f.stem[6:] for f in BENCH.glob("bench_*.sh"))
        for title, names, command in [("Generadores", generators, "make bench P=ac GEN="),
                                      ("Pruebas", cases, "make lab CASE=")]:
            heading(f"{title} ({len(names)})")
            for name in names:
                print("  " + command + name)
            print()
        return
    if mode == "status":
        git = ["git", "-C", ROOT]
        heading("Repositorio")
        run([*git, "status", "-sb", "--untracked-files=normal"])
        print()
        heading("Último commit")
        run([*git, "log", "-1", "--oneline"])
        ahead, behind = subprocess.check_output(
            [*git, "rev-list", "--left-right", "--count", "HEAD...origin/main"], text=True).split()
        print()
        heading("Comparación con origin/main")
        print(f"  {ahead} por enviar  ·  {behind} por recibir")
        return
    if mode in {"import-ac", "export-ac", "atcoder", "yosupo"}:
        titles = {"import-ac": "Importar soluciones", "export-ac": "Extensión de Chrome",
                  "atcoder": "Historial de AtCoder", "yosupo": "Historial de Yosupo"}
        heading(titles[mode])
        script = "yosupo.py" if mode == "yosupo" else "judges.py"
        options = {"export-ac": ["--extension"], "atcoder": ["--atcoder"]}.get(mode, [])
        run([sys.executable, ROOT / "tools" / script, *options, *sys.argv[2:]])
        mode = "sync"
    if mode == "sync":
        toolkit(["sync"])
        return
    if mode == "lab":
        cases = {f.stem[6:]: f for f in BENCH.glob("bench_*.sh")}
        if arg("CASE") not in cases:
            raise ValueError("Elige CASE con make benches.")
        heading("Laboratorio  ·  " + arg("CASE"))
        timed(["bash", cases[arg("CASE")], *shlex.split(arg("ARGS"))])
        return
    if mode == "clean":
        removed = 0
        for src in [*WORK.glob("*.cpp"), *Path.cwd().glob("*.cpp")]:
            dest = Path.cwd() / src.stem
            if is_binary(dest) and (CACHE / "built").exists() and str(dest) in (CACHE / "built").read_text().splitlines():
                dest.unlink()
                removed += 1
        note("Limpieza", f"Ejecutables eliminados · {removed}", "1;32")
        return
    if mode in {"tk", "new", "reset", "list", "deps", "find", "save", "shortcut"}:
        items = (arg("T") or arg("Q") or arg("EXTRA_TK")).split()
        file = p if p.endswith(".cpp") else p + ".cpp"
        if mode == "reset":
            cmd = ["reset", file, *arg("T").split()]
        elif mode == "new":
            cmd = ["new", file, *items]
        elif mode == "save":
            if not arg("URL"):
                raise ValueError("Falta URL del problema.")
            cmd = ["ac", arg("URL"), file, arg("SUB")]
        elif mode in ("tk","shortcut"):
            if mode == "tk" and not items:
                raise ValueError("Indica la plantilla, por ejemplo make tk lazy P=cf")
            cmd = [*(items if mode == "tk" else [sys.argv[2]]), file]
        else:
            cmd = [mode, *items]
        toolkit(cmd)
        return
    src = source(sys.argv[2] if len(sys.argv) > 2 else p)
    if mode in ("bench", "stress"):
        return bench(src, mode == "stress")
    inp = locate(arg("IN","in"), [WORK]) if mode == "run" else None
    binary = compile_cpp(src, Path.cwd() / src.stem, fmt=mode == "run")
    with (CACHE / "built").open("a") as f:
        print(binary, file=f)
    if not inp:
        note("Compilado", os.path.relpath(binary), "1;32")
    else:
        note("Ejecutando", f"{binary.name}  ·  entrada {os.path.relpath(inp)}")
        with inp.open("rb") as f:
            timed(["/usr/bin/time","-f","Tiempo       %e s  ·  Memoria  %M KiB", binary], stdin=f)


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    CACHE.mkdir(mode=0o700, exist_ok=True)
    try:
        main()
    except subprocess.CalledProcessError as e:
        if e.cmd[0] != str(ROOT / "tk"):
            note("Error", "Tiempo excedido (45 s)" if e.returncode == 124 else
                 f"Falló {Path(e.cmd[0]).name} (código {e.returncode})", "1;31")
        sys.exit(1)
    except (OSError, ValueError) as e:
        note("Error", str(e), "1;31")
        sys.exit(1)
