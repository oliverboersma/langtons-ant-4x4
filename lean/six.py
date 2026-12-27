#!/usr/bin/env python3
"""Compute some of the 1,536 parts of the 6x6 proof in Lean. Instructions: HELP-6x6.md.

  python3 six.py test                      a trial run of a few minutes, with the time one part will take
  python3 six.py run 128-159 --cores 8     compute parts 128 to 159. Stop with Ctrl-C, go on with the same command
  python3 six.py report --name NAME        write a text report of the finished parts
  python3 six.py tally                     what all reports in six-reports/ cover (for the organiser)

Needs Python 3.8 or newer and Lean (elan). Written with Claude (Anthropic)."""
import argparse, glob, hashlib, os, platform, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
LOG = "six-log.tsv"  # part number, seconds: written on the volunteer's computer, not kept in git
TOTAL = 6 * 256
TRY = 2 ** 22  # states in one trial piece: 1/64 of a part


def module(n):
    return f"Sweep6.C{n // 256}P{n % 256:03d}"


def number(name):
    m = re.fullmatch(r"Sweep6\.C(\d)P(\d{3})", name)
    return int(m[1]) * 256 + int(m[2]) if m else None


def parse(text):
    """'0-3,17' -> [0, 1, 2, 3, 17]"""
    out = set()
    for piece in text.replace(" ", "").split(","):
        m = re.fullmatch(r"(\d+)(?:-(\d+))?", piece)
        if not m:
            sys.exit(f"I can't read '{piece}'. Write parts like 128-159 or 5,9,20-30.")
        a, b = int(m[1]), int(m[2] or m[1])
        if a > b or b >= TOTAL:
            sys.exit(f"'{piece}' is not a range of parts between 0 and {TOTAL - 1}.")
        out.update(range(a, b + 1))
    return sorted(out)


def ranges(ns):
    """[0, 1, 2, 3, 17] -> '0-3,17'"""
    out, ns = [], sorted(ns)
    for n in ns:
        if out and n == out[-1][1] + 1:
            out[-1][1] = n
        else:
            out.append([n, n])
    return ",".join(str(a) if a == b else f"{a}-{b}" for a, b in out)


def fingerprint():
    """Names the exact definitions a part is computed with: the Lean version and every file it imports."""
    todo, seen = ["Ant.Box6Def"], {}
    while todo:
        m = todo.pop()
        if m not in seen:
            with open(m.replace(".", "/") + ".lean", encoding="utf-8") as f:  # newlines are normalised
                seen[m] = f.read()
            todo += re.findall(r"^import (Ant\.\S+)", seen[m], re.M)
    h = hashlib.sha256(open("lean-toolchain", encoding="utf-8").read().strip().encode())
    for m in sorted(seen):
        h.update(f"\n== {m}\n{seen[m]}".encode())
    return h.hexdigest()[:16]


def lake(args, cores=None, **kw):
    env = dict(os.environ)
    if cores:
        env["LEAN_NUM_THREADS"] = str(cores)
    try:
        return subprocess.Popen(["lake"] + args, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, encoding="utf-8", errors="replace", **kw)
    except FileNotFoundError:
        sys.exit("I can't find 'lake'. Install Lean first (see HELP-6x6.md), then open a new terminal.")


def call(args, cores=None):
    p = lake(args, cores)
    out = p.communicate()[0]
    return p.returncode, out


def prepare():
    subprocess.run([sys.executable, "make_sweep6.py"], check=True, stdout=subprocess.DEVNULL)
    print("Building the checker (the first time, this also downloads Lean) ...", flush=True)
    code, out = call(["build", "Ant"])
    if code:
        sys.exit(out[-3000:] + "\nThe checker did not build. Please send us the message above.")


def finished(ns):
    """The parts in ns that Lean has accepted here, with the present files. Lake checks this; nothing is computed."""
    ns = list(ns)
    if not ns:
        return []
    if call(["build", "--no-build"] + [module(n) for n in ns])[0] == 0:
        return ns
    if len(ns) == 1:
        return []
    h = len(ns) // 2
    return finished(ns[:h]) + finished(ns[h:])


def hours(s):
    return f"{s / 3600:.1f} hours" if s >= 5400 else f"{s / 60:.0f} minutes"


def cmd_test(a):
    prepare()
    k = a.cores
    print(f"Computing {k} trial piece{'s' * (k > 1)} at the same time, each 1/64 of a part ...", flush=True)
    for i in range(k):
        with open(f"Sweep6/Try{i}.lean", "w", encoding="utf-8") as f:
            f.write(f"import Ant.Box6Def\n-- {time.time()}\n\ntheorem Ant.try6_{i} : Fast.checkExitsBy 4320 6 2 (leftOut6 2) "
                    f"(181 * 2 ^ 28 + {i % 64} * {TRY}) {TRY} = true := by native_decide\n")
    try:
        t = time.time()
        code, out = call(["build"] + [f"Sweep6.Try{i}" for i in range(k)], k)
        t = time.time() - t
    finally:
        for i in range(k):
            os.remove(f"Sweep6/Try{i}.lean")
    if code:
        sys.exit(out[-3000:] + "\nThe trial failed. Please send us the message above.")
    part = 64 * t
    print(f"It works. With {k} core{'s' * (k > 1)}, one part takes about {hours(part)} here, and you finish about "
          f"{86400 / part * k:.0f} parts a day.")


def cmd_run(a):
    ns = parse(a.parts)
    prepare()
    done = finished(ns)
    todo = [n for n in ns if n not in set(done)]
    print(f"{len(ns)} parts, {len(done)} already finished. Computing {len(todo)} on {a.cores} cores.", flush=True)
    if not todo:
        return
    print("Each part takes an hour or more. Ctrl-C stops: finished parts are kept, half-done ones start again.",
          flush=True)
    p = lake(["build"] + [module(n) for n in todo], a.cores)
    count, rest = 0, []
    try:
        for line in p.stdout:
            m = re.search(r"Built (Sweep6\.C\dP\d{3}) \(([\d.]+)(ms|s)\)", line)
            if m:
                count += 1
                with open(LOG, "a", encoding="utf-8") as f:
                    f.write(f"{number(m[1])}\t{float(m[2]) / (1000 if m[3] == 'ms' else 1):.0f}\n")
                print(f"{time.strftime('%d %b %H:%M')}  part {number(m[1])} finished ({count} of {len(todo)})", flush=True)
            else:
                rest.append(line)
        p.wait()
    except KeyboardInterrupt:
        p.terminate()
        p.wait()
        print(f"\nStopped. {count} parts finished in this run. The same command goes on from here.")
        return
    if p.returncode:
        print("".join(rest)[-3000:])
        sys.exit("At least one part did not finish. If the message says that a proposition is false, that is important: "
                 "please send it to us. Otherwise run the same command again.")
    print("All parts in this range are finished. Now run: python3 six.py report --name YOUR_NAME")


def cmd_report(a):
    secs = {}
    if os.path.exists(LOG):
        for line in open(LOG, encoding="utf-8"):
            n, s = line.split()
            secs[int(n)] = int(s)
    have = [n for n in range(TOTAL)
            if os.path.exists(f".lake/build/lib/lean/Sweep6/C{n // 256}P{n % 256:03d}.olean")]
    code, out = call(["build", "Ant"])
    if code:
        sys.exit(out[-3000:])
    done = finished(have)
    if not done:
        sys.exit("No finished parts here yet.")
    name = re.sub(r"[^\w .-]", "", a.name).strip() or "unnamed"
    timed = [secs[n] for n in done if n in secs]
    text = "\n".join([
        "6x6 parts report, version 1",
        f"name: {name}",
        f"files: {fingerprint()}",
        f"lean: {open('lean-toolchain', encoding='utf-8').read().strip()}",
        f"system: {platform.system()} {platform.machine()}",
        f"finished: {ranges(done)}",
        f"count: {len(done)}",
        f"core-hours: {sum(timed) / 3600:.1f} for {len(timed)} timed parts",
    ]) + "\n"
    path = f"six-report-{re.sub(r'[^A-Za-z0-9-]', '-', name)}.txt"
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(text)
    print(f"Saved as {path}. Paste the text above in the thread.")


def cmd_tally(a):
    want, by, bad = fingerprint(), {}, 0
    for path in sorted(glob.glob("six-reports/*.txt")):
        d = dict(re.findall(r"^([\w-]+): (.*)$", open(path, encoding="utf-8").read(), re.M))
        ns = parse(d.get("finished", ""))
        problem = ("made with other files" if d.get("files") != want else
                   "count doesn't match" if str(len(ns)) != d.get("count") else "")
        print(f"{path}: {d.get('name')}, {len(ns)} parts" + (f"  NOT COUNTED: {problem}" if problem else ""))
        bad += bool(problem)
        for n in ns if not problem else []:
            by.setdefault(n, []).append(d.get("name"))
    left = [n for n in range(TOTAL) if n not in by]
    print(f"\nreported: {len(by)} of {TOTAL}\nmore than once: {ranges(n for n in by if len(by[n]) > 1) or 'none'}")
    print(f"still missing: {ranges(left) or 'none'}")
    sys.exit(1 if bad else 0)


def main():
    os.chdir(HERE)
    cores = os.cpu_count() or 1
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("test", "run"):
        p = sub.add_parser(name)
        if name == "run":
            p.add_argument("parts", help="for example 128-159")
        p.add_argument("--cores", type=int, default=max(1, cores - 1), help="default: all but one")
    sub.add_parser("report").add_argument("--name", required=True, help="how you want to be credited")
    sub.add_parser("tally")
    a = ap.parse_args()
    if getattr(a, "cores", 1) < 1 or getattr(a, "cores", 1) > cores:
        ap.error(f"--cores must be between 1 and {cores}")
    {"test": cmd_test, "run": cmd_run, "report": cmd_report, "tally": cmd_tally}[a.cmd](a)


if __name__ == "__main__":
    main()
