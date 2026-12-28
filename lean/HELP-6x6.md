# Help finish the 6×6 proof in Lean

**What this is about.** Put Langton's ant and all black squares inside a 6×6 square, in any way. Kenichi Osaki found by a [GPU search](https://github.com/To-marigi/langtons-ant-highway/tree/main/box6_all) that the ant always ends up on the highway, after at most 500,148 moves. We want to prove that in Lean. The proof is written, but it needs a big computation: 1,536 separate parts of about 80 to 90 minutes each on one core, a little over 2,000 core-hours. You can do as many or as few as you like.

**You need** a 64-bit computer that can run for a few hours, Python 3.8 or newer, git, and about 4 GB of disk space, mostly for Lean itself. The commands were tested on Linux, and Kenichi Osaki ran `six.py test` on Windows 11 without changes. macOS should work too, but nobody has tried yet.

## 1. Ask for a range

Write in the [thread](https://github.com/nasqret/langton/issues/1) how many parts you want to do. You get a range of numbers, such as 128-159, so that nobody does the same work twice. With 8 cores, 32 parts take about 6 hours.

## 2. Install Lean

Linux and macOS:

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
```

Windows: follow the [elan instructions](https://github.com/leanprover/elan#installation). Then open a new terminal. The right version of Lean is downloaded in the next step.

## 3. Get the files and try it

```bash
git clone https://github.com/oliverboersma/langtons-ant-4x4
cd langtons-ant-4x4/lean
python3 six.py test
```

This takes a few minutes. It tells you how long one part takes on your computer.

## 4. Compute your parts

```bash
python3 six.py run 128-159 --cores 8
```

Use your own range and number of cores. Without `--cores` it uses all cores but one.

* You see a line each time a part is finished. The first ones take an hour or more.
* **You can stop at any time** with Ctrl-C. Finished parts are kept, half-done parts start again. The same command goes on where you stopped.
* Don't change or update the files in between. If you do, finished parts may have to be computed again.
* **If it says that a proposition is false, please tell us.** That would mean that the result or the proof is wrong. The message can contain folder names from your computer, so look through it before you post it.

## 5. Send the report

```bash
python3 six.py report --name "Your Name"
```

Paste the text it prints in the thread. It holds the name you typed, the finished parts, the computing time, your kind of system, and a code for the version of the files. You may send a report when only some of your parts are finished.

**Please send only this text, not the compiled files.** Loading someone else's compiled Lean file runs code from it, so we don't accept them. Keep your folder if you can, until all parts are done.

---

## For the organiser

* Save each report as a text file in `six-reports/`, then run `python3 six.py tally`. It shows which parts are still missing, and doesn't count reports made with other files.
* Part `n` is column `n / 256`, part `n % 256`: the file `Sweep6/C{column}P{part}.lean`.
* **Don't change the files that the parts import while people are computing** (`Ant/Box6Def.lean` and everything it imports, and `lean-toolchain`). Reports made before and after would not fit together.

## What we can say when all parts are reported

[`Of6.lean`](Of6.lean) proves in Lean that 6×6 follows if all 1,536 parts hold (`langton_6x6_of_parts`). Each part is then checked by Lean on somebody's computer. But a report is only text: **it doesn't prove that the computation was done, so we rely on the people who send them.** We will say so, and list who did what.

A single Lean build of the full theorem, `langton_6x6` in [`Box6.lean`](Box6.lean), needs all parts on one computer: `python3 make_sweep6.py`, then `lake build Box6`.

This text and `six.py` were written with Claude (Anthropic).
