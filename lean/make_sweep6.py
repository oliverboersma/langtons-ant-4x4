"""Writes the modules of the 6x6 computation: Sweep6/C{column}P{part}.lean and the files that join them.

6 columns x 256 parts, 2^28 exit states each. They are generated and not kept in the repository.
Usage, in lean/:  python3 make_sweep6.py"""
import os

os.makedirs("Sweep6", exist_ok=True)
os.makedirs("Join6", exist_ok=True)


def write(path, text):
    if not os.path.exists(path) or open(path).read() != text:
        with open(path, "w") as f:
            f.write(text)


for c in range(6):
    for p in range(256):
        write(f"Sweep6/C{c}P{p:03d}.lean", f"""import Ant.Box6Def

theorem Ant.part6_{c}_{p:03d} : Ant.Part6 {c} {p} := by native_decide
""")
    for g in range(16):
        ps = range(16 * g, 16 * g + 16)
        write(f"Join6/C{c}G{g:02d}.lean",
              "".join(f"import Sweep6.C{c}P{p:03d}\n" for p in ps) + f"""
theorem Ant.join6_{c}_{g:02d} (i : Nat) (h : i < 16) : Ant.Part6 {c} ({16 * g} + i) := by
  match i, h with
""" + "".join(f"  | {i}, _ => exact part6_{c}_{p:03d}\n" for i, p in enumerate(ps))
              + "  | i + 16, h => exact absurd h (by omega)\n")
    write(f"Join6/C{c}.lean",
          "".join(f"import Join6.C{c}G{g:02d}\n" for g in range(16)) + f"""
theorem Ant.column6_{c} (p : Nat) (h : p < 256) : Ant.Part6 {c} p := by
  have e : p = 16 * (p / 16) + p % 16 := by omega
  have hi : p % 16 < 16 := by omega
  have hg : p / 16 < 16 := by omega
  rw [e]
  generalize p % 16 = i at hi
  match p / 16, hg with
""" + "".join(f"  | {g}, _ => exact join6_{c}_{g:02d} i hi\n" for g in range(16))
          + "  | g + 16, h => exact absurd h (by omega)\n")
print("wrote Sweep6/ and Join6/")
