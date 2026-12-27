"""Generate the kernel-checked sieve parts for 2x^5 + 3y^5 = 5z^5.

Part j covers k in [32768 j, 32768 (j+1)), i.e. odd z = 2k + 1, split into
32 batches of 1024 values, each proved by `decide +kernel`.
"""
import pathlib

PARTS, BATCHES, SIZE = 16, 32, 1024
CHUNK = BATCHES * SIZE
root = pathlib.Path(__file__).resolve().parent.parent / "GeneralizedBeal"

for j in range(PARTS):
    lines = [
        "import GeneralizedBeal.Sieve235Combine",
        "",
        f"/-! Kernel certificate for the odd `z = 2k + 1` with "
        f"`{CHUNK * j} ≤ k < {CHUNK * (j + 1)}`. -/",
        "",
        "set_option autoImplicit false",
        "set_option maxHeartbeats 0",
        "",
        f"namespace GeneralizedBeal.Sieve235.Part{j:02d}",
        "",
        "open GeneralizedBeal.Sieve235",
        "",
    ]
    for b in range(BATCHES):
        lines.append(
            f"theorem b{b:02d} : checkBatch ({CHUNK} * {j} + {SIZE} * {b}) {SIZE} = true := by\n"
            f"  decide +kernel\n"
        )
    lines += [
        f"theorem part : checkBatch ({CHUNK} * {j}) {CHUNK} = true :=",
        f"  checkBatch_chunks ({CHUNK} * {j}) {SIZE} {BATCHES} fun m hm =>",
        "    match m, hm with",
    ]
    for b in range(BATCHES):
        lines.append(f"    | {b}, _ => b{b:02d}")
    lines += [
        f"    | _ + {BATCHES}, h => absurd h (by omega)",
        "",
        f"end GeneralizedBeal.Sieve235.Part{j:02d}",
        "",
    ]
    (root / f"Sieve235Part{j:02d}.lean").write_text("\n".join(lines), encoding="utf-8")
print("wrote", PARTS, "parts")
