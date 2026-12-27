# Verification results (27 December 2026)

Toolchain: Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, vendored
`openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2` (all 810 files under `lean/OAI/`
compared byte for byte with that commit: 0 differences).

## Axioms

`#print axioms` on each main theorem:

| Theorem | Axioms |
| :--- | :--- |
| `GeneralizedBeal.MO481127.main` | `propext`, `Classical.choice`, `Quot.sound` |
| `GeneralizedBeal.height_bound_235` | `propext`, `Classical.choice`, `Quot.sound` |
| `GeneralizedBeal.theorem0_five_general` | `propext`, `Classical.choice`, `Quot.sound` |
| `GeneralizedBeal.theorem0_four_unit_order` | `propext`, `Classical.choice`, `Quot.sound` |
| `GeneralizedBeal.defect_height_bound` | `propext`, `Classical.choice`, `Quot.sound` |
| `GeneralizedBeal.four_bound` | `propext`, `Classical.choice`, `Quot.sound` |
| `GeneralizedBeal.valid_four_five` | `propext`, `Classical.choice`, `Quot.sound` |

The statement of Left to Solve `mo-481127` is checked against `main` by

```lean
example : ∀ x y z : ℤ, Int.gcd (Int.gcd x y) z = 1 → x * y * z ≠ 0 →
    2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5 → (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = -1 ∧ y = -1 ∧ z = -1) :=
  GeneralizedBeal.MO481127.main
```

The sources contain no `sorry`, `admit`, `axiom` or `native_decide`.

## leanchecker

`lake env leanchecker GeneralizedBeal.<Module>` replays every declaration of the module through
the kernel:

| Module | Result | Time |
| :--- | :--- | ---: |
| `GeneralizedBeal.Sieve235` | ok | 43 s |
| `GeneralizedBeal.Sieve235Combine` | ok | 37 s |
| `GeneralizedBeal.Sieve235Proof` | ok | 41 s |
| `GeneralizedBeal.FiberExtend` | ok | 39 s |
| `GeneralizedBeal.Theorem0` | ok | 46 s |
| `GeneralizedBeal.MO481127` | ok | 46 s |
| `GeneralizedBeal.Sieve235Part00` | ok | 311 s |
| `GeneralizedBeal.Sieve235Part01` | ok | 338 s |
| `GeneralizedBeal.Sieve235Part02` | ok | 134 s |
| `GeneralizedBeal.Sieve235Part03` | ok | 516 s |
| `GeneralizedBeal.Sieve235Part04` | ok | 224 s |
| `GeneralizedBeal.Sieve235Part05` | ok | 121 s |
| `GeneralizedBeal.Sieve235Part06` | ok | 144 s |
| `GeneralizedBeal.Sieve235Part07` | ok | 137 s |
| `GeneralizedBeal.Sieve235Part08` | ok | 131 s |
| `GeneralizedBeal.Sieve235Part09` | ok | 143 s |
| `GeneralizedBeal.Sieve235Part10` | ok | 167 s |
| `GeneralizedBeal.Sieve235Part11` | ok | 141 s |
| `GeneralizedBeal.Sieve235Part12` | ok | 135 s |
| `GeneralizedBeal.Sieve235Part13` | ok | 142 s |
| `GeneralizedBeal.Sieve235Part14` | ok | 144 s |
| `GeneralizedBeal.Sieve235Part15` | ok | 148 s |

The times include the parallel load of the machine (4 cores). Each sieve part re-runs its 32 kernel computations.

## Independent search

[`tools/search235.c`](../tools/search235.c) shares no code with the Lean sieve. It checks every
odd `0 < z < 2^20` and every `y ≡ z (mod 10)` with `|y| < 9 * 2^17`, using exact residue filters
modulo 11, 31, 41, 61, 71, 101, 131 and 151 and an exact 128-bit fifth-root test. It found
5,730,425 candidates and the single primitive solution `(x, y, z) = (1, 1, 1)`.
