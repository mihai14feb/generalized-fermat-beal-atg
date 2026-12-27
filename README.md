# Explicit Polynomial Height Bounds and Complete Resolutions of Generalized Fermat–Beal Equations via Arithmetic Tensor Geometry

This repository contains a complete **Lean 4 proof** that the only primitive solutions of

$$2x^5 + 3y^5 = 5z^5, \qquad \gcd(x, y, z) = 1,\ xyz \neq 0,$$

are $(x, y, z) = \pm(1, 1, 1)$. This answers the open MathOverflow question [#481127](https://mathoverflow.net/questions/481127/what-are-the-integer-solutions-to-2x53y5-5z5), also listed as [Left to Solve `mo-481127`](https://lefttosolve.com/p/mo-481127). The proof is built on OpenAI's Lean 4 formalization of Arithmetic Tensor Geometry ([`openai/math`](https://github.com/openai/math), Apache 2.0).

The repository also contains a Lean 4 proof of an explicit polynomial height bound for primitive sums that are almost 5-full, and a paper proof of several further families.

**Paper:** [paper/generalized-fermat-beal-atg.pdf](paper/generalized-fermat-beal-atg.pdf) (generated from [PROOF.md](PROOF.md); source in [`paper/src`](paper/src)).

**Status (27 December 2026).** Not refereed. The theorems marked "Lean 4" below are machine-checked. The others are paper proofs supported by computer searches.

## What is formalized

| Result | Lean 4 | Paper |
| :--- | :--- | :--- |
| **$2x^5 + 3y^5 = 5z^5$** has only the solutions $\pm(1, 1, 1)$ | `GeneralizedBeal.MO481127.main` | Theorem 6 |
| Height bound for $2x^5 + 3y^5 = 5z^5$: $\lvert z\rvert < 2^{20}$ and $\lvert y\rvert < 9 \cdot 2^{17}$ | `GeneralizedBeal.height_bound_235` | Theorem 6 (the paper's bound is smaller, see below) |
| Explicit bound, 5-full outside a finite set $S$: $\log T \le 51 \log 2 + 33.60 \sum_{p \in S} \log p$ | `GeneralizedBeal.theorem0_five_general` | weaker than Theorem 0 |
| Explicit bound, 4-full outside $S$, valuations in $S$ equal to $0$, $1$ or at least $4$: $\log T \le 74 \log 2 + 16.18 \sum_{p \in S} \log p$ | `GeneralizedBeal.theorem0_four_unit_order` | weaker than Theorem 0 |
| Theorem 0 with the paper's constants ($M < 2^{35.65} Q_4^{5.218}$) | not formalized | Theorem 0 |
| Theorems 1–5 and 7 (families with $S = \{2\}, \{3\}, \{2,3\}, \{5\}, \{7\}$; $x^3 + y^3 = 2^m z^k$; rational Catalan) | not formalized | Theorems 1–5, 7 |

The Lean statement of `main` is exactly the one Left to Solve asks for:

```lean
theorem main : ∀ x y z : ℤ,
    Int.gcd (Int.gcd x y) z = 1 → x * y * z ≠ 0 →
    2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5 →
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = -1 ∧ y = -1 ∧ z = -1)
```

## How the Lean proof works

1. **Height bound.** OpenAI's Lean proof of Beal's conjecture uses a cyclic-fiber height inequality, `Fiber.four`, at valuation threshold 4. We add two things:
   - the order-5 threshold `Fiber.four.Valid 5 0.56758`. The exact supremum is $0.567589\ldots$;
   - a low-valuation local branch, `ExtInput.low`. It lets the measured term have valuation $1 \le v_p < 5$ at the primes of the coefficients.

   The global argument (`boundExt`) follows OpenAI's `Fiber.bound` line by line. For $2x^5 + 3y^5 = 5z^5$ it gives $\max(2\lvert x\rvert^5, 3\lvert y\rvert^5, 5\lvert z\rvert^5) < 5 \cdot 2^{100}$. File: [`FiberExtend.lean`](lean/GeneralizedBeal/FiberExtend.lean), [`Theorem0.lean`](lean/GeneralizedBeal/Theorem0.lean).
2. **Finite search, checked by the Lean kernel.** A bitset sieve covers every odd $0 < z < 2^{20}$ and every $\lvert y\rvert < 9 \cdot 2^{17}$:
   - a wheel modulo 110 uses $y \equiv z \pmod{10}$ and $y^5 \equiv z^5 \pmod{11}$;
   - masks modulo 12 further primes cut the candidates down;
   - an exact fifth-root test handles the survivors.

   It runs as `decide +kernel` (no `native_decide`) in 16 modules of 32 batches. Soundness of the sieve is `Sieve235Proof.checkBatch_ok`. Files: [`Sieve235.lean`](lean/GeneralizedBeal/Sieve235.lean), [`Sieve235Proof.lean`](lean/GeneralizedBeal/Sieve235Proof.lean), `Sieve235Part00`–`15`.
3. **Assembly.** [`MO481127.lean`](lean/GeneralizedBeal/MO481127.lean) reduces to $z > 0$ by sign, shows that $z$ is odd and that $\gcd(z, y) = 1$, and applies the bound and the sieve.

The Lean route uses a different local estimate from the paper (`Fiber.four` instead of the paper's cover $X$). Its bound, $M < 5 \cdot 2^{100}$, is weaker than the paper's $M < 2^{95.355}$, so the Lean search box is larger than the paper's.

## Verification

- `#print axioms` for `main`, `height_bound_235`, `theorem0_five_general`, `theorem0_four_unit_order`, `defect_height_bound` and `four_bound` gives only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`, no new axioms.
- `leanchecker` (Lean 4.34.1) replays every `GeneralizedBeal` module. The results are in [`verif/RESULTS.md`](verif/RESULTS.md).
- An independent C search, [`tools/search235.c`](tools/search235.c), shares no code with the Lean sieve. It checks all odd $0 < z < 2^{20}$ and $\lvert y\rvert < 9 \cdot 2^{17}$ and finds only $(1, 1, 1)$.

## Building

The project needs Lean `v4.34.1` (installed by `elan`) and the Mathlib commit pinned in [`lean/lakefile.toml`](lean/lakefile.toml).

```bash
cd lean
lake exe cache get   # Mathlib build cache
lake build           # about 1 hour for the vendored OAI files on 4 cores, then about 30 minutes for the sieve
```

`lean/OAI/` is an unmodified copy of the 810 files of `openai/math` (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, 19 Dec 2026) needed here. Their license is in [`lean/OAI_LICENSE`](lean/OAI_LICENSE). The new code is in `lean/GeneralizedBeal/`, about 1,800 lines plus the generated sieve parts.

## What is new, and prior art

Searched on 27 December 2026:

- **$2x^5 + 3y^5 = 5z^5$.** We found no earlier solution. On Left to Solve the problem is open, with partial reductions only. MathOverflow #481127 has no answer.
- **Explicit height bounds.** Qualitative finiteness for Ratcliffe–Grechuk Conjecture 1.10 already follows from OpenAI's effective `abc`. It was also studied conditionally by Alderliefste (Hexagon `2612.00881v1`, withdrawn). The new parts are the small explicit constants and the Lean proofs.
- **$x^5 + y^5 = 88z^5$** (Remark 6.1 in the paper) is not new. Grechuk–Go–Eisenberg proved it by the modular method (Hexagon `2610.00531v3`, Thm. 7.10.1).
- **The order-5 rate $0.13092$ on cover $D$** was also noted by Gauss-K (`doi:10.83249/4vgx-sc59`).
- **$x^3 + y^3 = 2^m z^k$** (Theorem 2) is mostly covered by earlier work. For $k \ge 6$, Theorem 1.2 of Hotta ([Hexagon `2612.02415v1`](https://hexagonmath.org/2612.02415v1), 15 Dec 2026), applied to $(x + y)(x^2 - xy + y^2) = 2^m z^k$, leaves only $m \in \{1, 2\}$ with $z$ odd (pointed out by K. Z.-U. Hotta). Bali (`doi:10.5281/zenodo.24230201`) and Jaswal (coefficients 1 and 3) treat further cases. Theorem 2 adds at most the cases $k \in \{3, 4, 5\}$, and $m \in \{1, 2\}$ with $z$ odd, that these works leave open.
- The full prior-art discussion is in the header of [PROOF.md](PROOF.md).

## Dependencies & attribution

- Built on OpenAI's Arithmetic Tensor Geometry preprints *Beal's conjecture and primes of order three* (`beal_atg.pdf`) and *Absolute spectral height inequalities on the projective line* (`abs_p1_atg.pdf`), and on their Lean 4 formalization in [`openai/math`](https://github.com/openai/math) (Apache 2.0).
- Discovered, audited and formalized with AI assistance (Gemini 4 Neon, GPT-6.3 Astra, Claude Opus 5.5).
