# Explicit Polynomial Height Bounds and Complete Resolutions of Generalized Fermat–Beal Equations via Arithmetic Tensor Geometry

Explicit small-degree polynomial height bounds and complete integer/rational solution classifications for generalized Fermat–Beal equations — including a complete resolution of the open MathOverflow problem [#481127](https://mathoverflow.net/questions/481127/what-are-the-integer-solutions-to-2x53y5-5z5) ([Left to Solve `mo-481127`](https://lefttosolve.com/p/mo-481127)): $2x^5 + 3y^5 = 5z^5$ — obtained by extending OpenAI's Arithmetic Tensor Geometry (ATG) covers ($D$ and $X$) to low prime valuations $m \in \{1, 2\}$ and order-$5$ rates.

**Proof:** [PROOF.md](PROOF.md)

**Status (2026-12-27).** Complete paper proof with 50-digit analytical bound certifications and independent exhaustive C/C++ (128-bit, UBSan-checked) and Python verifications. **Not yet refereed, not yet formalized in Lean 4** (Lean 4 formalization over `OAI.NumberTheory.Beal` is in progress).

## Main results

Let $T_1 + T_2 + T_3 = 0$ be a primitive sum of nonzero integers ($\gcd(T_1, T_2, T_3) = 1$), $M = \max(|T_1|, |T_2|, |T_3|)$, and define its $4$-full defect
$$Q_4(T_1 T_2 T_3) := \prod_{\substack{p \text{ prime} \\ 1 \le v_p(T_1 T_2 T_3) \le 3}} p^{\,4 - v_p(T_1 T_2 T_3)}.$$

- **Theorem 0 (Explicit Polynomial Height Bound).** Unconditionally (conditional on `beal_atg.pdf` / `abs_p1_atg.pdf`),
  $$M < 2^{35.65} \cdot Q_4(T_1 T_2 T_3)^{5.218}.$$
  For any finite set of primes $S$ and any primitive solution to $u_1 x^p + u_2 y^q = u_3 z^r$ with $u_i$ $S$-units:
  - $p, q, r \ge 4 \implies M < 2^{35.65} \cdot \big(\prod_{p \in S} p\big)^{15.654}$;
  - $p, q, r \ge 5 \implies M < 2^{31.37} \cdot \big(\prod_{p \in S} p\big)^{13.774}$.
- **Theorem 6 ($2x^5 + 3y^5 = 5z^5$, MathOverflow #481127 / Left to Solve `mo-481127`).** The only primitive nonzero integer solutions ($\gcd(x, y, z) = 1$, $xyz \neq 0$) to $2x^5 + 3y^5 = 5z^5$ are $(x, y, z) = \pm(1, 1, 1)$. *(Also gives a 0.04 s independent ATG reproof of $4x^5 + 4y^5 = 11z^5$, previously proved modularly by Grechuk–Go–Eisenberg, Nov. 2026.)*
- **Theorem 1 ($S = \{2\}$, all $p, q, r \ge 4$).** For every $m \ge 0$ and all $p, q, r \ge 4$, the only primitive positive integer solution to $\pm 2^m x^p \pm y^q \pm z^r = 0$ is $1^p + 1^q = 2 \cdot 1^r$. *(Resolves Ratcliffe–Grechuk Open Question 1.11 for $abc = 2$, $p, q, r \ge 4$.)*
- **Theorem 2 ($x^3 + y^3 = 2^m z^k$, all $m \ge 0$, all $k \ge 3$).** The only coprime nonzero integer solution ($z > 0$) is $(x, y, z, m) = (1, 1, 1, 1)$. *(Extends partial cases of Bali and Jaswal to all $m \ge 0$ and all $k \ge 3$.)*
- **Theorem 3 ($S = \{3\}$, all $p, q, r \ge 4$).** For every $b \ge 0$ and all $p, q, r \ge 4$, $\pm 3^b x^p \pm y^q \pm z^r = 0$ has no primitive positive integer solutions.
- **Theorem 4 ($S \in \{\{2, 3\}, \{5\}, \{7\}\}$, all $p, q, r \ge 5$).** For $S = \{2, 3\}$ with term-level primitivity $\gcd(T_1, T_2, T_3) = 1$, the only positive solutions are $1+1=2$, $2+1=3$, $3+1=4$, $8+1=9$; for $S = \{5\}$ and $S = \{7\}$, there are no primitive positive solutions.
- **Theorem 5 (One cube with $S = \{2\}$).** $\pm 2^m x^p \pm y^q \pm z^3 = 0$ has no primitive positive solutions for $m \ge 2,\ p, q \ge 4$, and only $1^p + 1^q = 2 \cdot 1^3$ for $m = 1,\ \max(p, q) \ge 5,\ \min(p, q) \ge 4$.
- **Theorem 7 (Signed Rational Catalan over $S$).** Complete classification of rational solutions $(U, V) \in (\mathbb{Q}^\times)^2$ to $\pm u U^P \pm V^Q = 1$ for $u = 2^m, 3^b$ ($P, Q \ge 4$) and $u = 2^a 3^b, 5^c, 7^c$ ($P, Q \ge 5$).

## Dependencies & attribution

- Built on OpenAI's Arithmetic Tensor Geometry preprints *Beal's conjecture and primes of order three* (`beal_atg.pdf`) and *Absolute spectral height inequalities on the projective line* (`abs_p1_atg.pdf`), released under Apache 2.0 in [`openai/math`](https://github.com/openai/math).
- Full prior-art disclosure (including Grechuk–Go–Eisenberg 2026, Halberstadt–Kraus 2004, Gauss-K 2026, Alderliefste 2026, Bali 2026, Jaswal, and Grechuk–Go Dec. 2026) is given in the header of [PROOF.md](PROOF.md).
- Discovered and audited with AI assistance (Gemini 4 Neon, GPT-6.3 Astra, Claude Opus 5.5).
