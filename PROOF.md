# Explicit Polynomial Height Bounds and Complete Resolutions of Generalized Fermat–Beal Equations via Arithmetic Tensor Geometry

*Paper proof & computational certification — 27 December 2026. Not refereed. Theorem 6 ($2x^5 + 3y^5 = 5z^5$) is fully formalized in Lean 4, by a different route from the paper's (Section 5); the other theorems are paper proofs.*

> [!IMPORTANT]
> **Dependency, Prior Art & Attribution Disclosure (audited Dec 27, 2026).**
> - **ATG Engine:** Every theorem builds on the spectral height inequality and dihedral/degree-twelve covers ($D$ and $X$) of OpenAI's `beal_atg.pdf` and `abs_p1_atg.pdf` (Dec 2026). As documented in [`openai/math/lean/docs/385.md`](https://github.com/openai/math) (Apache 2.0), OpenAI's Lean 4 formalization (`OAI.NumberTheory.Beal`) uses an adapted implementation rather than the exact text of the four preprints; see Section 5.
> - **Related 2026 Prior Art:** Qualitative/effective finiteness for Ratcliffe–Grechuk Conjecture 1.10 follows from OpenAI's effective `abc` (`abc_atg.pdf`, $\mathrm{tow}_6$) and was studied conditionally by Alderliefste (Hexagon `2612.00881v1`, Dec 2026, withdrawn, exponent $1806$); **Theorem 0** contributes the first unconditional small-degree polynomial height bound ($Q_4^{5.218}$ / $Q_4^{4.592}$) directly from `beal_atg.pdf`. The order-5 Cover $D$ rate $G_0(5) = 0.13092$ was also noted by Gauss-K (`doi:10.83249/4vgx-sc59`, Dec 16, 2026). For $x^3 + y^3 = 2^m z^k$ (**Theorem 2**), most cases were already settled: for $k \ge 6$, Theorem 1.2 of Hotta (Hexagon `2612.02415v1`, Dec 15, 2026; some prime occurs in $x^2 - xy + y^2$ with exponent $3$, $4$ or $5$ whenever $x^3 + y^3$ is $3$-full), applied to $(x + y)(x^2 - xy + y^2) = 2^m z^k$, leaves only $m \in \{1, 2\}$ with $z$ odd (pointed out by K. Z.-U. Hotta); partial cases were also treated by Bali (`doi:10.5281/zenodo.24230201`, Nov 2026: $a \le 5$ with $2 \mid C$ or $3 \mid C$) and Jaswal (coefficients $1, 3$). Theorem 2 adds at most the cases $k \in \{3, 4, 5\}$, and $m \in \{1, 2\}$ with $z$ odd, that these works leave open. The equation $4x^5 + 4y^5 = 11z^5$ ($\iff x^5 + y^5 = 88z^5$) was already resolved via the modular method by Grechuk–Go–Eisenberg (Hexagon `2610.00531v3`, Nov 23, 2026, Thm. 7.10.1), and $c \in \{68, 74, 87\}$ by Halberstadt–Kraus (2004); our proof of them in Remark 6.1 is an independent ATG reproof. By contrast, **$2x^5 + 3y^5 = 5z^5$ (Theorem 6; MathOverflow #481127 / Left to Solve `mo-481127`, difficulty 85/100)**, **Theorems 1, 3, 4, 5, 7**, the remaining cases of **Theorem 2**, and the explicit polynomial bound **Theorem 0** (via Lemmas A, B, D) remain genuinely new and were verified independently (including C++ UBSan re-runs and 50-digit interval checks). Note also that Grechuk–Go (Hexagon `2612.06654v1`, Dec 23, 2026) addresses powerful values $az^j + b = X^2 Y^3$ via `emw_atg.pdf` and does not overlap with our Cover $X$ low-valuation analysis or $2x^5 + 3y^5 = 5z^5$. Classical citations (Euler 1770, Legendre 1798, Bruin 2000) are explicitly flagged in Theorem 2.

---

## 0. Executive Summary of Results

Let $A, B, C$ be nonzero integers with $A + B + C = 0$ and $\gcd(A, B, C) = 1$, and set $M = \max(|A|, |B|, |C|)$, $H = \log M$. In `beal_atg.pdf`, OpenAI's Arithmetic Tensor Geometry (ATG) covers $D$ (degree $6$) and $X$ (degree $12$) prove Beal's conjecture by bounding primitive sums of $3$-full integers. Crucially, the local $p$-adic jet analysis in `beal_atg.pdf` Section 6 assumed every prime valuation dividing $ABC$ is at least $3$ (or $4$ over $\mathbb{E} = \mathbb{Z}[\zeta]$).

We extend the $A_{\mathrm{inf}}$ first-order derivative analysis of `beal_atg.pdf` (Lemmas 4.1, 4.2, 5.2, 5.3, 6.1–6.5) to **arbitrary low valuations $v_p \in \{1, 2\}$** at $p = 2$, $p = 3$, and $p \ge 5$, together with order-$5$ local rates $G(5) = 0.11056$ on $X$ and $G_0(5) = 0.13092$ on $D$. Because every prime $p \ge 2$ of order $m \in \{1, 2, 3\}$ incurs a uniform excess loss of at most $\frac{4 - m}{8} \log p$ on Cover $X$ (and $v_2(BC) = 2$ incurs **zero** excess loss!), this replaces non-effective Faltings bounds, qualitative Alpöge $S$-unit finiteness, and $\mathrm{tow}_6$ effective `abc` bounds with a **small-degree explicit polynomial height bound** that immediately cracks a large swath of open Generalized Fermat Equations (GFEs) catalogued in Ratcliffe & Grechuk's 2025 survey (`arXiv:2412.11933v2`) and Grechuk's 2024 monograph (*Polynomial Diophantine Equations*, [77]):

| Result | Equation / Family | Range of Exponents & Coefficients | Complete Solution Set | Certified Bound & Verification |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 0** | $T_1 + T_2 + T_3 = 0$ primitive ($S$-almost $4$- or $5$-full) | All $p, q, r \ge 4$ (resp. $\ge 5$), any finite prime set $S$ | $M < 2^{35.65} Q_4^{5.218}$ (resp. $2^{31.37} \prod_{p \in S} p^{13.774}$) | 50-digit analytical proof |
| **Theorem 1** | $\pm 2^m x^p \pm y^q \pm z^r = 0$ ($S = \{2\}$) | All $m \ge 0$, all $p, q, r \ge 4$ | **Only** $1^p + 1^q = 2 \cdot 1^r$ | $M < 2^{51.30}$; Python 21.7 s |
| **Theorem 2** | $x^3 + y^3 = 2^m z^k$ | All $m \ge 0$, all $k \ge 3$ ($z > 0$, coprime nonzero) | **Only** $(1, 1, 1, 1)$ | $M < 2^{69.81}, p \le 47$; 147,473 pairs in 1.75 s |
| **Theorem 3** | $\pm 3^b x^p \pm y^q \pm z^r = 0$ ($S = \{3\}$) | All $b \ge 0$, all $p, q, r \ge 4$ | **None** ($\emptyset$) | $M < 2^{60.46}$; C (`-O3`) 8.0 s |
| **Theorem 4** | $S$-unit GFE for $S \in \{\{2, 3\}, \{5\}, \{7\}\}$ | All $p, q, r \ge 5$, arbitrary $S$-unit coefficients | $S = \{2,3\}$: only $1+1=2$, $2+1=3$, $3+1=4$, $8+1=9$; $S = \{5\}, \{7\}$: **None** | $M < 2^{66.97}, 2^{63.35}, 2^{70.03}$; C 58.8 s total |
| **Theorem 5** | $\pm 2^m x^p \pm y^q \pm z^3 = 0$ (one cube, $S = \{2\}$) | **(a)** all $m \ge 2$, $p, q \ge 4$; **(b)** $m = 1$, $\max(p,q) \ge 5$, $\min(p,q) \ge 4$ | **(a)** **None**; **(b)** **Only** $1^p + 1^q = 2 \cdot 1^3$ | **(a)** $M < 2^{60.44}$ (C 10.0 s); **(b)** $M < 2^{79.07}$ (OpenMP C 253.2 s) |
| **Theorem 6** | **$2x^5 + 3y^5 = 5z^5$** (MathOverflow #481127 / Left to Solve `mo-481127`, difficulty 85/100) | Smallest open $(a, b, c)$ in $ax^5 + by^5 = cz^5$ for full solution classification (all 3 genus-2 Jacobians have rank $\ge 2$) | **Only** $\pm(1, 1, 1)$ *(plus Remark 6.1: independent 0.04 s ATG reproof of $4x^5+4y^5=11z^5$, already solved modularly by Grechuk–Go–Eisenberg Nov 2026)* | $M < 2^{95.355}$; OpenMP C 30.4 s + independent C++ UBSan verification |
| **Theorem 7** | Signed Rational Catalan $\pm u U^P \pm V^Q = 1$ ($U, V \in \mathbb{Q}^\times$) | $u = 2^m, 3^b$ ($P, Q \ge 4$); $u = 2^a 3^b, 5^c, 7^c$ ($P, Q \ge 5$) | Only $2 - 1 = 1$ (when $v_2 \equiv 1 \pmod P$, $v_3 \equiv 0 \pmod P$); **None** for $\{3\}, \{5\}, \{7\}$ | Direct denominator clearing from Thms 1, 3, 4 |

---

## 1. Preliminaries from `beal_atg.pdf`

We use the exact notation of `beal_atg.pdf` Sections 3–7:
- Base ring $\mathbb{Z}$ or $\mathbb{E} = \mathbb{Z}[\zeta]$ ($\zeta = e^{2\pi i/3}$, $\rho = \zeta - \zeta^2 = \sqrt{-3}$).
- Primitive sum $A = B + C$, normalized magnitudes $(a, b, c) = (|A|, |B|, |C|)/M$, $M = \max(|A|, |B|, |C|)$, $H = \log M$.
- **Cover $D$** (degree $6$): $r^2 = -B/C$, $U^3 = \frac{1+r}{1-r}$. Profile $a_D = 2 \cdot \mathbf{1}_{[1,2)} + \mathbf{1}_{[2,5)}$, $R_D = 13/10$, archimedean + scalar constant $\Phi_D < f_D = -0.256040$.
- **Cover $X$** (degree $12$): $t^4 = -B/C$, $r = i\frac{1+t}{1-t}$, $U^3 = r$. Profile $a_X = 2 \cdot \mathbf{1}_{[1,4)}$, $R_X = 3/2$, archimedean + scalar constant $\Phi_X < f_X = -0.31891$.
- **Projective map & flags** (`beal_atg.pdf` Eq. (3.2)): $L(U) = (1 - U, \zeta - \zeta^2 U)$, $P_U = [L(U)]$, short flags $\omega \in \{1, \zeta, \zeta^2\}$ of height $S_0 = \frac{1}{2}\log(2/\sqrt{3})$, long flags $\omega \in \{-1, -\zeta, -\zeta^2\}$ of height $S_1 = S_0 + \frac{1}{2}\log 3$.
- **Height reduction** (`beal_atg.pdf` Section 3.3, Lemma 3.2): $\delta_v = b_2/3$ for $v \mid 2$, where $b_2 = \min\{v(1+z), v(1-z)\} - \min\{0, v(z)\}$ ($z = r$ on $D$, $z = t$ on $X$); $\delta_v = e(U) = \min\{1/2, v(1-U)\}$ (if $v(U) \ge 0$, else $0$) for $v \mid 3$; $\delta_v = 0$ for $v \mid p > 3$.
- **Spectral height inequality** (`beal_atg.pdf` Eqs. (4.3)–(4.6), formalized in Lean 4 as `OAI.NumberTheory.Beal.Spectral.inequality`): assigning a local target $\gamma_v$ and local loss upper bound $\lambda_v \ge \gamma_v - (\overline{g_v} + \overline{\delta_v})$ at each finite place $v \mid p$ yields
  $$\sum_p \langle \gamma_v \rangle_p \log p \;<\; \frac{H}{3m} + \frac{1}{4}\log 3 + R(a, b, c) + f + \sum_p \langle \lambda_v \rangle_p \log p, \tag{1.1}$$
  where $(m, R, f) = (2, R_D, f_D)$ on $D$ and $(4, R_X^*, f_X)$ on $X$. Over $\mathbb{Z}$, Lemma 7.2 gives $R_X^* < 0.368$ (for $a_T = 1$), $R_X^* < 0.3652$ (for $a_T < 1$), and $R_D < 0.313$ (for $a \le 1/2$). Over $\mathbb{E}$ with $a_T = 1$, Section 7.1 gives $R_X^*(1, b, c) \le R_X^*(1, 1, 1) < 0.4008$.
- **First-order $A_{\mathrm{inf}}$ rules** (`beal_atg.pdf` Lemma 4.1):
  1. *(Polynomial rule — holds for ALL integral algebraic arguments, tame OR wildly ramified!)* For $Q \in \mathbb{Z}_p[X_1, \dots, X_n]$ and integral $t_i \in \mathcal{O}_{\mathbb{C}_p}$ with $Q(t) = 0$, $\sum_i Q_{X_i}(t)\, \partial t_i \in \mathcal{O}_{\mathbb{C}_p}$.
  2. *(Unramified integrality & $p$-power rule)* For unramified integers $a$, $\partial a \in \mathcal{O}_{\mathbb{C}_p}$; for an unramified unit $a$ and $m \in \mathbb{Z}$, $\partial\log(p^m a) \equiv m/p \pmod{\mathcal{O}_{\mathbb{C}_p}}$.
  3. *(Zero-weight lower bounds, Lemma 5.2)* In an integral chart with $v(\partial s) \ge -\ell$ ($\ell \ge 0$), taking $c = w = 0$:
     $$O_{X,2}(\ell) = \min\!\left(0,\, \frac{1}{3} - \frac{\ell}{2}\right), \qquad O_{X,3}(\ell) = -\frac{5\ell}{18} + \min\!\left(0,\, \frac{1 - 2\ell}{9}\right) = \frac{1}{9} - \frac{\ell}{2} \;\;(\ell \ge \tfrac{1}{2}), \qquad O_{X,p}(\ell) = -\frac{\ell}{2} \;\;(p > 3).$$
- **Corollary 7.3 of `beal_atg.pdf`** (used directly as a black-box theorem): *In every primitive sum of $3$-full rational integers, at least two terms each have a prime divisor $p \ge 5$ of order exactly three. In particular, no primitive sum in $\mathbb{Z}$ has three $4$-full terms.*

---

## 2. New Local Lemmas at Low Valuations $m \in \{1, 2\}$ and Order-5 Rates

### Lemma A (Cover $X$ at $p = 2$, $m \in \{1, 2\}$, over $\mathbb{Z}$ or $\mathbb{E}$)

Let $A = B + C$ be primitive over $\mathbb{Z}$ or $\mathbb{E}$, let $v \mid 2$, and set target $\gamma_v = G\, v(A)$ for any rate $G \in [0, T_X]$ (we use $G \in \{G(3), G(4), G(5)\}$). Then the local loss $\lambda_v$ on Cover $X$ satisfies:

| Case | Valuation at $v \mid 2$ | Height reduction $b_2$ | Chart bound $\ell$ | Loss upper bound $\lambda_v$ |
| :--- | :--- | :--- | :--- | :--- |
| **(A1)** | $v(A) = 0,\ v(BC) = 1$ | $0$ | $7/4$ | $\lambda_v \le \mathbf{13/24}$ |
| **(A2)** | $v(A) = 0,\ v(BC) = 2$ | $0$ | $1$ | $\lambda_v \le \mathbf{1/6}$ |
| **(A3)** | $v(A) = 1$ | $1/4$ | $3/2$ | $\lambda_v \le \mathbf{G + 1/3}$ |
| **(A4)** | $v(A) = 2$ | $1/2$ | $1$ | $\lambda_v \le \mathbf{2G}$ |

*Proof.* The base field ($\mathbb{Q}_2$ or $\mathbb{Q}_2(\zeta)$) is unramified at $2$. By Lemma 4.1, $i^2 + 1 = 0$ gives $2i\,\partial i \in \mathcal{O}_{\mathbb{C}_2}$, so $v(\partial i) \ge -1$. Whenever $U$ is a unit and $v(\partial r) \ge -\ell$ ($\ell \ge 0$), $Q(U, r) = U^3 - r = 0$ gives $3U^2\partial U - \partial r \in \mathcal{O}_{\mathbb{C}_2}$; since $3U^2$ is a $2$-adic unit, $v(\partial U) \ge -\ell$, which passes to $v(\partial s) \ge -\ell$ in an integral chart via Eq. (3.2) (determinant $\rho$ is a $2$-adic unit).

- **Cases (A1) & (A2) ($v(A) = 0$, $m = v(BC) \in \{1, 2\}$):** Put $T = t$ if $2 \mid B$ and $T = 1/t$ if $2 \mid C$, so $T^4 = 2^m a$ with $a$ an unramified $2$-adic unit, $v(T) = m/4 > 0$, $1 \pm T$ are units, and $b_2 = 0$.
  By Lemma 4.1, $\partial\log(T^4) \equiv m/2 \pmod{\mathcal{O}_{\mathbb{C}_2}}$.
  - If $m = 1$: $v(\partial\log(T^4)) = -1$. With compatible brackets, $4\partial\log T = \partial\log(T^4)$ gives $v(\partial\log T) = -3$, hence $v(\partial T) = 1/4 - 3 = -11/4$.
  - If $m = 2$: **$m/2 = 1 \in \mathcal{O}_{\mathbb{C}_2}$**, so $v(\partial\log(T^4)) \ge 0$! (Equivalently, $T^2 = 2 u_0$ with $u_0^2 = a \implies v(\partial u_0) \ge -1$, and $Q(T, u_0) = T^2 - 2u_0 = 0 \implies 2T\partial T - 2\partial u_0 \in \mathcal{O}_{\mathbb{C}_2} \implies v(\partial T) \ge -3/2$.) Thus $v(\partial\log T) \ge -2$ and $v(\partial T) \ge 1/2 - 2 = -3/2$.

  Now apply the polynomial rule of Lemma 4.1 to $Q(r, i, T) = r(1 - T) \mp i(1 + T) = 0$ (all three arguments integral):
  $$(1 - T)\partial r \mp \frac{2i}{1 - T}\partial T \mp (1 + T)\partial i \in \mathcal{O}_{\mathbb{C}_2}.$$
  Since $v(2i/(1-T)) = 1$ and $v(\partial i) \ge -1$, we obtain $v(\partial r) \ge \min\{0, -1, 1 + v(\partial T)\}$, which is $-7/4$ for $m = 1$ and $-1$ for $m = 2$. By Lemma 5.2, $g_v \ge O_{X,2}(\ell) = 1/3 - \ell/2$, giving $\lambda_v = 0 - g_v \le 13/24$ ($m = 1$) and $\lambda_v \le 1/6$ ($m = 2$).

- **Case (A3) ($v(A) = 1$):** Here $B, C$ are units and $u := -A/C = 2a$ lies in the unramified base field with $v(u) = 1$, so $\partial u \in \mathcal{O}_{\mathbb{C}_2}$. Writing $t = 1 + \pi$ in $t^4 = 1 + u$ gives $\pi^4 + 4\pi^3 + 6\pi^2 + 4\pi = u$, whose Newton polygon has a single segment from $(0, 1)$ to $(4, 0)$ of slope $-1/4$. Hence $v(1 - t) = 1/4$ and $v(1 + t) = v(2 - (1 - t)) = 1/4$ for all four roots $t$. Thus $b_2 = 1/4$ and $r = i(1 + t)/(1 - t)$ is a unit ($v(r) = 0$) at every mark of the fibre.
  Applying the polynomial rule to $Q_1(t, u) = t^4 - 1 - u = 0$ gives $4t^3\partial t - \partial u \in \mathcal{O}_{\mathbb{C}_2}$, hence $v(\partial t) \ge -2$. Applying the polynomial rule to $Q_2(r, i, t) = r(1 - t) - i(1 + t) = 0$ (all arguments integral!) gives
  $$(1 - t)\partial r - (1 + t)\partial i - \frac{2i}{1 - t}\partial t \in \mathcal{O}_{\mathbb{C}_2}.$$
  Since $v((1+t)\partial i) \ge 1/4 - 1 = -3/4$ and $v(\frac{2i}{1-t}\partial t) \ge (1 - 1/4) - 2 = -5/4$, we get $v((1 - t)\partial r) \ge -5/4$, hence $v(\partial r) \ge -5/4 - 1/4 = -3/2$. Thus $\ell = 3/2$ gives $g_v \ge O_{X,2}(3/2) = 1/3 - 3/4 = -5/12$. Adding the height reduction $\delta_v = b_2/3 = 1/12$ gives $g_v + b_2/3 \ge -1/3$, so $\lambda_v \le G \cdot 1 - (-1/3) = G + 1/3$.

- **Case (A4) ($v(A) = 2$):** Here $-A/C = 4a$ with $a$ an unramified $2$-adic unit. The quadratic $z^2 + z = a$ is separable mod $2$ (derivative $1$), so by Hensel's lemma its two roots $z_0, z_1 = -1 - z_0$ are units in an **unramified** extension of $\mathbb{Q}_2$. Since $(1 + 2z_0)^2 = (1 + 2z_1)^2 = 1 + 4a = t^4$ and $1 + 2z_1 = -(1 + 2z_0)$, all four roots $t$ satisfy $t^2 = 1 + 2z$ for $z \in \{z_0, z_1\}$.
  Put $\pi = t - 1$; then $\pi^2 + 2\pi = 2z$ (valuation $1$), forcing $v(\pi) = 1/2$. Hence $v(1 - t) = 1/2$, $v(1 + t) = v(2 + \pi) = 1/2$, $b_2 = 1/2$, and $r$ is a unit at all 12 marks. Since $z$ is unramified ($\partial z \in \mathcal{O}_{\mathbb{C}_2}$), applying Lemma 4.1 to $Q_1(t, z) = t^2 - 1 - 2z = 0$ gives $2t\partial t - 2\partial z \in \mathcal{O}_{\mathbb{C}_2}$, hence **$v(\partial t) \ge -1$**. Now $Q_2(r, i, t) = r(1 - t) - i(1 + t) = 0$ gives
  $$v((1 - t)\partial r) \ge \min\!\big\{0,\ \tfrac{1}{2} - 1,\ (1 - \tfrac{1}{2}) - 1\big\} = -\frac{1}{2} \implies v(\partial r) \ge -1.$$
  Thus $\ell = 1$ gives $g_v \ge O_{X,2}(1) = -1/6$, and adding $\delta_v = b_2/3 = +1/6$ yields $g_v + b_2/3 \ge 0$, hence $\lambda_v \le 2G$. $\square$

---

### Lemma B (Cover $X$ at $p = 3$, $m \in \{1, 2\}$, over $\mathbb{Z}$)

Let $A = B + C$ be primitive over $\mathbb{Z}$, let $v \mid 3$, and set $\gamma_v = G\, v(A)$. On Cover $X$:

| Case | Valuation at $v \mid 3$ | Loss upper bound $\lambda_v$ |
| :--- | :--- | :--- |
| **(B1)** | $v(A) = 0,\ v(BC) = 1$ | $\lambda_v \le \mathbf{37/72}$ |
| **(B2)** | $v(A) = 0,\ v(BC) = 2$ | $\lambda_v \le \mathbf{7/18}$ |
| **(B3)** | $v(A) = 1$ | $\lambda_v \le \mathbf{G + 11/36}$ |
| **(B4)** | $v(A) = 2$ | $\lambda_v \le \mathbf{2G + 1/16}$ |

*Proof.* Recall from `beal_atg.pdf` Eq. (6.2) that whenever $U_0 \in \{U, 1/U\}$ is integral and does not reduce to $1$, $e(U) = 0$ and $v(\partial U_0) \ge d_0 \implies v(\partial s) \ge \min(-1/2, d_0 + 1/2)$.

- **Cases (B1) & (B2) ($v(A) = 0$, $m = v(BC) \in \{1, 2\}$):** Put $T = t$ or $1/t$ with $v(T) = m/4$. Since $3 \nmid 4$ and $i$ is unramified at $3$, $T$ lies in a tame extension of $\mathbb{Q}_3(i)$ of ramification index dividing $4$. By Lemma 4.1, $v(\partial T) \ge m/4 - 1$. In $U^3(1 - T) = \pm i(1 + T)$, $1 - T$ and $U^3 \pm i$ are $3$-adic units and $U \equiv \pm i \not\equiv 1 \pmod{\mathfrak{m}}$, so $3U^2(1-T)\partial U - (U^3 \pm i)\partial T \mp (1+T)\partial i \in \mathcal{O}_{\mathbb{C}_3}$ gives $v(\partial U) \ge m/4 - 2$. By Eq. (6.2), $\ell = 3/2 - m/4$, giving $\ell = 5/4$ ($m = 1$) and $\ell = 1$ ($m = 2$). Lemma 5.2 yields $\lambda_v \le -O_{X,3}(\ell) = \ell/2 - 1/9$, i.e. $37/72$ ($m = 1$) and $7/18$ ($m = 2$).

- **Case (B3) ($v(A) = 1$):** Since $t^4 = 1 - A/C \equiv 1 \pmod 3$ and $4 \in \mathbb{Z}_3^\times$, Hensel's lemma lifts the four simple roots $1, -1, i, -i$ in the unramified extension $\mathbb{Q}_3(i)$, each accounting for $1/4$ of the fibre.
  1. *Half 1 ($t \equiv \pm 1$, 2 quarters):* By `beal_atg.pdf` Section 6.3 ("Zero-weight tests on both covers", p. 29), $U_0 \equiv 0$, $e(U) = 0$, and $v(\partial s) \ge -\max(1/2, 3/2 - 1/3) = -7/6$, so $g_v + e \ge O_{X,3}(7/6) = 1/9 - 7/12 = -17/36$.
  2. *Quarter $j = 1$ ($t \equiv +i$):* Here $U^3 = -1 + q_1$ with $q_1 \in \mathbb{Z}_3[i]$ unramified of valuation $1$. Writing $-U = 1 + \pi$ gives $\pi^3 + 3\pi^2 + 3\pi = -q_1$, so $v(U + 1) = 1/3$. Thus $U \equiv -1 \not\equiv 1$ ($e(U) = 0$). Applying Lemma 4.1 to $U^3 + 1 - q_1 = 0$ (with $\partial q_1 \in \mathcal{O}_{\mathbb{C}_3}$) gives $3U^2\partial U \in \mathcal{O}_{\mathbb{C}_3}$, hence $v(\partial U) \ge -1$. Eq. (6.2) gives $v(\partial s) \ge \min(-1/2, -1 + 1/2) = -1/2$, so $g_v + e \ge O_{X,3}(1/2) = -5/36$.
  3. *Quarter $j = 0$ ($t \equiv -i$):* Here $U^3 = 1 + q_0$ with $q_0 \in \mathbb{Z}_3[i]$ unramified of valuation $1$, so $v(U - 1) = 1/3$ and $v(\partial U) \ge -1$. By the definition of $e(U)$ (`beal_atg.pdf` p. 10), **$e(U) = \min(1/2, v(1 - U)) = 1/3$**. In $L(U) = (1 - U, \zeta^2(1 - U) + \rho)$, dividing by $1 - U$ (of minimum valuation $1/3$) gives the integral chart coordinate $s = \zeta^2 + s_0$ where $s_0 = \rho/(1 - U)$ has $v(s_0) = 1/2 - 1/3 = 1/6 > 0$. Applying the polynomial rule of Lemma 4.1 to $Q(s_0, U, \rho) = s_0(1 - U) - \rho = 0$ (all integral, $v(\partial\rho) \ge -1/2$):
     $$(1 - U)\partial s_0 - s_0\partial U - \partial\rho \in \mathcal{O}_{\mathbb{C}_3} \implies v((1 - U)\partial s_0) \ge \min(0, \tfrac{1}{6} - 1, -\tfrac{1}{2}) = -\frac{5}{6},$$
     hence $v(\partial s_0) \ge -5/6 - 1/3 = -7/6$ and $v(\partial s) \ge -7/6$. Thus $g_v + e(U) \ge O_{X,3}(7/6) + 1/3 = -17/36 + 12/36 = -5/36$.

  Averaging all four quarters: $\overline{g_v} + \overline{e} \ge \frac{1}{4}(-17/36 - 17/36 - 5/36 - 5/36) = -11/36$, hence $\lambda_v \le G + 11/36$.

- **Case (B4) ($v(A) = 2$):**
  1. *Half 1 ($t \equiv \pm 1$):* By Section 6.3 (p. 29), $\ell = 3/2 - 2/3 = 5/6$, giving $g_v + e \ge O_{X,3}(5/6) = 1/9 - 5/12 = -11/36$.
  2. *Half 2 ($t \equiv \pm i$):* Since $b = m = 2 \ge 3/2$ and $q_j \in \mathbb{Q}_3(i) \subset \mathbb{Q}_3(i, \rho)$ (tame ramification index $h = 2$), Lemma 6.3 applies directly! For $j = 0$: $c = 1/2, d = -1/2, e = 1/2$; Lemma 5.2 at zero weight gives $g_v + e \ge O_{X,3}(1/2) + 1/2 = -5/36 + 18/36 = +13/36$. For $j = 1$: $c = 3/2, d = +1/2 \ge 0, e = 0$, giving $g_v + e \ge 0$.

  Averaging all four quarters: $\overline{g_v} + \overline{e} \ge \frac{1}{4}(-11/36 - 11/36 + 13/36 + 0) = -1/16$, hence $\lambda_v \le 2G + 1/16$. $\square$

---

### Lemma C (Order-5 Rates & Cover $D$ at $p = 2, 3$ for $m \in \{1, 2\}$)

1. **Order-5 rates on $X$ and $D$:** Evaluating Eqs. (5.3) and (5.2) of `beal_atg.pdf` at rational weights certifies (to 50 digits):
   - On Cover $X$ ($c = 5, d = 4$, $w_0 = 59/25 = 2.36$, $w_1 = 9/5 = 1.80$): $\frac{g_{X,0} + g_{X,1}}{20} = 0.110562138\dots > \mathbf{G(5) := 0.11056}$, with $\Delta_5 := G(5) - 1/12 = 0.02722666\dots < T_X - 1/12$. Moreover, replacing $G(4)$ by $G(5)$ preserves Lemma 6.2 at $v_2(A) \ge 3$ (since $3G(5) - 1/6 = 0.16501 < 1/6$ and $T_X > G(5)$) and Lemma 6.5 at $v_3(A) \ge 5$ (since $5G(5) + 5/72 - 1/8 - 0.5115/4 - 2T_X = 0.136834 < 5/36$), while at $v_3(A) \in \{3, 4\}$ the loss stays below $0.14825 < 37/72$.
   - On Cover $D$ ($c = 5/2, d = 3/2$, $w_0 = 21/20 = 1.05$): $g_{D,0}/5 = 0.130924703\dots > \mathbf{G_0(5) := 0.13092} < T_0/2 = 0.146746$ *(the same Cover $D$ order-$5$ rate $0.13092$ was independently noted by Gauss-K, Dec 16, 2026)*. At $p = 3$, when $v_3(B) \ge 5$ with target $m G_0(5)$, Lemma 6.4 plus Lemma 5.1 gives $g_v + e \ge 1/2 - 7/78 + (m - 4)T_0/2$, hence worst-case loss at $m = 5$:
     $$\lambda_{3,D} \le 5 G_0(5) - \left(\frac{1}{2} - \frac{7}{78} + \frac{T_0}{2}\right) = 0.097598 < \mathbf{0.09760}.$$

2. **Cover $D$ at $p = 2$, $m \in \{1, 2\}$ (over $\mathbb{Z}$):**
   - **$v_2(A) = 1$:** $r^2 = 1 + u$ ($v(u) = 1$) gives $v(1 \pm r) = 1/2$, $b_2 = 1/2$, $v(\partial r) \ge -1$. Then $U^3(1 - r) = 1 + r$ ($U$ a unit, $U^3 + 1 = 2/(1-r)$ of val $1/2$) gives $v(\partial U) \ge -1$, so $\ell = 1$. By Lemma 5.2 + Eq. (4.15) on $[1, 5/4)$, $g_v \ge -5/26 + 1/26 = -2/13$, hence $g_v + b_2/3 \ge -2/13 + 1/6 = \mathbf{+1/78}$ (a positive saving!).
   - **$v_2(A) = 2$:** $r^2 = 1 + 4a \implies r = 1 + 2z$ with $z^2 + z = a$ separable mod $2$, so $z$ and $1 + z$ are unramified units; $b_2 = 1$, $U$ lies in a tame field of ramification index dividing $3$, and the proof of Lemma 6.1 (p. 26) gives $g_v + b_2/3 \ge \mathbf{4/13}$ identically!
   - **$v_2(B) = 1$ or $v_2(C) = 1$:** Lemma 6.1 (p. 26) gives $b_2 = 0$, $c = 3/2, d = -1/2$. Exact analytical integration of $I(w) = \int_1^2 J_2(wu; \frac{3}{2}, -\frac{1}{2})\frac{du}{u^2} + \frac{1}{4}\int_1^{5/4} I_1(4wu; \frac{3}{2})\frac{du}{u^2}$ gives:
     - $j = 0$ ($2 \mid B$, $w = 11/25$): $g_v \ge \mathbf{0.108786}$;
     - $j = 1$ ($2 \mid C$, $w = 0$): $g_v \ge \mathbf{0}$.
   - **$v_2(B) = 2$ or $v_2(C) = 2$:** Since $z^2 = 4a$ ($a \in \mathbb{Z}_2^\times$), Lemma 4.1 gives $\partial\log(z^2) \equiv 2/2 = 1 \equiv 0 \pmod{\mathcal{O}_{\mathbb{C}_2}}$, so $v(\partial\log z) \ge -1$, $v(\partial z) \ge 0$, and $v(\partial\log(U^3 - \epsilon)) \ge -1$! Thus Eq. (6.1) sharpens $(c, d)$ from $(2, 0)$ to **$(c, d) = (2, 1)$**! Exact analytical integration gives:
     - $j = 0$ ($2 \mid B$, $w = 22/25$): $g_v \ge \mathbf{0.563726}$ (saving $\ge 0.3197$ against $2 G_0(4)$!);
     - $j = 1$ ($2 \mid C$, $w = 0$): $g_v \ge \mathbf{5/13} = 0.384615\dots$ (saving $\ge 0.2823$ against $2 G_1(4)$!). $\square$

---

### Lemma D (Cover $X$ at $p \ge 5$, $m \in \{1, 2, 3\}$)

For any prime $p \ge 5$ and any $m \in \{1, 2, 3\}$ with rate $G \in \{G(4), G(5)\}$, the local loss on Cover $X$ satisfies $\lambda_p \le \frac{4 - m}{8}$, both when $v_p(BC) = m$ and when $v_p(A) = m$.

*Proof.*
- If $v_p(BC) = m \in \{1, 2, 3\}$: Lemma 5.3 (p. 24) already gives $v(\partial U) \ge m/4 - 1$, so $\ell = 1 - m/4$ and $\lambda_p \le -O_{X,p}(\ell) = \frac{4 - m}{8}$.
- If $v_p(A) = m \in \{1, 2, 3\}$: on Half 1 ($t \equiv \pm 1$), $v(U_0^3) = m \implies v(\partial U_0) \ge m/3 - 1$, giving $g_v \ge -(3 - m)/6$. On Half 2 ($t \equiv \pm i$), $(c, d) = (m, m - 1)$:
  - $m = 1$: $(c, d) = (1, 0)$ gives $g_v \ge 0$ at $w = 0$, so $\overline{g_v} \ge -1/6$ and $\lambda_p \le G + 1/6 \le 0.2773 < 3/8$.
  - $m = 2$: Eq. (5.3) with $(c, d) = (2, 1)$ at $w_0 = 21/25 = 0.84$ and $w_1 = 27/50 = 0.54$ gives $g_{X,0} = 0.4472316\dots > 0.44723$ and $g_{X,1} = 0.1915187\dots > 0.19151$, hence $\overline{g_v} \ge -\frac{1}{12} + \frac{0.44723 + 0.19151}{4} > 0.07635$ and $\lambda_p \le 2G - 0.07635 < 0.1448 < 1/4$.
  - $m = 3$: Lemma 5.3 gives $\overline{g_v} \ge 3 G(3)$, so $\lambda_p \le 3(G - G(3)) \le 0.0315 < 1/8$. $\square$

---

## 3. Theorem 0: Explicit Polynomial Effective Height Bound

**Theorem 0.** *Let $T_1 + T_2 + T_3 = 0$ be a primitive sum of nonzero integers, $M = \max(|T_1|, |T_2|, |T_3|)$, and define its $4$-full defect*
$$Q_4(T_1 T_2 T_3) := \prod_{\substack{p \text{ prime} \\ 1 \le v_p(T_1 T_2 T_3) \le 3}} p^{\,4 - v_p(T_1 T_2 T_3)}.$$
1. *Unconditionally,*
   $$M \;<\; 2^{35.65} \cdot Q_4(T_1 T_2 T_3)^{5.218}.$$
   *In particular, for any finite set of primes $S$ and any primitive solution to $u_1 x^p + u_2 y^q = u_3 z^r$ with $u_i$ $S$-units and $p, q, r \ge 4$,*
   $$\max(|u_1 x^p|, |u_2 y^q|, |u_3 z^r|) \;<\; 2^{35.65} \cdot \Big(\prod_{p \in S} p\Big)^{15.654}.$$
2. *If every prime $p \notin S$ dividing $T_1 T_2 T_3$ satisfies $v_p(T_1 T_2 T_3) \ge 5$ (for instance $u_1 x^p + u_2 y^q = u_3 z^r$ with $p, q, r \ge 5$), then*
   $$M \;<\; 2^{31.37} \cdot \Big(\prod_{p \in S} p\Big)^{13.774},$$
   *and if no prime has $v_p(T_1 T_2 T_3) = 4$, then $M < 2^{31.37} \cdot Q_4(T_1 T_2 T_3)^{4.592}$.*

*Proof.* Put $A = \pm T_{\max}$ ($|A| = M$, $a_T = 1$) in Eq. (1.1) on Cover $X$ with target $\gamma_v = G(k) v(A)$ ($k = 4$ or $5$). By Lemma 7.2, $R_X^*(1, b, c) < 0.368$. Comparing Lemmas A, B, D, 6.2, and 6.5 against the baseline losses $\lambda_2^{(0)} = 1/6$, $\lambda_3^{(0)} = 5/36$, $\lambda_p^{(0)} = 0$ ($p \ge 5$):
- At $p = 2$: $\lambda_2 - 1/6$ is $\le 13/24 - 1/6 = 3/8$ ($v_2 = 1$), $\le 2G(k) - 1/6 < 2/8$ ($v_2 = 2$), $\le 7/24 - 1/6 = 1/8$ ($v_2 = 3$), and $\le 0$ ($v_2 \ge 4$).
- At $p = 3$: $\lambda_3 - 5/36$ is $\le 37/72 - 5/36 = 3/8$ ($v_3 = 1$), $\le 7/18 - 5/36 = 2/8$ ($v_3 = 2$), $\le 0$ for $k = 4$ and $< 0.0094 < 1/8$ for $k = 5$ ($v_3 = 3$), $\le 0$ for $k = 4$ and $< 0.0037 < 3/8$ for $k = 5$ ($v_3 = 4$, by Lemma C(1)), and $\le 0$ for $v_3 \ge k$.
- At $p \ge 5$: $\lambda_p \le (4 - m)/8$ for $m \in \{1, 2, 3\}$ by Lemma D, and $\le 0$ for $v_p \ge k$ (with $v_p = 4$ contributing at most $4(G(5) - G(4)) < 0.0131 < 3/8$ for $k = 5$).

Thus $\Delta_k H < B_0 + \frac{1}{8}\log Q_4$ (plus at most $\frac{3}{8}\sum_{p \in S}\log p$ in the general $S$-unit form), where $B_0 = 0.368 + (\frac{1}{4} + \frac{5}{36})\log 3 - 0.31891 + \frac{1}{6}\log 2 = 0.5918527\dots$. Dividing by $\Delta_4 = 0.10729 - 1/12$ gives $B_0/\Delta_4 = 24.7051 < 35.65\log 2$ and $\frac{1}{8\Delta_4} = 5.21775 < 5.218$ ($3/(8\Delta_4) = 15.6533 < 15.654$). Dividing by $\Delta_5 = 0.11056 - 1/12$ gives $B_0/\Delta_5 = 21.7380 < 31.37\log 2$ and $\frac{1}{8\Delta_5} = 4.59109 < 4.592$ ($3/(8\Delta_5) = 13.7733 < 13.774$). $\square$

---

## 4. Complete Resolutions of Open Generalized Fermat–Beal Families

### Theorem 1 ($S = \{2\}$, all $p, q, r \ge 4$)

*For every integer $m \ge 0$ and all integers $p, q, r \ge 4$, the only solution in pairwise coprime positive integers $(x, y, z)$ to $\pm 2^m x^p \pm y^q \pm z^r = 0$ is $1^p + 1^q = 2^1 \cdot 1^r$.*

*Proof.*
1. If $m = 0$, this is Beal's conjecture (`beal_atg.pdf` Theorem 1.1).
2. If $m \ge 3$ or $2 \mid x$, then $v_2(2^m x^p) \ge 3$, so all three terms are $3$-full and no prime $p' \ge 5$ has order $3$ in any term, contradicting `beal_atg.pdf` Corollary 7.3.
3. Thus $m \in \{1, 2\}$ and $2 \nmid x$. By primitivity, $2 \nmid y$ and $2 \nmid z$ (otherwise $2^4 \mid y^q$ and $2 \mid z \implies 2^4 \mid 2^m x^p \implies 2 \mid x$). Measuring the largest term on Cover $X$ with Lemma A gives worst-case ($v_2(BC) = 1$, $\lambda_2 \le 13/24$):
   $$H < \frac{0.368 + (\frac{1}{4} + \frac{5}{36})\log 3 - 0.31891 + \frac{13}{24}\log 2}{0.10729 - 1/12} = 35.5551\dots \implies M < 2^{51.296} < 2^{52}.$$
4. In every sign choice, $2^m x^p = |y^q \pm z^r|$ with $y^q, z^r \le M < 2^{52}$ odd $\ge 4$-th powers. Exhaustive search over all $5{,}095$ distinct odd $\ge 4$-th powers $\le 2^{52}$ returns solely $1 + 1 = 2^1 \cdot 1$. $\square$

---

### Theorem 2 ($x^3 + y^3 = 2^m z^k$, all $m \ge 0$, all $k \ge 3$)

*For every integer $m \ge 0$ and every integer $k \ge 3$, the only solution in pairwise coprime nonzero integers $(x, y, z)$ with $z > 0$ to $x^3 + y^3 = 2^m z^k$ is $(x, y, z, m) = (1, 1, 1, 1)$.*

*Proof.* If $m = 0$, this is Beal's conjecture (`beal_atg.pdf` Theorem 1.1). Assume $m \ge 1$; by primitivity, $x, y$ are both odd. Every integer $k \ge 3$ is divisible by $3$, by $4$, or by an odd prime $p \ge 5$, so it suffices to solve $k \in \{3, 4\} \cup \{\text{primes } p \ge 5\}$.

- **Case $k = 3$:** Write $m = 3q + r$ ($r \in \{0, 1, 2\}$) and set $Z = 2^q z$. Then $x^3 + y^3 = 2^r Z^3$. For $r = 0$, Euler (1770, FLT $n = 3$) gives no nonzero solutions; for $r = 1$, Euler (1770) gives only $(x, y, Z) = (1, 1, 1)$ (hence $m = 1, z = 1$); for $r = 2$, Legendre (1798; also Selmer 1951) gives no nonzero solutions.
- **Case $k = 4$:** Write $m = 4q + r$ ($r \in \{0, 1, 2, 3\}$), $Z = 2^q z$, so $x^3 + y^3 = 2^r Z^4$.
  - $r = 0$: Bruin (2000, *Math. Comp.* 69, Thm. 1) proves $x^3 + y^3 = Z^4$ has no nonzero coprime solutions.
  - $r \in \{1, 2, 3\}$: Factor $(x + y)(x^2 - xy + y^2) = 2^r Z^4$ with $g = \gcd(x + y, x^2 - xy + y^2) \in \{1, 3\}$ and $x^2 - xy + y^2$ odd. Write $x - y = 2 w_1$ and use $4(x^2 - xy + y^2) - (x + y)^2 = 12 w_1^2$.
    - *Subcase $g = 1$ ($j = 0$):* $x + y = 2^r u^4$, $x^2 - xy + y^2 = v^4$ ($v$ odd), giving $v^4 - 2^{2r - 2} u^8 = 3 w_1^2$. Modulo $8$, $v^4 \equiv 1$ and $3 w_1^2 \in \{0, 3, 4\}$: for $r = 2$ the LHS lies in $\{1, 5\} \pmod 8$, and for $r = 3$ the LHS is $1 \pmod 8$ — **both impossible mod $8$!** For $r = 1$, $v^4 - u^8 = 3 w_1^2$ maps via $(X, Y) = (3v^2/u^4, 9v w_1/u^6)$ to the congruent-number elliptic curve $Y^2 = X^3 - 9X$ ($n = 3$ is not congruent, Fermat/Euler), whose only rational points are $\{\mathcal{O}, (0,0), (\pm 3, 0)\}$, forcing $w_1 = 0 \implies x = y = 1, Z = 1, m = 1$.
    - *Subcase $g = 3$ ($j = 1$):* $x + y = 27 \cdot 2^r u^4$, $x^2 - xy + y^2 = 3 v^4$, giving $v^4 - 243 \cdot 2^{2r - 2} u^8 = w_1^2$. Modulo $8$, $r = 1$ with $u$ odd gives $6 \pmod 8$ and $r = 2$ with $u$ odd gives $5 \pmod 8$ (neither a square), forcing $u$ even for $r \in \{1, 2\}$, so $v_2(x + y) \ge 5$ for $r \in \{1, 2\}$ and $v_2(x + y) \ge 3$ for $r = 3$. In $\mathbb{E} = \mathbb{Z}[\zeta]$, set $A = (x + y)/\rho$, $B = \zeta(x + \zeta y)/\rho$, $C = \zeta^2(x + \zeta^2 y)/\rho$; then $A + B + C = 0$ is primitive in $\mathbb{E}$, $\mathrm{ord}_\rho(A) = 5 + 8 v_3(u) \ge 5 \ge 4$, $v_2(B) = v_2(C) = 0$, and all primes above $p > 3$ have order $\ge 4$. By `beal_atg.pdf` Theorem 1.3 ($r = 1, 2$, where $v_2(A) \ge 5$) and Lemma 6.2 ($r = 3$, where $v_2(A) \ge 3$, $\lambda_2 \le 7/24$), $M = \max(|A|, |B|) < 2^{54.16}$ ($r = 1, 2$) and $M < 2^{59.375}$ ($r = 3$), bounding $u \le 5077, 4270, 8839$ respectively. (Moreover, for $r = 1, 3$, $(X, Y) = (v^2/(9u^4), v w_1/(27u^6))$ or $(v^2/(36u^4), v w_1/(216u^6))$ lies on $E_1: y^2 = x^3 - 3x$, which has rank $0$ by elementary $2$-isogeny descent mod $16$ and mod $9$; only $r = 2$ maps to the rank-$1$ curve $y^2 = x^3 - 12x$ and genuinely requires ATG.) Factoring $(v^2 - w_1)(v^2 + w_1) = 243 \cdot 2^{2r-2} u^8$ across all $u$ up to these bounds ($0.67\text{ s}$) yields **zero** solutions.
- **Case $k = p \ge 5$ prime:** In $\mathbb{E} = \mathbb{Z}[\zeta]$, let $j \in \{0, 1\}$ with $j = 1 \iff 3 \mid x + y$, and set $A_0 = (x + y)/\rho^j$, $B_0 = \zeta(x + \zeta y)/\rho^j$, $C_0 = \zeta^2(x + \zeta^2 y)/\rho^j$. Then $A_0 + B_0 + C_0 = 0$ is primitive in $\mathbb{E}$, every prime above $p' > 3$ has order divisible by $p \ge 5$, $v_\rho(A_0) \in \{0\} \cup [2p - 2, \infty)$ (hence $\ge 4$ when positive), $v_2(B_0) = v_2(C_0) = 0$, and $v_2(A_0) = m_{\mathrm{eff}} \ge m \ge 1$.
  Applying Eq. (1.1) on Cover $X$ over $\mathbb{E}$ ($R_X^*(1,1,1) < 0.4008$, $\lambda_3 \le 7/18$ by Lemma 6.5, and $\lambda_2 \le 13/24$ by Lemma A for all $m_{\mathrm{eff}} \ge 1$):
  $$H < \frac{0.4008 + (\frac{1}{4} + \frac{7}{18})\log 3 - 0.31891 + \frac{13}{24}\log 2}{0.10729 - 1/12} = 48.3889\dots \implies M < 2^{69.811} < 2^{70}.$$
  Since $\gcd(p, 3) = 1$, every unit of $\mathbb{E}$ is a $p$-th power, so $B_0 = \alpha^p$ for some $\alpha \in \mathbb{E}$ coprime to $6$. Because $2 \mid (x + y) \implies \alpha^p \equiv \overline{\alpha}^p \pmod{2\mathbb{E}}$ and $\gcd(p, |\mathbb{F}_4^\times|) = 1$, we get $\alpha \equiv \overline{\alpha} \pmod{2\mathbb{E}}$, hence $\alpha = u_e + v_e\rho$ with $u_e, v_e \in \mathbb{Z}$ of opposite parity, $\gcd(u_e, v_e) = 1$, and $3 \nmid u_e$. If $N(\alpha) = u_e^2 + 3v_e^2 = 1$, then $x^2 - xy + y^2 \in \{1, 3\}$, yielding solely $(1, 1, 1, 1)$. Otherwise $N(\alpha) \ge 7$, so $7^{p/2} \le |B_0| < 2^{69.81} \implies p \le 47$. Writing $(u_e + v_e\rho)^p = R + I\rho$:
  - For $j = 0$: $|x + y| = 2|R| = 2|u_e|\cdot |Q_0(u_e, v_e)|$ with $\gcd(u_e, Q_0) \mid p$ and $v_p(Q_0) = 1$ whenever $p \mid u_e$, forcing $|u_e| = 2^a (1 \text{ or } p^{p-1}) t^p$.
  - For $j = 1$: $|x + y| = 6|I| = 6|v_e|\cdot |Q_1(u_e, v_e)|$ with $\gcd(v_e, Q_1) \mid p$, $3 \nmid Q_1$, and $v_3(3|x + y|) \equiv 0 \pmod p$, forcing $|v_e| = 2^a 3^{p-2} (1 \text{ or } p^{p-1}) t^p$ (already empty for all $p \ge 11$).

  Exhaustive verification of all $147{,}473$ valid $(p, u_e, v_e)$ triples ($96{,}114$ for $j = 0$, $51{,}359$ for $j = 1$) across all primes $5 \le p \le 47$ ($1.75\text{ s}$) finds **zero** nontrivial solutions. $\square$

> [!NOTE]
> **Exact Obstruction for $x^3 + 2 y^3 = z^k$.** Theorem 2 solves the $x^3 + y^3 = 2^m z^k$ half of Ratcliffe–Grechuk's p. 7 conjecture ($abc = 2$, $\min(p,q,r) \ge 3$). The companion family $x^3 + 2 y^3 = z^k$ factors over the real cubic field $\mathbb{Q}(\sqrt[3]{2})$ (unit rank $1$), whose Galois closure $\mathbb{Q}(\sqrt[3]{2}, \zeta_3)$ has unit rank $2$: when $x \approx -\sqrt[3]{2} y$, the real conjugate $|x + \sqrt[3]{2} y|$ is tiny while the complex conjugates have size $\approx M_1$, making $\frac{1}{3}\log|z^k| \ll \log M_1$ and obstructing a uniform Cover $X$ height bound. Thus $x^3 + 2 y^3 = z^k$ remains genuinely open.

---

### Theorem 3 ($S = \{3\}$, all $p, q, r \ge 4$)

*For every integer $b \ge 0$ and all integers $p, q, r \ge 4$, the equation $\pm 3^b x^p \pm y^q \pm z^r = 0$ has no solutions in pairwise coprime positive integers $(x, y, z)$.*

*Proof.* $b = 0$ is Beal; $b \ge 3$ or $3 \mid x$ is impossible by `beal_atg.pdf` Corollary 7.3. Thus $b \in \{1, 2\}$ and $3 \nmid x y z$. Measuring the largest term on Cover $X$ with Lemma B ($\lambda_3 \le 37/72$, $\lambda_2 \le 1/6$ since $v_2 \neq 3$):
$$H < \frac{0.368 + (\frac{1}{4} + \frac{37}{72})\log 3 - 0.31891 + \frac{1}{6}\log 2}{0.10729 - 1/12} = 41.9020 \implies M < 2^{60.452} < 2^{61}.$$
In every sign choice, $3^b x^p = |y^q \pm z^r|$ with $y^q, z^r \le 2^{61}$ coprime to $3$. Exhaustive C verification (`verify_S3.c`, $30{,}260$ unique $\ge 4$-th powers coprime to $3$ up to $2^{61}$, $8.00\text{ s}$) finds **zero** primitive solutions. $\square$

---

### Theorem 4 ($S = \{2, 3\}$, $S = \{5\}$, and $S = \{7\}$, all $p, q, r \ge 5$)

*Let $p, q, r \ge 5$ be integers, and call a solution $\pm T_1 \pm T_2 \pm T_3 = 0$ **primitive** when the full terms (including their $S$-unit coefficients) satisfy $\gcd(T_1, T_2, T_3) = 1$.*
1. *For all integers $a_i, b_i \ge 0$, the only primitive positive integer solutions to $\pm 2^{a_1} 3^{b_1} x^p \pm 2^{a_2} 3^{b_2} y^q \pm 2^{a_3} 3^{b_3} z^r = 0$ (with $\gcd(T_1, T_2, T_3) = 1$) are the four classical $S$-unit identities with $x = y = z = 1$: $1 + 1 = 2$, $2 + 1 = 3$, $3 + 1 = 4$, and $8 + 1 = 9$.*
2. *For every integer $c \ge 0$, neither $\pm 5^c x^p \pm y^q \pm z^r = 0$ nor $\pm 7^c x^p \pm y^q \pm z^r = 0$ has any primitive positive integer solution ($\gcd(T_1, T_2, T_3) = 1$).*

*Proof.* By Theorem 0(2) (using $G(5) = 0.11056$, $\Delta_5 = 0.0272266\dots$ and checking all valuations at $p \in S$, including $v_3(A) \in \{3, 4\}$ where $\lambda_3 \le 0.1483 < 37/72$):
- $S = \{2, 3\}$: $H < 46.4163 \implies M < 2^{66.965} < 2^{67}$.
- $S = \{5\}$: $c = 0$ is Beal; $c \ge 3$ or $5 \mid x$ is killed by Corollary 7.3 (at most one term can have a prime $\ge 5$ of order $3$); for $c \in \{1, 2\}$, $H < 43.9052 \implies M < 2^{63.342} < 2^{64}$.
- $S = \{7\}$: $c \in \{1, 2\}$ gives $H < 48.5395 \implies M < 2^{70.028} < 2^{71}$.

Exhaustive 128-bit C verification (128-bit C):
- $S = \{5\}$ ($7{,}847$ powers $\le 2^{64}$, $9.02\text{ s}$): **0** hits.
- $S = \{7\}$ ($20{,}959$ powers $\le 2^{71}$, $38.42\text{ s}$): **0** hits.
- $S = \{2, 3\}$ ($4{,}824$ powers coprime to $6$ and $35{,}095$ values $2^a x^p \le 2^{67}$, both topologies checked, $11.36\text{ s}$): **only** $1 + 1 = 2$, $2 + 1 = 3$, $4 - 1 = 3$, $8 + 1 = 9$. $\square$

---

### Theorem 5 (One Cube with $S = \{2\}$: $\pm 2^m x^p \pm y^q \pm z^3 = 0$)

*Consider $\pm T_1 \pm T_2 \pm T_3 = 0$ in pairwise coprime positive integers, where $T_1, T_2, T_3$ are $x^p, y^q, z^3$ with one term multiplied by $2^m$ ($m \ge 0$).*
1. *For every $m \ge 2$ and all $p, q \ge 4$ (including $4 x^4 \pm y^4 = z^3$ and $x^4 \pm y^4 = 4 z^3$), there are **no** primitive positive integer solutions.*
2. *For $m = 1$ and all $p, q \ge 4$ with $\max(p, q) \ge 5$, the **only** primitive positive integer solution is $1^p + 1^q = 2 \cdot 1^3$.*

*Proof.* If $m \ge 3$ or $2 \mid x y z$, all three terms are $3$-full and at most one term ($z^3$) has a prime $\ge 5$ of order $3$, contradicting `beal_atg.pdf` Corollary 7.3. Thus $m \in \{1, 2\}$ and $2 \nmid x y z$. Let $a_3 = |T_3|/M$.

- **Part 1 ($m = 2$, all $p, q \ge 4$):**
  - If $a_3 \le 1/2$: apply Cover $D$ with $A = \pm T_3$, putting the larger of $T_1, T_2$ in position $B$ (rate $G_0(4)$) and the smaller in $C$ (rate $G_1(4)$, losing at most $G_1(4)\log 2$). By Lemma C(2), $\lambda_{2,D} \le \max(-4/13, 2G_0(4) - 0.563726, 2G_1(4) - 5/13) = 2G_1(4) - 5/13 = -0.282375$. Thus
    $$H < \frac{0.313 + (\frac{1}{4} + \frac{7}{78})\log 3 - 0.256040 + (3 G_1(4) - \frac{5}{13})\log 2}{G_0(4) + G_1(4) - 1/6} = 41.8902 \implies M < 2^{60.435} < 2^{61}.$$
  - If $a_3 \ge 1/2$: measure $T_3$ on Cover $X$ at rate $G(3) = 0.10009$ (zero loss at $p > 3$ since $T_1, T_2$ are $4$-full; $\lambda_3 \le 5/36$ by Lemma 6.5; $\lambda_2 \le \max(1/6, 2G(3)) = 2G(3)$ by Lemma A). Thus
    $$H < \frac{0.3652 + G(3)\log 2 + (\frac{1}{4} + \frac{5}{36})\log 3 - 0.31891 + 2G(3)\log 2}{G(3) - 1/12} = 40.6799 \implies M < 2^{58.689} < 2^{61}.$$
  Exhaustive C verification (`verify_cube_m2_and_235.c`, $22{,}695$ odd $\ge 4$-th powers $\le 2^{61}$, all placements $|4u \pm v| = z^3$ and $|u \pm v| = 4z^3$, $9.99\text{ s}$) finds **zero** solutions.

- **Part 2 ($m = 1$, $p \ge 5, q \ge 4$):**
  - If $a_3 \le 1/2$: apply Cover $D$ with $A = \pm T_3$, $B = \pm T_1$ (rate $G_0(5) = 0.13092$), $C = \pm T_2$ (rate $G_1(4) = 0.05112$). By Lemma C(1–2), $\lambda_{3,D} \le 0.09760$ and $\lambda_{2,D} \le G_1(4)$ (losing at most $G_0(5)\log 2$ when $|T_1| < |T_2|$):
    $$H < \frac{0.313 + (\frac{1}{4} + 0.09760)\log 3 - 0.256040 + (G_1(4) + G_0(5))\log 2}{G_0(5) + G_1(4) - 1/6} = 36.7531 \implies M < 2^{53.024}.$$
  - If $a_3 \ge 1/2$: measure $T_3$ on Cover $X$ at rate $G(3)$. By Lemma A:
    - If $2 \mid T_1$ or $2 \mid T_2$ ($\lambda_2 \le 13/24$): $H < 54.8056 \implies M < 2^{79.068} < 2^{80}$.
    - If $2 \mid T_3$ ($\lambda_2 \le G(3) + 1/3$): $H < 50.3282 \implies M < 2^{72.609} < 2^{73}$.
  Exhaustive OpenMP C verification (`verify_543_m1.c`, $40{,}176$ odd $\ge 5$-th powers and $563{,}896$ odd $\ge 4$-th powers $\le 2^{80}$, $253.22\text{ s}$ across 4 threads) checks all three placements $|2u \pm v| = z^3$, $|u \pm 2v| = z^3$, $|u \pm v| = 2z^3$ and finds **only** $1 + 1 = 2 \cdot 1^3$. $\square$

> [!TIP]
> Together with Beal ($m = 0$), Bennett–Vatsal–Yazdani ($x^4 + y^4 = 2z^3$), [148] ($x^4 - y^4 = 2z^3$), and Söderlund 2017 ($x^4 + 2y^4 = z^3$, only $(\pm 3, \pm 5, 11)$), Theorem 5 reduces the entire one-cube $S = \{2\}$ family for $p, q \ge 4$ to the **single** remaining quartic $2 x^4 - y^4 = z^3$ (Ratcliffe–Grechuk Table 2.2).

---

### Theorem 6 (Complete Resolution of $2 x^5 + 3 y^5 = 5 z^5$, MathOverflow #481127 / Left to Solve `mo-481127`)

*The only primitive nonzero integer solutions ($\gcd(x, y, z) = 1$, $xyz \neq 0$) to*
$$2 x^5 + 3 y^5 = 5 z^5$$
*are $(x, y, z) = \pm(1, 1, 1)$.*

*(Context: Among $a x^5 + b y^5 = c z^5$ with $a, b, c > 0$, $(2, 3, 5)$ is the smallest triple for which all three genus-$2$ quotient curves $Y^2 = -24 X^5 + 25$, $Y^2 = -40 X^5 + 9$, $Y^2 = 15 X^5 + 1$ have Jacobian rank $\ge 2$ (ranks $3, 2, 2$), blocking standard Chabauty and Mordell–Weil sieves; listed as open on MathOverflow #481127 and Left to Solve `mo-481127` with difficulty 85/100.)*

*Proof.* Primitivity forces $2 \nmid y z$, $3 \nmid x z$, $5 \nmid x y$. Checking all three choices of largest term $A \in \{2 x^5, 3 y^5, 5 z^5\}$ with $G(5) = 0.11056$ and Lemmas A, B, D gives:
  - $A = 2 x^5$ largest ($\lambda_2 \le G(5) + 1/3$, $\lambda_3 \le 37/72$, $\lambda_5 \le 3/8$): $H < 66.0945 \implies M < 2^{95.355}$;
  - $A = 3 y^5$ largest ($\lambda_3 \le G(5) + 11/36$, $\lambda_2 \le 13/24$, $\lambda_5 \le 3/8$): $H < 64.6384 \implies M < 2^{93.254}$;
  - $A = 5 z^5$ largest ($\lambda_5 \le G(5) + 1/6$, $\lambda_2 \le 13/24$, $\lambda_3 \le 37/72$): $H < 62.8040 \implies M < 2^{90.608}$.

  Thus $M < 2^{95.355}$, which (taking WLOG $z > 0$) forces $1 \le z \le (2^{95.355}/5)^{1/5} < 399{,}162$ and $1 \le |y| \le (2^{95.355}/3)^{1/5} < 442{,}098$. Our exhaustive search checks the strictly larger box $1 \le z \le 434{,}250$ and $1 \le |y| \le 481{,}000$ (covering all $M \le 2^{95.96}$), using exact CRT bucketing modulo $(2, 5, 11, 31)$ (where $y^5 \bmod 25$ depends only on $y \bmod 5$) plus exact mod-$41$ and mod-$61$ filters and exact 128-bit monotonic 5th-root testing (`verify_235_omp.c`, $30.42\text{ s}$ on 4 threads; independently reproduced up to $437{,}000 \times 484{,}000$ with UBSan), returning **solely** $2(1)^5 + 3(1)^5 = 5(1)^5$. $\square$

**Remark 6.1 (Independent ATG reproofs of $x^5 + y^5 = c z^5$ for $c \in \{68, 74, 87, 88\}$).** The same Cover $X$ method yields rapid independent reproofs that $x^5 + y^5 = c z^5$ has no primitive nonzero solutions for $c = 88$ ($\iff 4x^5 + 4y^5 = 11z^5$, already proved via the modular method by Grechuk–Go–Eisenberg, Hexagon `2610.00531v3`, Nov. 2026, Thm. 7.10.1) and $c \in \{68, 74, 87\}$ (already proved by Halberstadt–Kraus 2004). Specifically, Lemmas A, B, D give $M < 2^{83.601}, 2^{87.659}, 2^{116.886}, 2^{120.102}$ respectively; factoring $x^5 + y^5 = s\,\Phi_5(x, y)$ with $16\,\Phi_5 = 5(d^2 + s^2)^2 - 4s^4$ (`verify_x5_y5_cz5.c`, $0.04\text{ s}$ for $c = 88$, $9.18\text{ s}$ total) excludes all solutions below these bounds.

---

### Theorem 7 (Corollary — Signed Rational Catalan over $S$)

*Let $U, V \in \mathbb{Q}^\times$.*
1. *For all $m \in \mathbb{Z}$ and $P, Q \ge 4$, $\pm 2^m U^P \pm V^Q = 1$ holds if and only if $m \equiv 1 \pmod P$, $U = \pm 2^{(1-m)/P}$, $V = \pm 1$ (realizing $2 - 1 = 1$).*
2. *For all $b \in \mathbb{Z}$ and $P, Q \ge 4$, $\pm 3^b U^P \pm V^Q = 1$ has **no** solutions in $(\mathbb{Q}^\times)^2$.*
3. *For all $a, b \in \mathbb{Z}$ and $P, Q \ge 5$, $\pm 2^a 3^b U^P \pm V^Q = 1$ holds if and only if $a \equiv 1 \pmod P$, $b \equiv 0 \pmod P$, $U = \pm 2^{(1-a)/P} 3^{-b/P}$, $V = \pm 1$; and $\pm 5^c U^P \pm V^Q = 1$, $\pm 7^c U^P \pm V^Q = 1$ have **no** solutions in $(\mathbb{Q}^\times)^2$.*

*Proof.* Write $U = r/s$, $V = t/w$ in lowest terms ($s, w \ge 1$). For any prime $p \notin S$, $v_p(1) = 0$ forces $P v_p(s) = Q v_p(w)$, so $L_p := P v_p(s)$ is divisible by $R := \mathrm{lcm}(P, Q) \ge 4$. Clearing the least common denominator and cancelling any common prime power from $S$ produces a primitive integer sum $\pm u_1 X^P \pm u_2 Y^Q \pm u_3 Z^R = 0$ with $u_i$ $S$-units and $X, Y, Z$ coprime to $S$. Applying Theorems 1, 3, and 4 leaves only $S$-unit solutions with $X = Y = Z = 1$; since $2, 3, 4, 8, 9$ are not $\ge 4$-th powers, $V^Q = \pm 1$ is forced, leaving only $2 - 1 = 1$. $\square$

---

## 5. Lean 4 Formalization of Theorem 6

Theorem 6 is proved in Lean 4 (`v4.34.1`, Mathlib `d13f23b`) as `GeneralizedBeal.MO481127.main`, with exactly the statement of Left to Solve `mo-481127`. The proof depends only on `propext`, `Classical.choice` and `Quot.sound`, and uses no `native_decide`. OpenAI's Lean 4 Beal formalization (`OAI.NumberTheory.Beal`, Apache 2.0) differs from the text of `beal_atg.pdf` and does not formalize covers $D$ and $X$ in the form used in Sections 2–4 (`openai/math/lean/docs/385.md`). The Lean proof therefore takes a different route from the paper:

1. **Local estimate: OpenAI's cyclic fiber `Fiber.four`** (degree $4$, $q = 21/8$), which proves Beal in Lean at threshold $M = 4$ with slope $0.54638$. We check the threshold $M = 5$ with slope $j = 0.56758$ (`valid_four_five`; the exact supremum is $\tfrac12(\mathrm{unitGain}(5,\mathrm{true}) + \mathrm{unitGain}(5,\mathrm{false})) = 0.567589\ldots$).
2. **Low valuations on the measured term.** At a prime $p$ where the measured term $T$ has valuation $1 \le v_p(T) < 5$, the new branch `ExtInput.low` uses only the inactive local estimate and loses the gain $j \cdot v_p(T)$. Terms of valuation $1 \le v_p < 4$ pay the tax $1 - v_p/4$, as in OpenAI's `Fiber.Pays`. The global inequality `boundExt` repeats OpenAI's `Fiber.bound` with this extended input.
3. **Height bound** (`defect_height_bound`, `height_bound_235`). With $S = \{2, 3, 5\}$, the worst choice of the largest term gives
   $$(j - \tfrac12)\log T \le \tfrac12\log 2 + 2.020 + 0.56758\log 2 + \tfrac34\log 3 + \tfrac34\log 5 < (j - \tfrac12)(\log 5 + 100\log 2).$$
   Hence $\max(2|x|^5, 3|y|^5, 5|z|^5) < 5 \cdot 2^{100}$, so $|z| < 2^{20}$ and $|y| < 9 \cdot 2^{17}$. The margin in the last inequality is $0.002$. This bound is weaker than the paper's $M < 2^{95.355}$, which needs Lemmas A, B and D, and those are not formalized.
4. **Kernel-checked search** (`Sieve235`, `Sieve235Proof`, `Sieve235Part00`–`15`). Primitivity gives $y \equiv z \pmod{10}$ and $y^5 \equiv z^5 \pmod{11}$, and forces $z$ coprime to $5, 11, 31, 41, 101, 131, 151, 191, 211, 241, 251, 271$. For each odd $0 < z < 2^{20}$:
   - the five admissible residues of $y$ modulo $110$ are sieved by bit masks modulo $211, 241, 131, 191, 41, 61, 31, 151, 181, 271, 71, 251$;
   - survivors are tested exactly by an integer fifth root.

   The check runs as `decide +kernel` in $512$ batches of $1024$ values of $z$. The soundness theorem `checkBatch_ok` proves that a primitive solution other than $(1,1,1)$ would make some batch return `false`.
5. **Assembly** (`MO481127.main`). After a sign change, $z > 0$. Then $z$ is odd and $\gcd(z, y) = 1$, and the bound and the sieve exclude every solution except $(1, 1, 1)$.

The same order-5 inequality also gives Lean versions of Theorem 0 with weaker constants than Section 3: `theorem0_five_general` ($\log T \le 51\log 2 + 33.60\sum_{p\in S}\log p$) and `theorem0_four_unit_order` ($\log T \le 74\log 2 + 16.18\sum_{p\in S}\log p$ when the valuations in $S$ are $0$, $1$ or $\ge 4$). Theorems 1–5 and 7 are not formalized. With the `Fiber.four` bounds ($2^{62}$–$2^{76}$ instead of $2^{51}$–$2^{70}$), their finite searches are much larger than the one for Theorem 6.

### Summary of Computational Verifications

All finite searches below were executed in 128-bit C / Python (with positive controls) and independently reproduced in C++ with UndefinedBehaviorSanitizer (`-fsanitize=undefined`):

- **Theorem 1 ($S = \{2\}, p, q, r \ge 4$):** $5{,}095$ distinct odd $\ge 4$-th powers $\le 2^{52}$; only $1 + 1 = 2 \cdot 1$.
- **Theorem 2 ($x^3 + y^3 = 2^m z^k$):** $k = 4, g = 3$ ($u \le 5077, 4270, 8839$) and odd primes $5 \le p \le 47$ ($M < 2^{70}$, $147{,}473$ factored Eisenstein pairs); no nontrivial solutions.
- **Theorem 3 ($S = \{3\}, p, q, r \ge 4$):** $30{,}260$ unique $\ge 4$-th powers coprime to $3$ up to $2^{61}$ ($8.0\text{ s}$); 0 solutions.
- **Theorem 4 ($S = \{5\}, \{7\}, \{2, 3\}, p, q, r \ge 5$):** up to $2^{64}, 2^{71}, 2^{67}$ respectively ($58.8\text{ s}$ total); 0 solutions for $\{5\}, \{7\}$ and only the 4 unit identities for $\{2, 3\}$.
- **Theorem 5a ($m = 2, p, q \ge 4$, one cube):** $22{,}695$ odd $\ge 4$-th powers $\le 2^{61}$ ($10.0\text{ s}$); 0 solutions.
- **Theorem 5b ($m = 1, (5+, 4+, 3)$):** $40{,}176$ odd $\ge 5$-th powers and $563{,}896$ odd $\ge 4$-th powers $\le 2^{80}$ ($253.2\text{ s}$ on 4 threads); only $1 + 1 = 2 \cdot 1^3$.
- **Theorem 6 ($2x^5 + 3y^5 = 5z^5$):** exhaustive CRT-bucketed search over $1 \le z \le 434{,}250$, $1 \le |y| \le 481{,}000$ ($30.4\text{ s}$ on 4 threads; independently verified up to $437{,}000 \times 484{,}000$); only $(1, 1, 1)$.
- **Remark 6.1 ($x^5 + y^5 = c z^5$, $c \in \{68, 74, 87, 88\}$):** exact $\Phi_5$-factoring up to $2^{121}$ ($9.2\text{ s}$ total; $0.04\text{ s}$ for $c = 88$); 0 solutions.
