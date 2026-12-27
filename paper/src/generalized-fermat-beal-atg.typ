// The body of this file is generated from PROOF.md, so the formulas are in LaTeX notation (package mitex).
#import "@preview/mitex:0.2.7": mi, mitex
#set document(title: "Explicit Polynomial Height Bounds and Complete Resolutions of Generalized Fermat–Beal Equations via Arithmetic Tensor Geometry", author: "Constantin Mihai-Valentin", keywords: ("generalized Fermat equations", "Beal conjecture", "arithmetic tensor geometry", "height bounds", "S-unit equations", "formal verification in Lean 4"))
#set page(paper: "a4", margin: (x: 2.1cm, y: 1.9cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10pt, lang: "en")
#set par(justify: true, leading: 0.6em)
#set heading(numbering: none)
#show heading: set block(above: 1.4em, below: 0.8em)
#show heading.where(level: 1): set text(size: 12.5pt)
#show heading.where(level: 2): set text(size: 11pt)
#show link: set text(fill: rgb("#1f4e8c"))
#show raw: set text(size: 0.92em)
#set list(indent: 0.4em)
#set enum(indent: 0.4em)
#let eq(tag, body) = grid(columns: (1fr, auto, 1fr), align: (left, center + horizon, right + horizon), [], body, [(#tag)])
#let note(kind, body) = block(fill: luma(244), inset: 9pt, radius: 3pt, width: 100%)[
  #set text(size: 9pt)
  *#kind.* #body
]
#let paper-table(cols, cells) = block(width: 100%)[
  #set text(size: 7.6pt)
  #set par(justify: false)
  #table(columns: cols, inset: 4pt, stroke: 0.4pt + luma(160), ..cells)
]

#align(center)[
  #text(size: 15pt, weight: "bold")[Explicit Polynomial Height Bounds and Complete Resolutions of Generalized Fermat–Beal Equations via Arithmetic Tensor Geometry]
  #v(0.3em)
  With a Lean 4 proof that $2x^5 + 3y^5 = 5z^5$ has only the primitive solutions $plus.minus (1, 1, 1)$ (MathOverflow question 481127)
  #v(0.3em)
  #text(size: 11.5pt)[Constantin Mihai-Valentin]
  #v(0.2em)
  #text(size: 9.5pt)[Draft of 27 December 2026 #sym.dot.c not refereed #sym.dot.c #link("https://github.com/mihai14feb/generalized-fermat-beal-atg")[github.com/mihai14feb/generalized-fermat-beal-atg]]
]
#v(0.6em)
#block(inset: (x: 1.1cm))[
  #set text(size: 9.6pt)
  *Abstract.* We extend the local estimates of OpenAI's Arithmetic Tensor Geometry proof of Beal's conjecture to low prime valuations and to order-5 rates. This gives explicit polynomial height bounds for primitive sums $T_1 + T_2 + T_3 = 0$ that are 4-full or 5-full outside a finite set of primes, and complete resolutions of several generalized Fermat equations with $S$-unit coefficients. In particular, the only primitive nonzero integer solutions of $2x^5 + 3y^5 = 5z^5$ are $plus.minus (1, 1, 1)$, which answers MathOverflow question 481127. This result, and a height bound with weaker constants, are verified in Lean 4 on top of OpenAI's formalization. The other results are proved on paper and supported by exhaustive computer searches.

  *Keywords.* Generalized Fermat equations, Beal conjecture, arithmetic tensor geometry, explicit height bounds, $S$-unit equations, formal verification in Lean 4.
]
#v(0.4em)

#note("Important")[
*Dependency, Prior Art & Attribution Disclosure (audited Dec 27, 2026).*
- *ATG Engine:* Every theorem builds on the spectral height inequality and dihedral\/degree-twelve covers (#mi(`D`) and #mi(`X`)) of OpenAI's `beal_atg.pdf` and `abs_p1_atg.pdf` (Dec 2026). As documented in #link("https://github.com/openai/math")[`openai/math/lean/docs/385.md`] (Apache 2.0), OpenAI's Lean 4 formalization (`OAI.NumberTheory.Beal`) uses an adapted implementation rather than the exact text of the four preprints; see Section 5.
- *Related 2026 Prior Art:* Qualitative\/effective finiteness for Ratcliffe–Grechuk Conjecture 1.10 follows from OpenAI's effective `abc` (`abc_atg.pdf`, #mi(`\mathrm{tow}_6`)) and was studied conditionally by Alderliefste (Hexagon `2612.00881v1`, Dec 2026, withdrawn, exponent #mi(`1806`)); *Theorem 0* contributes the first unconditional small-degree polynomial height bound (#mi(`Q_4^{5.218}`) \/ #mi(`Q_4^{4.592}`)) directly from `beal_atg.pdf`. The order-5 Cover #mi(`D`) rate #mi(`G_0(5) = 0.13092`) was also noted by Gauss-K (`doi:10.83249/4vgx-sc59`, Dec 16, 2026). For #mi(`x^3 + y^3 = 2^m z^k`) (*Theorem 2*), most cases were already settled: for #mi(`k \ge 6`), Theorem 1.2 of Hotta (Hexagon `2612.02415v1`, Dec 15, 2026; some prime occurs in #mi(`x^2 - xy + y^2`) with exponent #mi(`3`), #mi(`4`) or #mi(`5`) whenever #mi(`x^3 + y^3`) is #mi(`3`)-full), applied to #mi(`(x + y)(x^2 - xy + y^2) = 2^m z^k`), leaves only #mi(`m \in \{1, 2\}`) with #mi(`z`) odd (pointed out by K. Z.-U. Hotta); partial cases were also treated by Bali (`doi:10.5281/zenodo.24230201`, Nov 2026: #mi(`a \le 5`) with #mi(`2 \mid C`) or #mi(`3 \mid C`)) and Jaswal (coefficients #mi(`1, 3`)). Theorem 2 adds at most the cases #mi(`k \in \{3, 4, 5\}`), and #mi(`m \in \{1, 2\}`) with #mi(`z`) odd, that these works leave open. The equation #mi(`4x^5 + 4y^5 = 11z^5`) (#mi(`\iff x^5 + y^5 = 88z^5`)) was already resolved via the modular method by Grechuk–Go–Eisenberg (Hexagon `2610.00531v3`, Nov 23, 2026, Thm. 7.10.1), and #mi(`c \in \{68, 74, 87\}`) by Halberstadt–Kraus (2004); our proof of them in Remark 6.1 is an independent ATG reproof. By contrast, *#mi(`2x^5 + 3y^5 = 5z^5`) (Theorem 6; MathOverflow \#481127 \/ Left to Solve `mo-481127`, difficulty 85\/100)*, *Theorems 1, 3, 4, 5, 7*, the remaining cases of *Theorem 2*, and the explicit polynomial bound *Theorem 0* (via Lemmas A, B, D) remain genuinely new and were verified independently (including C++ UBSan re-runs and 50-digit interval checks). Note also that Grechuk–Go (Hexagon `2612.06654v1`, Dec 23, 2026) addresses powerful values #mi(`az^j + b = X^2 Y^3`) via `emw_atg.pdf` and does not overlap with our Cover #mi(`X`) low-valuation analysis or #mi(`2x^5 + 3y^5 = 5z^5`). Classical citations (Euler 1770, Legendre 1798, Bruin 2000) are explicitly flagged in Theorem 2.
]


= 0. Executive Summary of Results

Let #mi(`A, B, C`) be nonzero integers with #mi(`A + B + C = 0`) and #mi(`\gcd(A, B, C) = 1`), and set #mi(`M = \max(|A|, |B|, |C|)`), #mi(`H = \log M`). In `beal_atg.pdf`, OpenAI's Arithmetic Tensor Geometry (ATG) covers #mi(`D`) (degree #mi(`6`)) and #mi(`X`) (degree #mi(`12`)) prove Beal's conjecture by bounding primitive sums of #mi(`3`)-full integers. Crucially, the local #mi(`p`)-adic jet analysis in `beal_atg.pdf` Section 6 assumed every prime valuation dividing #mi(`ABC`) is at least #mi(`3`) (or #mi(`4`) over #mi(`\mathbb{E} = \mathbb{Z}[\zeta]`)).

We extend the #mi(`A_{\mathrm{inf}}`) first-order derivative analysis of `beal_atg.pdf` (Lemmas 4.1, 4.2, 5.2, 5.3, 6.1–6.5) to *arbitrary low valuations #mi(`v_p \in \{1, 2\}`)* at #mi(`p = 2`), #mi(`p = 3`), and #mi(`p \ge 5`), together with order-#mi(`5`) local rates #mi(`G(5) = 0.11056`) on #mi(`X`) and #mi(`G_0(5) = 0.13092`) on #mi(`D`). Because every prime #mi(`p \ge 2`) of order #mi(`m \in \{1, 2, 3\}`) incurs a uniform excess loss of at most #mi(`\frac{4 - m}{8} \log p`) on Cover #mi(`X`) (and #mi(`v_2(BC) = 2`) incurs *zero* excess loss!), this replaces non-effective Faltings bounds, qualitative Alpöge #mi(`S`)-unit finiteness, and #mi(`\mathrm{tow}_6`) effective `abc` bounds with a *small-degree explicit polynomial height bound* that immediately cracks a large swath of open Generalized Fermat Equations (GFEs) catalogued in Ratcliffe & Grechuk's 2025 survey (`arXiv:2412.11933v2`) and Grechuk's 2024 monograph (_Polynomial Diophantine Equations_, \[77\]):

#paper-table(5, (
  [*Result*], [*Equation \/ Family*], [*Range of Exponents & Coefficients*], [*Complete Solution Set*], [*Certified Bound & Verification*],
  [*Theorem 0*], [#mi(`T_1 + T_2 + T_3 = 0`) primitive (#mi(`S`)-almost #mi(`4`)- or #mi(`5`)-full)], [All #mi(`p, q, r \ge 4`) (resp. #mi(`\ge 5`)), any finite prime set #mi(`S`)], [#mi(`M < 2^{35.65} Q_4^{5.218}`) (resp. #mi(`2^{31.37} \prod_{p \in S} p^{13.774}`))], [50-digit analytical proof],
  [*Theorem 1*], [#mi(`\pm 2^m x^p \pm y^q \pm z^r = 0`) (#mi(`S = \{2\}`))], [All #mi(`m \ge 0`), all #mi(`p, q, r \ge 4`)], [*Only* #mi(`1^p + 1^q = 2 \cdot 1^r`)], [#mi(`M < 2^{51.30}`); Python 21.7 s],
  [*Theorem 2*], [#mi(`x^3 + y^3 = 2^m z^k`)], [All #mi(`m \ge 0`), all #mi(`k \ge 3`) (#mi(`z > 0`), coprime nonzero)], [*Only* #mi(`(1, 1, 1, 1)`)], [#mi(`M < 2^{69.81}, p \le 47`); 147,473 pairs in 1.75 s],
  [*Theorem 3*], [#mi(`\pm 3^b x^p \pm y^q \pm z^r = 0`) (#mi(`S = \{3\}`))], [All #mi(`b \ge 0`), all #mi(`p, q, r \ge 4`)], [*None* (#mi(`\emptyset`))], [#mi(`M < 2^{60.46}`); C (`-O3`) 8.0 s],
  [*Theorem 4*], [#mi(`S`)-unit GFE for #mi(`S \in \{\{2, 3\}, \{5\}, \{7\}\}`)], [All #mi(`p, q, r \ge 5`), arbitrary #mi(`S`)-unit coefficients], [#mi(`S = \{2,3\}`): only #mi(`1+1=2`), #mi(`2+1=3`), #mi(`3+1=4`), #mi(`8+1=9`); #mi(`S = \{5\}, \{7\}`): *None*], [#mi(`M < 2^{66.97}, 2^{63.35}, 2^{70.03}`); C 58.8 s total],
  [*Theorem 5*], [#mi(`\pm 2^m x^p \pm y^q \pm z^3 = 0`) (one cube, #mi(`S = \{2\}`))], [*(a)* all #mi(`m \ge 2`), #mi(`p, q \ge 4`); *(b)* #mi(`m = 1`), #mi(`\max(p,q) \ge 5`), #mi(`\min(p,q) \ge 4`)], [*(a)* *None*; *(b)* *Only* #mi(`1^p + 1^q = 2 \cdot 1^3`)], [*(a)* #mi(`M < 2^{60.44}`) (C 10.0 s); *(b)* #mi(`M < 2^{79.07}`) (OpenMP C 253.2 s)],
  [*Theorem 6*], [*#mi(`2x^5 + 3y^5 = 5z^5`)* (MathOverflow \#481127 \/ Left to Solve `mo-481127`, difficulty 85\/100)], [Smallest open #mi(`(a, b, c)`) in #mi(`ax^5 + by^5 = cz^5`) for full solution classification (all 3 genus-2 Jacobians have rank #mi(`\ge 2`))], [*Only* #mi(`\pm(1, 1, 1)`) _(plus Remark 6.1: independent 0.04 s ATG reproof of #mi(`4x^5+4y^5=11z^5`), already solved modularly by Grechuk–Go–Eisenberg Nov 2026)_], [#mi(`M < 2^{95.355}`); OpenMP C 30.4 s + independent C++ UBSan verification],
  [*Theorem 7*], [Signed Rational Catalan #mi(`\pm u U^P \pm V^Q = 1`) (#mi(`U, V \in \mathbb{Q}^\times`))], [#mi(`u = 2^m, 3^b`) (#mi(`P, Q \ge 4`)); #mi(`u = 2^a 3^b, 5^c, 7^c`) (#mi(`P, Q \ge 5`))], [Only #mi(`2 - 1 = 1`) (when #mi(`v_2 \equiv 1 \pmod P`), #mi(`v_3 \equiv 0 \pmod P`)); *None* for #mi(`\{3\}, \{5\}, \{7\}`)], [Direct denominator clearing from Thms 1, 3, 4],
))


= 1. Preliminaries from `beal_atg.pdf`

We use the exact notation of `beal_atg.pdf` Sections 3–7:
- Base ring #mi(`\mathbb{Z}`) or #mi(`\mathbb{E} = \mathbb{Z}[\zeta]`) (#mi(`\zeta = e^{2\pi i/3}`), #mi(`\rho = \zeta - \zeta^2 = \sqrt{-3}`)).
- Primitive sum #mi(`A = B + C`), normalized magnitudes #mi(`(a, b, c) = (|A|, |B|, |C|)/M`), #mi(`M = \max(|A|, |B|, |C|)`), #mi(`H = \log M`).
- *Cover #mi(`D`)* (degree #mi(`6`)): #mi(`r^2 = -B/C`), #mi(`U^3 = \frac{1+r}{1-r}`). Profile #mi(`a_D = 2 \cdot \mathbf{1}_{[1,2)} + \mathbf{1}_{[2,5)}`), #mi(`R_D = 13/10`), archimedean + scalar constant #mi(`\Phi_D < f_D = -0.256040`).
- *Cover #mi(`X`)* (degree #mi(`12`)): #mi(`t^4 = -B/C`), #mi(`r = i\frac{1+t}{1-t}`), #mi(`U^3 = r`). Profile #mi(`a_X = 2 \cdot \mathbf{1}_{[1,4)}`), #mi(`R_X = 3/2`), archimedean + scalar constant #mi(`\Phi_X < f_X = -0.31891`).
- *Projective map & flags* (`beal_atg.pdf` Eq. (3.2)): #mi(`L(U) = (1 - U, \zeta - \zeta^2 U)`), #mi(`P_U = [L(U)]`), short flags #mi(`\omega \in \{1, \zeta, \zeta^2\}`) of height #mi(`S_0 = \frac{1}{2}\log(2/\sqrt{3})`), long flags #mi(`\omega \in \{-1, -\zeta, -\zeta^2\}`) of height #mi(`S_1 = S_0 + \frac{1}{2}\log 3`).
- *Height reduction* (`beal_atg.pdf` Section 3.3, Lemma 3.2): #mi(`\delta_v = b_2/3`) for #mi(`v \mid 2`), where #mi(`b_2 = \min\{v(1+z), v(1-z)\} - \min\{0, v(z)\}`) (#mi(`z = r`) on #mi(`D`), #mi(`z = t`) on #mi(`X`)); #mi(`\delta_v = e(U) = \min\{1/2, v(1-U)\}`) (if #mi(`v(U) \ge 0`), else #mi(`0`)) for #mi(`v \mid 3`); #mi(`\delta_v = 0`) for #mi(`v \mid p > 3`).
- *Spectral height inequality* (`beal_atg.pdf` Eqs. (4.3)–(4.6), formalized in Lean 4 as `OAI.NumberTheory.Beal.Spectral.inequality`): assigning a local target #mi(`\gamma_v`) and local loss upper bound #mi(`\lambda_v \ge \gamma_v - (\overline{g_v} + \overline{\delta_v})`) at each finite place #mi(`v \mid p`) yields
  #eq("1.1", mitex(`\sum_p \langle \gamma_v \rangle_p \log p \ <\  \frac{H}{3m} + \frac{1}{4}\log 3 + R(a, b, c) + f + \sum_p \langle \lambda_v \rangle_p \log p`))
  where #mi(`(m, R, f) = (2, R_D, f_D)`) on #mi(`D`) and #mi(`(4, R_X^*, f_X)`) on #mi(`X`). Over #mi(`\mathbb{Z}`), Lemma 7.2 gives #mi(`R_X^* < 0.368`) (for #mi(`a_T = 1`)), #mi(`R_X^* < 0.3652`) (for #mi(`a_T < 1`)), and #mi(`R_D < 0.313`) (for #mi(`a \le 1/2`)). Over #mi(`\mathbb{E}`) with #mi(`a_T = 1`), Section 7.1 gives #mi(`R_X^*(1, b, c) \le R_X^*(1, 1, 1) < 0.4008`).
- *First-order #mi(`A_{\mathrm{inf}}`) rules* (`beal_atg.pdf` Lemma 4.1):
  1. _(Polynomial rule — holds for ALL integral algebraic arguments, tame OR wildly ramified!)_ For #mi(`Q \in \mathbb{Z}_p[X_1, \dots, X_n]`) and integral #mi(`t_i \in \mathcal{O}_{\mathbb{C}_p}`) with #mi(`Q(t) = 0`), #mi(`\sum_i Q_{X_i}(t)\, \partial t_i \in \mathcal{O}_{\mathbb{C}_p}`).
  2. _(Unramified integrality & #mi(`p`)-power rule)_ For unramified integers #mi(`a`), #mi(`\partial a \in \mathcal{O}_{\mathbb{C}_p}`); for an unramified unit #mi(`a`) and #mi(`m \in \mathbb{Z}`), #mi(`\partial\log(p^m a) \equiv m/p \pmod{\mathcal{O}_{\mathbb{C}_p}}`).
  3. _(Zero-weight lower bounds, Lemma 5.2)_ In an integral chart with #mi(`v(\partial s) \ge -\ell`) (#mi(`\ell \ge 0`)), taking #mi(`c = w = 0`):
     #mitex(`O_{X,2}(\ell) = \min\left(0,\, \frac{1}{3} - \frac{\ell}{2}\right), \qquad O_{X,3}(\ell) = -\frac{5\ell}{18} + \min\left(0,\, \frac{1 - 2\ell}{9}\right) = \frac{1}{9} - \frac{\ell}{2} \ \ (\ell \ge \tfrac{1}{2}), \qquad O_{X,p}(\ell) = -\frac{\ell}{2} \ \ (p > 3).`)
- *Corollary 7.3 of `beal_atg.pdf`* (used directly as a black-box theorem): _In every primitive sum of #mi(`3`)-full rational integers, at least two terms each have a prime divisor #mi(`p \ge 5`) of order exactly three. In particular, no primitive sum in #mi(`\mathbb{Z}`) has three #mi(`4`)-full terms._


= 2. New Local Lemmas at Low Valuations #mi(`m \in \{1, 2\}`) and Order-5 Rates

== Lemma A (Cover #mi(`X`) at #mi(`p = 2`), #mi(`m \in \{1, 2\}`), over #mi(`\mathbb{Z}`) or #mi(`\mathbb{E}`))

Let #mi(`A = B + C`) be primitive over #mi(`\mathbb{Z}`) or #mi(`\mathbb{E}`), let #mi(`v \mid 2`), and set target #mi(`\gamma_v = G\, v(A)`) for any rate #mi(`G \in [0, T_X]`) (we use #mi(`G \in \{G(3), G(4), G(5)\}`)). Then the local loss #mi(`\lambda_v`) on Cover #mi(`X`) satisfies:

#paper-table(5, (
  [*Case*], [*Valuation at #mi(`v \mid 2`)*], [*Height reduction #mi(`b_2`)*], [*Chart bound #mi(`\ell`)*], [*Loss upper bound #mi(`\lambda_v`)*],
  [*(A1)*], [#mi(`v(A) = 0,\ v(BC) = 1`)], [#mi(`0`)], [#mi(`7/4`)], [#mi(`\lambda_v \le \mathbf{13/24}`)],
  [*(A2)*], [#mi(`v(A) = 0,\ v(BC) = 2`)], [#mi(`0`)], [#mi(`1`)], [#mi(`\lambda_v \le \mathbf{1/6}`)],
  [*(A3)*], [#mi(`v(A) = 1`)], [#mi(`1/4`)], [#mi(`3/2`)], [#mi(`\lambda_v \le \mathbf{G + 1/3}`)],
  [*(A4)*], [#mi(`v(A) = 2`)], [#mi(`1/2`)], [#mi(`1`)], [#mi(`\lambda_v \le \mathbf{2G}`)],
))

_Proof._ The base field (#mi(`\mathbb{Q}_2`) or #mi(`\mathbb{Q}_2(\zeta)`)) is unramified at #mi(`2`). By Lemma 4.1, #mi(`i^2 + 1 = 0`) gives #mi(`2i\,\partial i \in \mathcal{O}_{\mathbb{C}_2}`), so #mi(`v(\partial i) \ge -1`). Whenever #mi(`U`) is a unit and #mi(`v(\partial r) \ge -\ell`) (#mi(`\ell \ge 0`)), #mi(`Q(U, r) = U^3 - r = 0`) gives #mi(`3U^2\partial U - \partial r \in \mathcal{O}_{\mathbb{C}_2}`); since #mi(`3U^2`) is a #mi(`2`)-adic unit, #mi(`v(\partial U) \ge -\ell`), which passes to #mi(`v(\partial s) \ge -\ell`) in an integral chart via Eq. (3.2) (determinant #mi(`\rho`) is a #mi(`2`)-adic unit).

- *Cases (A1) & (A2) (#mi(`v(A) = 0`), #mi(`m = v(BC) \in \{1, 2\}`)):* Put #mi(`T = t`) if #mi(`2 \mid B`) and #mi(`T = 1/t`) if #mi(`2 \mid C`), so #mi(`T^4 = 2^m a`) with #mi(`a`) an unramified #mi(`2`)-adic unit, #mi(`v(T) = m/4 > 0`), #mi(`1 \pm T`) are units, and #mi(`b_2 = 0`).
  By Lemma 4.1, #mi(`\partial\log(T^4) \equiv m/2 \pmod{\mathcal{O}_{\mathbb{C}_2}}`).
  - If #mi(`m = 1`): #mi(`v(\partial\log(T^4)) = -1`). With compatible brackets, #mi(`4\partial\log T = \partial\log(T^4)`) gives #mi(`v(\partial\log T) = -3`), hence #mi(`v(\partial T) = 1/4 - 3 = -11/4`).
  - If #mi(`m = 2`): *#mi(`m/2 = 1 \in \mathcal{O}_{\mathbb{C}_2}`)*, so #mi(`v(\partial\log(T^4)) \ge 0`)! (Equivalently, #mi(`T^2 = 2 u_0`) with #mi(`u_0^2 = a \implies v(\partial u_0) \ge -1`), and #mi(`Q(T, u_0) = T^2 - 2u_0 = 0 \implies 2T\partial T - 2\partial u_0 \in \mathcal{O}_{\mathbb{C}_2} \implies v(\partial T) \ge -3/2`).) Thus #mi(`v(\partial\log T) \ge -2`) and #mi(`v(\partial T) \ge 1/2 - 2 = -3/2`).

  Now apply the polynomial rule of Lemma 4.1 to #mi(`Q(r, i, T) = r(1 - T) \mp i(1 + T) = 0`) (all three arguments integral):
  #mitex(`(1 - T)\partial r \mp \frac{2i}{1 - T}\partial T \mp (1 + T)\partial i \in \mathcal{O}_{\mathbb{C}_2}.`)
  Since #mi(`v(2i/(1-T)) = 1`) and #mi(`v(\partial i) \ge -1`), we obtain #mi(`v(\partial r) \ge \min\{0, -1, 1 + v(\partial T)\}`), which is #mi(`-7/4`) for #mi(`m = 1`) and #mi(`-1`) for #mi(`m = 2`). By Lemma 5.2, #mi(`g_v \ge O_{X,2}(\ell) = 1/3 - \ell/2`), giving #mi(`\lambda_v = 0 - g_v \le 13/24`) (#mi(`m = 1`)) and #mi(`\lambda_v \le 1/6`) (#mi(`m = 2`)).

- *Case (A3) (#mi(`v(A) = 1`)):* Here #mi(`B, C`) are units and #mi(`u := -A/C = 2a`) lies in the unramified base field with #mi(`v(u) = 1`), so #mi(`\partial u \in \mathcal{O}_{\mathbb{C}_2}`). Writing #mi(`t = 1 + \pi`) in #mi(`t^4 = 1 + u`) gives #mi(`\pi^4 + 4\pi^3 + 6\pi^2 + 4\pi = u`), whose Newton polygon has a single segment from #mi(`(0, 1)`) to #mi(`(4, 0)`) of slope #mi(`-1/4`). Hence #mi(`v(1 - t) = 1/4`) and #mi(`v(1 + t) = v(2 - (1 - t)) = 1/4`) for all four roots #mi(`t`). Thus #mi(`b_2 = 1/4`) and #mi(`r = i(1 + t)/(1 - t)`) is a unit (#mi(`v(r) = 0`)) at every mark of the fibre.
  Applying the polynomial rule to #mi(`Q_1(t, u) = t^4 - 1 - u = 0`) gives #mi(`4t^3\partial t - \partial u \in \mathcal{O}_{\mathbb{C}_2}`), hence #mi(`v(\partial t) \ge -2`). Applying the polynomial rule to #mi(`Q_2(r, i, t) = r(1 - t) - i(1 + t) = 0`) (all arguments integral!) gives
  #mitex(`(1 - t)\partial r - (1 + t)\partial i - \frac{2i}{1 - t}\partial t \in \mathcal{O}_{\mathbb{C}_2}.`)
  Since #mi(`v((1+t)\partial i) \ge 1/4 - 1 = -3/4`) and #mi(`v(\frac{2i}{1-t}\partial t) \ge (1 - 1/4) - 2 = -5/4`), we get #mi(`v((1 - t)\partial r) \ge -5/4`), hence #mi(`v(\partial r) \ge -5/4 - 1/4 = -3/2`). Thus #mi(`\ell = 3/2`) gives #mi(`g_v \ge O_{X,2}(3/2) = 1/3 - 3/4 = -5/12`). Adding the height reduction #mi(`\delta_v = b_2/3 = 1/12`) gives #mi(`g_v + b_2/3 \ge -1/3`), so #mi(`\lambda_v \le G \cdot 1 - (-1/3) = G + 1/3`).

- *Case (A4) (#mi(`v(A) = 2`)):* Here #mi(`-A/C = 4a`) with #mi(`a`) an unramified #mi(`2`)-adic unit. The quadratic #mi(`z^2 + z = a`) is separable mod #mi(`2`) (derivative #mi(`1`)), so by Hensel's lemma its two roots #mi(`z_0, z_1 = -1 - z_0`) are units in an *unramified* extension of #mi(`\mathbb{Q}_2`). Since #mi(`(1 + 2z_0)^2 = (1 + 2z_1)^2 = 1 + 4a = t^4`) and #mi(`1 + 2z_1 = -(1 + 2z_0)`), all four roots #mi(`t`) satisfy #mi(`t^2 = 1 + 2z`) for #mi(`z \in \{z_0, z_1\}`).
  Put #mi(`\pi = t - 1`); then #mi(`\pi^2 + 2\pi = 2z`) (valuation #mi(`1`)), forcing #mi(`v(\pi) = 1/2`). Hence #mi(`v(1 - t) = 1/2`), #mi(`v(1 + t) = v(2 + \pi) = 1/2`), #mi(`b_2 = 1/2`), and #mi(`r`) is a unit at all 12 marks. Since #mi(`z`) is unramified (#mi(`\partial z \in \mathcal{O}_{\mathbb{C}_2}`)), applying Lemma 4.1 to #mi(`Q_1(t, z) = t^2 - 1 - 2z = 0`) gives #mi(`2t\partial t - 2\partial z \in \mathcal{O}_{\mathbb{C}_2}`), hence *#mi(`v(\partial t) \ge -1`)*. Now #mi(`Q_2(r, i, t) = r(1 - t) - i(1 + t) = 0`) gives
  #mitex(`v((1 - t)\partial r) \ge \min\big\{0,\ \tfrac{1}{2} - 1,\ (1 - \tfrac{1}{2}) - 1\big\} = -\frac{1}{2} \implies v(\partial r) \ge -1.`)
  Thus #mi(`\ell = 1`) gives #mi(`g_v \ge O_{X,2}(1) = -1/6`), and adding #mi(`\delta_v = b_2/3 = +1/6`) yields #mi(`g_v + b_2/3 \ge 0`), hence #mi(`\lambda_v \le 2G`). #mi(`\square`)


== Lemma B (Cover #mi(`X`) at #mi(`p = 3`), #mi(`m \in \{1, 2\}`), over #mi(`\mathbb{Z}`))

Let #mi(`A = B + C`) be primitive over #mi(`\mathbb{Z}`), let #mi(`v \mid 3`), and set #mi(`\gamma_v = G\, v(A)`). On Cover #mi(`X`):

#paper-table(3, (
  [*Case*], [*Valuation at #mi(`v \mid 3`)*], [*Loss upper bound #mi(`\lambda_v`)*],
  [*(B1)*], [#mi(`v(A) = 0,\ v(BC) = 1`)], [#mi(`\lambda_v \le \mathbf{37/72}`)],
  [*(B2)*], [#mi(`v(A) = 0,\ v(BC) = 2`)], [#mi(`\lambda_v \le \mathbf{7/18}`)],
  [*(B3)*], [#mi(`v(A) = 1`)], [#mi(`\lambda_v \le \mathbf{G + 11/36}`)],
  [*(B4)*], [#mi(`v(A) = 2`)], [#mi(`\lambda_v \le \mathbf{2G + 1/16}`)],
))

_Proof._ Recall from `beal_atg.pdf` Eq. (6.2) that whenever #mi(`U_0 \in \{U, 1/U\}`) is integral and does not reduce to #mi(`1`), #mi(`e(U) = 0`) and #mi(`v(\partial U_0) \ge d_0 \implies v(\partial s) \ge \min(-1/2, d_0 + 1/2)`).

- *Cases (B1) & (B2) (#mi(`v(A) = 0`), #mi(`m = v(BC) \in \{1, 2\}`)):* Put #mi(`T = t`) or #mi(`1/t`) with #mi(`v(T) = m/4`). Since #mi(`3 \nmid 4`) and #mi(`i`) is unramified at #mi(`3`), #mi(`T`) lies in a tame extension of #mi(`\mathbb{Q}_3(i)`) of ramification index dividing #mi(`4`). By Lemma 4.1, #mi(`v(\partial T) \ge m/4 - 1`). In #mi(`U^3(1 - T) = \pm i(1 + T)`), #mi(`1 - T`) and #mi(`U^3 \pm i`) are #mi(`3`)-adic units and #mi(`U \equiv \pm i \not\equiv 1 \pmod{\mathfrak{m}}`), so #mi(`3U^2(1-T)\partial U - (U^3 \pm i)\partial T \mp (1+T)\partial i \in \mathcal{O}_{\mathbb{C}_3}`) gives #mi(`v(\partial U) \ge m/4 - 2`). By Eq. (6.2), #mi(`\ell = 3/2 - m/4`), giving #mi(`\ell = 5/4`) (#mi(`m = 1`)) and #mi(`\ell = 1`) (#mi(`m = 2`)). Lemma 5.2 yields #mi(`\lambda_v \le -O_{X,3}(\ell) = \ell/2 - 1/9`), i.e. #mi(`37/72`) (#mi(`m = 1`)) and #mi(`7/18`) (#mi(`m = 2`)).

- *Case (B3) (#mi(`v(A) = 1`)):* Since #mi(`t^4 = 1 - A/C \equiv 1 \pmod 3`) and #mi(`4 \in \mathbb{Z}_3^\times`), Hensel's lemma lifts the four simple roots #mi(`1, -1, i, -i`) in the unramified extension #mi(`\mathbb{Q}_3(i)`), each accounting for #mi(`1/4`) of the fibre.
  1. _Half 1 (#mi(`t \equiv \pm 1`), 2 quarters):_ By `beal_atg.pdf` Section 6.3 ("Zero-weight tests on both covers", p. 29), #mi(`U_0 \equiv 0`), #mi(`e(U) = 0`), and #mi(`v(\partial s) \ge -\max(1/2, 3/2 - 1/3) = -7/6`), so #mi(`g_v + e \ge O_{X,3}(7/6) = 1/9 - 7/12 = -17/36`).
  2. _Quarter #mi(`j = 1`) (#mi(`t \equiv +i`)):_ Here #mi(`U^3 = -1 + q_1`) with #mi(`q_1 \in \mathbb{Z}_3[i]`) unramified of valuation #mi(`1`). Writing #mi(`-U = 1 + \pi`) gives #mi(`\pi^3 + 3\pi^2 + 3\pi = -q_1`), so #mi(`v(U + 1) = 1/3`). Thus #mi(`U \equiv -1 \not\equiv 1`) (#mi(`e(U) = 0`)). Applying Lemma 4.1 to #mi(`U^3 + 1 - q_1 = 0`) (with #mi(`\partial q_1 \in \mathcal{O}_{\mathbb{C}_3}`)) gives #mi(`3U^2\partial U \in \mathcal{O}_{\mathbb{C}_3}`), hence #mi(`v(\partial U) \ge -1`). Eq. (6.2) gives #mi(`v(\partial s) \ge \min(-1/2, -1 + 1/2) = -1/2`), so #mi(`g_v + e \ge O_{X,3}(1/2) = -5/36`).
  3. _Quarter #mi(`j = 0`) (#mi(`t \equiv -i`)):_ Here #mi(`U^3 = 1 + q_0`) with #mi(`q_0 \in \mathbb{Z}_3[i]`) unramified of valuation #mi(`1`), so #mi(`v(U - 1) = 1/3`) and #mi(`v(\partial U) \ge -1`). By the definition of #mi(`e(U)`) (`beal_atg.pdf` p. 10), *#mi(`e(U) = \min(1/2, v(1 - U)) = 1/3`)*. In #mi(`L(U) = (1 - U, \zeta^2(1 - U) + \rho)`), dividing by #mi(`1 - U`) (of minimum valuation #mi(`1/3`)) gives the integral chart coordinate #mi(`s = \zeta^2 + s_0`) where #mi(`s_0 = \rho/(1 - U)`) has #mi(`v(s_0) = 1/2 - 1/3 = 1/6 > 0`). Applying the polynomial rule of Lemma 4.1 to #mi(`Q(s_0, U, \rho) = s_0(1 - U) - \rho = 0`) (all integral, #mi(`v(\partial\rho) \ge -1/2`)):
     #mitex(`(1 - U)\partial s_0 - s_0\partial U - \partial\rho \in \mathcal{O}_{\mathbb{C}_3} \implies v((1 - U)\partial s_0) \ge \min(0, \tfrac{1}{6} - 1, -\tfrac{1}{2}) = -\frac{5}{6},`)
     hence #mi(`v(\partial s_0) \ge -5/6 - 1/3 = -7/6`) and #mi(`v(\partial s) \ge -7/6`). Thus #mi(`g_v + e(U) \ge O_{X,3}(7/6) + 1/3 = -17/36 + 12/36 = -5/36`).

  Averaging all four quarters: #mi(`\overline{g_v} + \overline{e} \ge \frac{1}{4}(-17/36 - 17/36 - 5/36 - 5/36) = -11/36`), hence #mi(`\lambda_v \le G + 11/36`).

- *Case (B4) (#mi(`v(A) = 2`)):*
  1. _Half 1 (#mi(`t \equiv \pm 1`)):_ By Section 6.3 (p. 29), #mi(`\ell = 3/2 - 2/3 = 5/6`), giving #mi(`g_v + e \ge O_{X,3}(5/6) = 1/9 - 5/12 = -11/36`).
  2. _Half 2 (#mi(`t \equiv \pm i`)):_ Since #mi(`b = m = 2 \ge 3/2`) and #mi(`q_j \in \mathbb{Q}_3(i) \subset \mathbb{Q}_3(i, \rho)`) (tame ramification index #mi(`h = 2`)), Lemma 6.3 applies directly! For #mi(`j = 0`): #mi(`c = 1/2, d = -1/2, e = 1/2`); Lemma 5.2 at zero weight gives #mi(`g_v + e \ge O_{X,3}(1/2) + 1/2 = -5/36 + 18/36 = +13/36`). For #mi(`j = 1`): #mi(`c = 3/2, d = +1/2 \ge 0, e = 0`), giving #mi(`g_v + e \ge 0`).

  Averaging all four quarters: #mi(`\overline{g_v} + \overline{e} \ge \frac{1}{4}(-11/36 - 11/36 + 13/36 + 0) = -1/16`), hence #mi(`\lambda_v \le 2G + 1/16`). #mi(`\square`)


== Lemma C (Order-5 Rates & Cover #mi(`D`) at #mi(`p = 2, 3`) for #mi(`m \in \{1, 2\}`))

1. *Order-5 rates on #mi(`X`) and #mi(`D`):* Evaluating Eqs. (5.3) and (5.2) of `beal_atg.pdf` at rational weights certifies (to 50 digits):
   - On Cover #mi(`X`) (#mi(`c = 5, d = 4`), #mi(`w_0 = 59/25 = 2.36`), #mi(`w_1 = 9/5 = 1.80`)): #mi(`\frac{g_{X,0} + g_{X,1}}{20} = 0.110562138\dots > \mathbf{G(5) := 0.11056}`), with #mi(`\Delta_5 := G(5) - 1/12 = 0.02722666\dots < T_X - 1/12`). Moreover, replacing #mi(`G(4)`) by #mi(`G(5)`) preserves Lemma 6.2 at #mi(`v_2(A) \ge 3`) (since #mi(`3G(5) - 1/6 = 0.16501 < 1/6`) and #mi(`T_X > G(5)`)) and Lemma 6.5 at #mi(`v_3(A) \ge 5`) (since #mi(`5G(5) + 5/72 - 1/8 - 0.5115/4 - 2T_X = 0.136834 < 5/36`)), while at #mi(`v_3(A) \in \{3, 4\}`) the loss stays below #mi(`0.14825 < 37/72`).
   - On Cover #mi(`D`) (#mi(`c = 5/2, d = 3/2`), #mi(`w_0 = 21/20 = 1.05`)): #mi(`g_{D,0}/5 = 0.130924703\dots > \mathbf{G_0(5) := 0.13092} < T_0/2 = 0.146746`) _(the same Cover #mi(`D`) order-#mi(`5`) rate #mi(`0.13092`) was independently noted by Gauss-K, Dec 16, 2026)_. At #mi(`p = 3`), when #mi(`v_3(B) \ge 5`) with target #mi(`m G_0(5)`), Lemma 6.4 plus Lemma 5.1 gives #mi(`g_v + e \ge 1/2 - 7/78 + (m - 4)T_0/2`), hence worst-case loss at #mi(`m = 5`):
     #mitex(`\lambda_{3,D} \le 5 G_0(5) - \left(\frac{1}{2} - \frac{7}{78} + \frac{T_0}{2}\right) = 0.097598 < \mathbf{0.09760}.`)

2. *Cover #mi(`D`) at #mi(`p = 2`), #mi(`m \in \{1, 2\}`) (over #mi(`\mathbb{Z}`)):*
   - *#mi(`v_2(A) = 1`):* #mi(`r^2 = 1 + u`) (#mi(`v(u) = 1`)) gives #mi(`v(1 \pm r) = 1/2`), #mi(`b_2 = 1/2`), #mi(`v(\partial r) \ge -1`). Then #mi(`U^3(1 - r) = 1 + r`) (#mi(`U`) a unit, #mi(`U^3 + 1 = 2/(1-r)`) of val #mi(`1/2`)) gives #mi(`v(\partial U) \ge -1`), so #mi(`\ell = 1`). By Lemma 5.2 + Eq. (4.15) on #mi(`[1, 5/4)`), #mi(`g_v \ge -5/26 + 1/26 = -2/13`), hence #mi(`g_v + b_2/3 \ge -2/13 + 1/6 = \mathbf{+1/78}`) (a positive saving!).
   - *#mi(`v_2(A) = 2`):* #mi(`r^2 = 1 + 4a \implies r = 1 + 2z`) with #mi(`z^2 + z = a`) separable mod #mi(`2`), so #mi(`z`) and #mi(`1 + z`) are unramified units; #mi(`b_2 = 1`), #mi(`U`) lies in a tame field of ramification index dividing #mi(`3`), and the proof of Lemma 6.1 (p. 26) gives #mi(`g_v + b_2/3 \ge \mathbf{4/13}`) identically!
   - *#mi(`v_2(B) = 1`) or #mi(`v_2(C) = 1`):* Lemma 6.1 (p. 26) gives #mi(`b_2 = 0`), #mi(`c = 3/2, d = -1/2`). Exact analytical integration of #mi(`I(w) = \int_1^2 J_2(wu; \frac{3}{2}, -\frac{1}{2})\frac{du}{u^2} + \frac{1}{4}\int_1^{5/4} I_1(4wu; \frac{3}{2})\frac{du}{u^2}`) gives:
     - #mi(`j = 0`) (#mi(`2 \mid B`), #mi(`w = 11/25`)): #mi(`g_v \ge \mathbf{0.108786}`);
     - #mi(`j = 1`) (#mi(`2 \mid C`), #mi(`w = 0`)): #mi(`g_v \ge \mathbf{0}`).
   - *#mi(`v_2(B) = 2`) or #mi(`v_2(C) = 2`):* Since #mi(`z^2 = 4a`) (#mi(`a \in \mathbb{Z}_2^\times`)), Lemma 4.1 gives #mi(`\partial\log(z^2) \equiv 2/2 = 1 \equiv 0 \pmod{\mathcal{O}_{\mathbb{C}_2}}`), so #mi(`v(\partial\log z) \ge -1`), #mi(`v(\partial z) \ge 0`), and #mi(`v(\partial\log(U^3 - \epsilon)) \ge -1`)! Thus Eq. (6.1) sharpens #mi(`(c, d)`) from #mi(`(2, 0)`) to *#mi(`(c, d) = (2, 1)`)*! Exact analytical integration gives:
     - #mi(`j = 0`) (#mi(`2 \mid B`), #mi(`w = 22/25`)): #mi(`g_v \ge \mathbf{0.563726}`) (saving #mi(`\ge 0.3197`) against #mi(`2 G_0(4)`)!);
     - #mi(`j = 1`) (#mi(`2 \mid C`), #mi(`w = 0`)): #mi(`g_v \ge \mathbf{5/13} = 0.384615\dots`) (saving #mi(`\ge 0.2823`) against #mi(`2 G_1(4)`)!). #mi(`\square`)


== Lemma D (Cover #mi(`X`) at #mi(`p \ge 5`), #mi(`m \in \{1, 2, 3\}`))

For any prime #mi(`p \ge 5`) and any #mi(`m \in \{1, 2, 3\}`) with rate #mi(`G \in \{G(4), G(5)\}`), the local loss on Cover #mi(`X`) satisfies #mi(`\lambda_p \le \frac{4 - m}{8}`), both when #mi(`v_p(BC) = m`) and when #mi(`v_p(A) = m`).

_Proof._
- If #mi(`v_p(BC) = m \in \{1, 2, 3\}`): Lemma 5.3 (p. 24) already gives #mi(`v(\partial U) \ge m/4 - 1`), so #mi(`\ell = 1 - m/4`) and #mi(`\lambda_p \le -O_{X,p}(\ell) = \frac{4 - m}{8}`).
- If #mi(`v_p(A) = m \in \{1, 2, 3\}`): on Half 1 (#mi(`t \equiv \pm 1`)), #mi(`v(U_0^3) = m \implies v(\partial U_0) \ge m/3 - 1`), giving #mi(`g_v \ge -(3 - m)/6`). On Half 2 (#mi(`t \equiv \pm i`)), #mi(`(c, d) = (m, m - 1)`):
  - #mi(`m = 1`): #mi(`(c, d) = (1, 0)`) gives #mi(`g_v \ge 0`) at #mi(`w = 0`), so #mi(`\overline{g_v} \ge -1/6`) and #mi(`\lambda_p \le G + 1/6 \le 0.2773 < 3/8`).
  - #mi(`m = 2`): Eq. (5.3) with #mi(`(c, d) = (2, 1)`) at #mi(`w_0 = 21/25 = 0.84`) and #mi(`w_1 = 27/50 = 0.54`) gives #mi(`g_{X,0} = 0.4472316\dots > 0.44723`) and #mi(`g_{X,1} = 0.1915187\dots > 0.19151`), hence #mi(`\overline{g_v} \ge -\frac{1}{12} + \frac{0.44723 + 0.19151}{4} > 0.07635`) and #mi(`\lambda_p \le 2G - 0.07635 < 0.1448 < 1/4`).
  - #mi(`m = 3`): Lemma 5.3 gives #mi(`\overline{g_v} \ge 3 G(3)`), so #mi(`\lambda_p \le 3(G - G(3)) \le 0.0315 < 1/8`). #mi(`\square`)


= 3. Theorem 0: Explicit Polynomial Effective Height Bound

*Theorem 0.* _Let #mi(`T_1 + T_2 + T_3 = 0`) be a primitive sum of nonzero integers, #mi(`M = \max(|T_1|, |T_2|, |T_3|)`), and define its #mi(`4`)-full defect_
#mitex(`Q_4(T_1 T_2 T_3) := \prod_{\substack{p \text{ prime} \\ 1 \le v_p(T_1 T_2 T_3) \le 3}} p^{\,4 - v_p(T_1 T_2 T_3)}.`)
1. _Unconditionally,_
   #mitex(`M \ <\  2^{35.65} \cdot Q_4(T_1 T_2 T_3)^{5.218}.`)
   _In particular, for any finite set of primes #mi(`S`) and any primitive solution to #mi(`u_1 x^p + u_2 y^q = u_3 z^r`) with #mi(`u_i`) #mi(`S`)-units and #mi(`p, q, r \ge 4`),_
   #mitex(`\max(|u_1 x^p|, |u_2 y^q|, |u_3 z^r|) \ <\  2^{35.65} \cdot \Big(\prod_{p \in S} p\Big)^{15.654}.`)
2. _If every prime #mi(`p \notin S`) dividing #mi(`T_1 T_2 T_3`) satisfies #mi(`v_p(T_1 T_2 T_3) \ge 5`) (for instance #mi(`u_1 x^p + u_2 y^q = u_3 z^r`) with #mi(`p, q, r \ge 5`)), then_
   #mitex(`M \ <\  2^{31.37} \cdot \Big(\prod_{p \in S} p\Big)^{13.774},`)
   _and if no prime has #mi(`v_p(T_1 T_2 T_3) = 4`), then #mi(`M < 2^{31.37} \cdot Q_4(T_1 T_2 T_3)^{4.592}`)._

_Proof._ Put #mi(`A = \pm T_{\max}`) (#mi(`|A| = M`), #mi(`a_T = 1`)) in Eq. (1.1) on Cover #mi(`X`) with target #mi(`\gamma_v = G(k) v(A)`) (#mi(`k = 4`) or #mi(`5`)). By Lemma 7.2, #mi(`R_X^*(1, b, c) < 0.368`). Comparing Lemmas A, B, D, 6.2, and 6.5 against the baseline losses #mi(`\lambda_2^{(0)} = 1/6`), #mi(`\lambda_3^{(0)} = 5/36`), #mi(`\lambda_p^{(0)} = 0`) (#mi(`p \ge 5`)):
- At #mi(`p = 2`): #mi(`\lambda_2 - 1/6`) is #mi(`\le 13/24 - 1/6 = 3/8`) (#mi(`v_2 = 1`)), #mi(`\le 2G(k) - 1/6 < 2/8`) (#mi(`v_2 = 2`)), #mi(`\le 7/24 - 1/6 = 1/8`) (#mi(`v_2 = 3`)), and #mi(`\le 0`) (#mi(`v_2 \ge 4`)).
- At #mi(`p = 3`): #mi(`\lambda_3 - 5/36`) is #mi(`\le 37/72 - 5/36 = 3/8`) (#mi(`v_3 = 1`)), #mi(`\le 7/18 - 5/36 = 2/8`) (#mi(`v_3 = 2`)), #mi(`\le 0`) for #mi(`k = 4`) and #mi(`< 0.0094 < 1/8`) for #mi(`k = 5`) (#mi(`v_3 = 3`)), #mi(`\le 0`) for #mi(`k = 4`) and #mi(`< 0.0037 < 3/8`) for #mi(`k = 5`) (#mi(`v_3 = 4`), by Lemma C(1)), and #mi(`\le 0`) for #mi(`v_3 \ge k`).
- At #mi(`p \ge 5`): #mi(`\lambda_p \le (4 - m)/8`) for #mi(`m \in \{1, 2, 3\}`) by Lemma D, and #mi(`\le 0`) for #mi(`v_p \ge k`) (with #mi(`v_p = 4`) contributing at most #mi(`4(G(5) - G(4)) < 0.0131 < 3/8`) for #mi(`k = 5`)).

Thus #mi(`\Delta_k H < B_0 + \frac{1}{8}\log Q_4`) (plus at most #mi(`\frac{3}{8}\sum_{p \in S}\log p`) in the general #mi(`S`)-unit form), where #mi(`B_0 = 0.368 + (\frac{1}{4} + \frac{5}{36})\log 3 - 0.31891 + \frac{1}{6}\log 2 = 0.5918527\dots`). Dividing by #mi(`\Delta_4 = 0.10729 - 1/12`) gives #mi(`B_0/\Delta_4 = 24.7051 < 35.65\log 2`) and #mi(`\frac{1}{8\Delta_4} = 5.21775 < 5.218`) (#mi(`3/(8\Delta_4) = 15.6533 < 15.654`)). Dividing by #mi(`\Delta_5 = 0.11056 - 1/12`) gives #mi(`B_0/\Delta_5 = 21.7380 < 31.37\log 2`) and #mi(`\frac{1}{8\Delta_5} = 4.59109 < 4.592`) (#mi(`3/(8\Delta_5) = 13.7733 < 13.774`)). #mi(`\square`)


= 4. Complete Resolutions of Open Generalized Fermat–Beal Families

== Theorem 1 (#mi(`S = \{2\}`), all #mi(`p, q, r \ge 4`))

_For every integer #mi(`m \ge 0`) and all integers #mi(`p, q, r \ge 4`), the only solution in pairwise coprime positive integers #mi(`(x, y, z)`) to #mi(`\pm 2^m x^p \pm y^q \pm z^r = 0`) is #mi(`1^p + 1^q = 2^1 \cdot 1^r`)._

_Proof._
1. If #mi(`m = 0`), this is Beal's conjecture (`beal_atg.pdf` Theorem 1.1).
2. If #mi(`m \ge 3`) or #mi(`2 \mid x`), then #mi(`v_2(2^m x^p) \ge 3`), so all three terms are #mi(`3`)-full and no prime #mi(`p' \ge 5`) has order #mi(`3`) in any term, contradicting `beal_atg.pdf` Corollary 7.3.
3. Thus #mi(`m \in \{1, 2\}`) and #mi(`2 \nmid x`). By primitivity, #mi(`2 \nmid y`) and #mi(`2 \nmid z`) (otherwise #mi(`2^4 \mid y^q`) and #mi(`2 \mid z \implies 2^4 \mid 2^m x^p \implies 2 \mid x`)). Measuring the largest term on Cover #mi(`X`) with Lemma A gives worst-case (#mi(`v_2(BC) = 1`), #mi(`\lambda_2 \le 13/24`)):
   #mitex(`H < \frac{0.368 + (\frac{1}{4} + \frac{5}{36})\log 3 - 0.31891 + \frac{13}{24}\log 2}{0.10729 - 1/12} = 35.5551\dots \implies M < 2^{51.296} < 2^{52}.`)
4. In every sign choice, #mi(`2^m x^p = |y^q \pm z^r|`) with #mi(`y^q, z^r \le M < 2^{52}`) odd #mi(`\ge 4`)-th powers. Exhaustive search over all #mi(`5{,}095`) distinct odd #mi(`\ge 4`)-th powers #mi(`\le 2^{52}`) returns solely #mi(`1 + 1 = 2^1 \cdot 1`). #mi(`\square`)


== Theorem 2 (#mi(`x^3 + y^3 = 2^m z^k`), all #mi(`m \ge 0`), all #mi(`k \ge 3`))

_For every integer #mi(`m \ge 0`) and every integer #mi(`k \ge 3`), the only solution in pairwise coprime nonzero integers #mi(`(x, y, z)`) with #mi(`z > 0`) to #mi(`x^3 + y^3 = 2^m z^k`) is #mi(`(x, y, z, m) = (1, 1, 1, 1)`)._

_Proof._ If #mi(`m = 0`), this is Beal's conjecture (`beal_atg.pdf` Theorem 1.1). Assume #mi(`m \ge 1`); by primitivity, #mi(`x, y`) are both odd. Every integer #mi(`k \ge 3`) is divisible by #mi(`3`), by #mi(`4`), or by an odd prime #mi(`p \ge 5`), so it suffices to solve #mi(`k \in \{3, 4\} \cup \{\text{primes } p \ge 5\}`).

- *Case #mi(`k = 3`):* Write #mi(`m = 3q + r`) (#mi(`r \in \{0, 1, 2\}`)) and set #mi(`Z = 2^q z`). Then #mi(`x^3 + y^3 = 2^r Z^3`). For #mi(`r = 0`), Euler (1770, FLT #mi(`n = 3`)) gives no nonzero solutions; for #mi(`r = 1`), Euler (1770) gives only #mi(`(x, y, Z) = (1, 1, 1)`) (hence #mi(`m = 1, z = 1`)); for #mi(`r = 2`), Legendre (1798; also Selmer 1951) gives no nonzero solutions.
- *Case #mi(`k = 4`):* Write #mi(`m = 4q + r`) (#mi(`r \in \{0, 1, 2, 3\}`)), #mi(`Z = 2^q z`), so #mi(`x^3 + y^3 = 2^r Z^4`).
  - #mi(`r = 0`): Bruin (2000, _Math. Comp._ 69, Thm. 1) proves #mi(`x^3 + y^3 = Z^4`) has no nonzero coprime solutions.
  - #mi(`r \in \{1, 2, 3\}`): Factor #mi(`(x + y)(x^2 - xy + y^2) = 2^r Z^4`) with #mi(`g = \gcd(x + y, x^2 - xy + y^2) \in \{1, 3\}`) and #mi(`x^2 - xy + y^2`) odd. Write #mi(`x - y = 2 w_1`) and use #mi(`4(x^2 - xy + y^2) - (x + y)^2 = 12 w_1^2`).
    - _Subcase #mi(`g = 1`) (#mi(`j = 0`)):_ #mi(`x + y = 2^r u^4`), #mi(`x^2 - xy + y^2 = v^4`) (#mi(`v`) odd), giving #mi(`v^4 - 2^{2r - 2} u^8 = 3 w_1^2`). Modulo #mi(`8`), #mi(`v^4 \equiv 1`) and #mi(`3 w_1^2 \in \{0, 3, 4\}`): for #mi(`r = 2`) the LHS lies in #mi(`\{1, 5\} \pmod 8`), and for #mi(`r = 3`) the LHS is #mi(`1 \pmod 8`) — *both impossible mod #mi(`8`)!* For #mi(`r = 1`), #mi(`v^4 - u^8 = 3 w_1^2`) maps via #mi(`(X, Y) = (3v^2/u^4, 9v w_1/u^6)`) to the congruent-number elliptic curve #mi(`Y^2 = X^3 - 9X`) (#mi(`n = 3`) is not congruent, Fermat\/Euler), whose only rational points are #mi(`\{\mathcal{O}, (0,0), (\pm 3, 0)\}`), forcing #mi(`w_1 = 0 \implies x = y = 1, Z = 1, m = 1`).
    - _Subcase #mi(`g = 3`) (#mi(`j = 1`)):_ #mi(`x + y = 27 \cdot 2^r u^4`), #mi(`x^2 - xy + y^2 = 3 v^4`), giving #mi(`v^4 - 243 \cdot 2^{2r - 2} u^8 = w_1^2`). Modulo #mi(`8`), #mi(`r = 1`) with #mi(`u`) odd gives #mi(`6 \pmod 8`) and #mi(`r = 2`) with #mi(`u`) odd gives #mi(`5 \pmod 8`) (neither a square), forcing #mi(`u`) even for #mi(`r \in \{1, 2\}`), so #mi(`v_2(x + y) \ge 5`) for #mi(`r \in \{1, 2\}`) and #mi(`v_2(x + y) \ge 3`) for #mi(`r = 3`). In #mi(`\mathbb{E} = \mathbb{Z}[\zeta]`), set #mi(`A = (x + y)/\rho`), #mi(`B = \zeta(x + \zeta y)/\rho`), #mi(`C = \zeta^2(x + \zeta^2 y)/\rho`); then #mi(`A + B + C = 0`) is primitive in #mi(`\mathbb{E}`), #mi(`\mathrm{ord}_\rho(A) = 5 + 8 v_3(u) \ge 5 \ge 4`), #mi(`v_2(B) = v_2(C) = 0`), and all primes above #mi(`p > 3`) have order #mi(`\ge 4`). By `beal_atg.pdf` Theorem 1.3 (#mi(`r = 1, 2`), where #mi(`v_2(A) \ge 5`)) and Lemma 6.2 (#mi(`r = 3`), where #mi(`v_2(A) \ge 3`), #mi(`\lambda_2 \le 7/24`)), #mi(`M = \max(|A|, |B|) < 2^{54.16}`) (#mi(`r = 1, 2`)) and #mi(`M < 2^{59.375}`) (#mi(`r = 3`)), bounding #mi(`u \le 5077, 4270, 8839`) respectively. (Moreover, for #mi(`r = 1, 3`), #mi(`(X, Y) = (v^2/(9u^4), v w_1/(27u^6))`) or #mi(`(v^2/(36u^4), v w_1/(216u^6))`) lies on #mi(`E_1: y^2 = x^3 - 3x`), which has rank #mi(`0`) by elementary #mi(`2`)-isogeny descent mod #mi(`16`) and mod #mi(`9`); only #mi(`r = 2`) maps to the rank-#mi(`1`) curve #mi(`y^2 = x^3 - 12x`) and genuinely requires ATG.) Factoring #mi(`(v^2 - w_1)(v^2 + w_1) = 243 \cdot 2^{2r-2} u^8`) across all #mi(`u`) up to these bounds (#mi(`0.67\text{ s}`)) yields *zero* solutions.
- *Case #mi(`k = p \ge 5`) prime:* In #mi(`\mathbb{E} = \mathbb{Z}[\zeta]`), let #mi(`j \in \{0, 1\}`) with #mi(`j = 1 \iff 3 \mid x + y`), and set #mi(`A_0 = (x + y)/\rho^j`), #mi(`B_0 = \zeta(x + \zeta y)/\rho^j`), #mi(`C_0 = \zeta^2(x + \zeta^2 y)/\rho^j`). Then #mi(`A_0 + B_0 + C_0 = 0`) is primitive in #mi(`\mathbb{E}`), every prime above #mi(`p' > 3`) has order divisible by #mi(`p \ge 5`), #mi(`v_\rho(A_0) \in \{0\} \cup [2p - 2, \infty)`) (hence #mi(`\ge 4`) when positive), #mi(`v_2(B_0) = v_2(C_0) = 0`), and #mi(`v_2(A_0) = m_{\mathrm{eff}} \ge m \ge 1`).
  Applying Eq. (1.1) on Cover #mi(`X`) over #mi(`\mathbb{E}`) (#mi(`R_X^*(1,1,1) < 0.4008`), #mi(`\lambda_3 \le 7/18`) by Lemma 6.5, and #mi(`\lambda_2 \le 13/24`) by Lemma A for all #mi(`m_{\mathrm{eff}} \ge 1`)):
  #mitex(`H < \frac{0.4008 + (\frac{1}{4} + \frac{7}{18})\log 3 - 0.31891 + \frac{13}{24}\log 2}{0.10729 - 1/12} = 48.3889\dots \implies M < 2^{69.811} < 2^{70}.`)
  Since #mi(`\gcd(p, 3) = 1`), every unit of #mi(`\mathbb{E}`) is a #mi(`p`)-th power, so #mi(`B_0 = \alpha^p`) for some #mi(`\alpha \in \mathbb{E}`) coprime to #mi(`6`). Because #mi(`2 \mid (x + y) \implies \alpha^p \equiv \overline{\alpha}^p \pmod{2\mathbb{E}}`) and #mi(`\gcd(p, |\mathbb{F}_4^\times|) = 1`), we get #mi(`\alpha \equiv \overline{\alpha} \pmod{2\mathbb{E}}`), hence #mi(`\alpha = u_e + v_e\rho`) with #mi(`u_e, v_e \in \mathbb{Z}`) of opposite parity, #mi(`\gcd(u_e, v_e) = 1`), and #mi(`3 \nmid u_e`). If #mi(`N(\alpha) = u_e^2 + 3v_e^2 = 1`), then #mi(`x^2 - xy + y^2 \in \{1, 3\}`), yielding solely #mi(`(1, 1, 1, 1)`). Otherwise #mi(`N(\alpha) \ge 7`), so #mi(`7^{p/2} \le |B_0| < 2^{69.81} \implies p \le 47`). Writing #mi(`(u_e + v_e\rho)^p = R + I\rho`):
  - For #mi(`j = 0`): #mi(`|x + y| = 2|R| = 2|u_e|\cdot |Q_0(u_e, v_e)|`) with #mi(`\gcd(u_e, Q_0) \mid p`) and #mi(`v_p(Q_0) = 1`) whenever #mi(`p \mid u_e`), forcing #mi(`|u_e| = 2^a (1 \text{ or } p^{p-1}) t^p`).
  - For #mi(`j = 1`): #mi(`|x + y| = 6|I| = 6|v_e|\cdot |Q_1(u_e, v_e)|`) with #mi(`\gcd(v_e, Q_1) \mid p`), #mi(`3 \nmid Q_1`), and #mi(`v_3(3|x + y|) \equiv 0 \pmod p`), forcing #mi(`|v_e| = 2^a 3^{p-2} (1 \text{ or } p^{p-1}) t^p`) (already empty for all #mi(`p \ge 11`)).

  Exhaustive verification of all #mi(`147{,}473`) valid #mi(`(p, u_e, v_e)`) triples (#mi(`96{,}114`) for #mi(`j = 0`), #mi(`51{,}359`) for #mi(`j = 1`)) across all primes #mi(`5 \le p \le 47`) (#mi(`1.75\text{ s}`)) finds *zero* nontrivial solutions. #mi(`\square`)

#note("Note")[
*Exact Obstruction for #mi(`x^3 + 2 y^3 = z^k`).* Theorem 2 solves the #mi(`x^3 + y^3 = 2^m z^k`) half of Ratcliffe–Grechuk's p. 7 conjecture (#mi(`abc = 2`), #mi(`\min(p,q,r) \ge 3`)). The companion family #mi(`x^3 + 2 y^3 = z^k`) factors over the real cubic field #mi(`\mathbb{Q}(\sqrt[3]{2})`) (unit rank #mi(`1`)), whose Galois closure #mi(`\mathbb{Q}(\sqrt[3]{2}, \zeta_3)`) has unit rank #mi(`2`): when #mi(`x \approx -\sqrt[3]{2} y`), the real conjugate #mi(`|x + \sqrt[3]{2} y|`) is tiny while the complex conjugates have size #mi(`\approx M_1`), making #mi(`\frac{1}{3}\log|z^k| \ll \log M_1`) and obstructing a uniform Cover #mi(`X`) height bound. Thus #mi(`x^3 + 2 y^3 = z^k`) remains genuinely open.
]


== Theorem 3 (#mi(`S = \{3\}`), all #mi(`p, q, r \ge 4`))

_For every integer #mi(`b \ge 0`) and all integers #mi(`p, q, r \ge 4`), the equation #mi(`\pm 3^b x^p \pm y^q \pm z^r = 0`) has no solutions in pairwise coprime positive integers #mi(`(x, y, z)`)._

_Proof._ #mi(`b = 0`) is Beal; #mi(`b \ge 3`) or #mi(`3 \mid x`) is impossible by `beal_atg.pdf` Corollary 7.3. Thus #mi(`b \in \{1, 2\}`) and #mi(`3 \nmid x y z`). Measuring the largest term on Cover #mi(`X`) with Lemma B (#mi(`\lambda_3 \le 37/72`), #mi(`\lambda_2 \le 1/6`) since #mi(`v_2 \neq 3`)):
#mitex(`H < \frac{0.368 + (\frac{1}{4} + \frac{37}{72})\log 3 - 0.31891 + \frac{1}{6}\log 2}{0.10729 - 1/12} = 41.9020 \implies M < 2^{60.452} < 2^{61}.`)
In every sign choice, #mi(`3^b x^p = |y^q \pm z^r|`) with #mi(`y^q, z^r \le 2^{61}`) coprime to #mi(`3`). Exhaustive C verification (`verify_S3.c`, #mi(`30{,}260`) unique #mi(`\ge 4`)-th powers coprime to #mi(`3`) up to #mi(`2^{61}`), #mi(`8.00\text{ s}`)) finds *zero* primitive solutions. #mi(`\square`)


== Theorem 4 (#mi(`S = \{2, 3\}`), #mi(`S = \{5\}`), and #mi(`S = \{7\}`), all #mi(`p, q, r \ge 5`))

_Let #mi(`p, q, r \ge 5`) be integers, and call a solution #mi(`\pm T_1 \pm T_2 \pm T_3 = 0`) *primitive* when the full terms (including their #mi(`S`)-unit coefficients) satisfy #mi(`\gcd(T_1, T_2, T_3) = 1`)._
1. _For all integers #mi(`a_i, b_i \ge 0`), the only primitive positive integer solutions to #mi(`\pm 2^{a_1} 3^{b_1} x^p \pm 2^{a_2} 3^{b_2} y^q \pm 2^{a_3} 3^{b_3} z^r = 0`) (with #mi(`\gcd(T_1, T_2, T_3) = 1`)) are the four classical #mi(`S`)-unit identities with #mi(`x = y = z = 1`): #mi(`1 + 1 = 2`), #mi(`2 + 1 = 3`), #mi(`3 + 1 = 4`), and #mi(`8 + 1 = 9`)._
2. _For every integer #mi(`c \ge 0`), neither #mi(`\pm 5^c x^p \pm y^q \pm z^r = 0`) nor #mi(`\pm 7^c x^p \pm y^q \pm z^r = 0`) has any primitive positive integer solution (#mi(`\gcd(T_1, T_2, T_3) = 1`))._

_Proof._ By Theorem 0(2) (using #mi(`G(5) = 0.11056`), #mi(`\Delta_5 = 0.0272266\dots`) and checking all valuations at #mi(`p \in S`), including #mi(`v_3(A) \in \{3, 4\}`) where #mi(`\lambda_3 \le 0.1483 < 37/72`)):
- #mi(`S = \{2, 3\}`): #mi(`H < 46.4163 \implies M < 2^{66.965} < 2^{67}`).
- #mi(`S = \{5\}`): #mi(`c = 0`) is Beal; #mi(`c \ge 3`) or #mi(`5 \mid x`) is killed by Corollary 7.3 (at most one term can have a prime #mi(`\ge 5`) of order #mi(`3`)); for #mi(`c \in \{1, 2\}`), #mi(`H < 43.9052 \implies M < 2^{63.342} < 2^{64}`).
- #mi(`S = \{7\}`): #mi(`c \in \{1, 2\}`) gives #mi(`H < 48.5395 \implies M < 2^{70.028} < 2^{71}`).

Exhaustive 128-bit C verification (128-bit C):
- #mi(`S = \{5\}`) (#mi(`7{,}847`) powers #mi(`\le 2^{64}`), #mi(`9.02\text{ s}`)): *0* hits.
- #mi(`S = \{7\}`) (#mi(`20{,}959`) powers #mi(`\le 2^{71}`), #mi(`38.42\text{ s}`)): *0* hits.
- #mi(`S = \{2, 3\}`) (#mi(`4{,}824`) powers coprime to #mi(`6`) and #mi(`35{,}095`) values #mi(`2^a x^p \le 2^{67}`), both topologies checked, #mi(`11.36\text{ s}`)): *only* #mi(`1 + 1 = 2`), #mi(`2 + 1 = 3`), #mi(`4 - 1 = 3`), #mi(`8 + 1 = 9`). #mi(`\square`)


== Theorem 5 (One Cube with #mi(`S = \{2\}`): #mi(`\pm 2^m x^p \pm y^q \pm z^3 = 0`))

_Consider #mi(`\pm T_1 \pm T_2 \pm T_3 = 0`) in pairwise coprime positive integers, where #mi(`T_1, T_2, T_3`) are #mi(`x^p, y^q, z^3`) with one term multiplied by #mi(`2^m`) (#mi(`m \ge 0`))._
1. _For every #mi(`m \ge 2`) and all #mi(`p, q \ge 4`) (including #mi(`4 x^4 \pm y^4 = z^3`) and #mi(`x^4 \pm y^4 = 4 z^3`)), there are *no* primitive positive integer solutions._
2. _For #mi(`m = 1`) and all #mi(`p, q \ge 4`) with #mi(`\max(p, q) \ge 5`), the *only* primitive positive integer solution is #mi(`1^p + 1^q = 2 \cdot 1^3`)._

_Proof._ If #mi(`m \ge 3`) or #mi(`2 \mid x y z`), all three terms are #mi(`3`)-full and at most one term (#mi(`z^3`)) has a prime #mi(`\ge 5`) of order #mi(`3`), contradicting `beal_atg.pdf` Corollary 7.3. Thus #mi(`m \in \{1, 2\}`) and #mi(`2 \nmid x y z`). Let #mi(`a_3 = |T_3|/M`).

- *Part 1 (#mi(`m = 2`), all #mi(`p, q \ge 4`)):*
  - If #mi(`a_3 \le 1/2`): apply Cover #mi(`D`) with #mi(`A = \pm T_3`), putting the larger of #mi(`T_1, T_2`) in position #mi(`B`) (rate #mi(`G_0(4)`)) and the smaller in #mi(`C`) (rate #mi(`G_1(4)`), losing at most #mi(`G_1(4)\log 2`)). By Lemma C(2), #mi(`\lambda_{2,D} \le \max(-4/13, 2G_0(4) - 0.563726, 2G_1(4) - 5/13) = 2G_1(4) - 5/13 = -0.282375`). Thus
    #mitex(`H < \frac{0.313 + (\frac{1}{4} + \frac{7}{78})\log 3 - 0.256040 + (3 G_1(4) - \frac{5}{13})\log 2}{G_0(4) + G_1(4) - 1/6} = 41.8902 \implies M < 2^{60.435} < 2^{61}.`)
  - If #mi(`a_3 \ge 1/2`): measure #mi(`T_3`) on Cover #mi(`X`) at rate #mi(`G(3) = 0.10009`) (zero loss at #mi(`p > 3`) since #mi(`T_1, T_2`) are #mi(`4`)-full; #mi(`\lambda_3 \le 5/36`) by Lemma 6.5; #mi(`\lambda_2 \le \max(1/6, 2G(3)) = 2G(3)`) by Lemma A). Thus
    #mitex(`H < \frac{0.3652 + G(3)\log 2 + (\frac{1}{4} + \frac{5}{36})\log 3 - 0.31891 + 2G(3)\log 2}{G(3) - 1/12} = 40.6799 \implies M < 2^{58.689} < 2^{61}.`)
  Exhaustive C verification (`verify_cube_m2_and_235.c`, #mi(`22{,}695`) odd #mi(`\ge 4`)-th powers #mi(`\le 2^{61}`), all placements #mi(`|4u \pm v| = z^3`) and #mi(`|u \pm v| = 4z^3`), #mi(`9.99\text{ s}`)) finds *zero* solutions.

- *Part 2 (#mi(`m = 1`), #mi(`p \ge 5, q \ge 4`)):*
  - If #mi(`a_3 \le 1/2`): apply Cover #mi(`D`) with #mi(`A = \pm T_3`), #mi(`B = \pm T_1`) (rate #mi(`G_0(5) = 0.13092`)), #mi(`C = \pm T_2`) (rate #mi(`G_1(4) = 0.05112`)). By Lemma C(1–2), #mi(`\lambda_{3,D} \le 0.09760`) and #mi(`\lambda_{2,D} \le G_1(4)`) (losing at most #mi(`G_0(5)\log 2`) when #mi(`|T_1| < |T_2|`)):
    #mitex(`H < \frac{0.313 + (\frac{1}{4} + 0.09760)\log 3 - 0.256040 + (G_1(4) + G_0(5))\log 2}{G_0(5) + G_1(4) - 1/6} = 36.7531 \implies M < 2^{53.024}.`)
  - If #mi(`a_3 \ge 1/2`): measure #mi(`T_3`) on Cover #mi(`X`) at rate #mi(`G(3)`). By Lemma A:
    - If #mi(`2 \mid T_1`) or #mi(`2 \mid T_2`) (#mi(`\lambda_2 \le 13/24`)): #mi(`H < 54.8056 \implies M < 2^{79.068} < 2^{80}`).
    - If #mi(`2 \mid T_3`) (#mi(`\lambda_2 \le G(3) + 1/3`)): #mi(`H < 50.3282 \implies M < 2^{72.609} < 2^{73}`).
  Exhaustive OpenMP C verification (`verify_543_m1.c`, #mi(`40{,}176`) odd #mi(`\ge 5`)-th powers and #mi(`563{,}896`) odd #mi(`\ge 4`)-th powers #mi(`\le 2^{80}`), #mi(`253.22\text{ s}`) across 4 threads) checks all three placements #mi(`|2u \pm v| = z^3`), #mi(`|u \pm 2v| = z^3`), #mi(`|u \pm v| = 2z^3`) and finds *only* #mi(`1 + 1 = 2 \cdot 1^3`). #mi(`\square`)

#note("Tip")[
Together with Beal (#mi(`m = 0`)), Bennett–Vatsal–Yazdani (#mi(`x^4 + y^4 = 2z^3`)), \[148\] (#mi(`x^4 - y^4 = 2z^3`)), and Söderlund 2017 (#mi(`x^4 + 2y^4 = z^3`), only #mi(`(\pm 3, \pm 5, 11)`)), Theorem 5 reduces the entire one-cube #mi(`S = \{2\}`) family for #mi(`p, q \ge 4`) to the *single* remaining quartic #mi(`2 x^4 - y^4 = z^3`) (Ratcliffe–Grechuk Table 2.2).
]


== Theorem 6 (Complete Resolution of #mi(`2 x^5 + 3 y^5 = 5 z^5`), MathOverflow \#481127 \/ Left to Solve `mo-481127`)

_The only primitive nonzero integer solutions (#mi(`\gcd(x, y, z) = 1`), #mi(`xyz \neq 0`)) to_
#mitex(`2 x^5 + 3 y^5 = 5 z^5`)
_are #mi(`(x, y, z) = \pm(1, 1, 1)`)._

_(Context: Among #mi(`a x^5 + b y^5 = c z^5`) with #mi(`a, b, c > 0`), #mi(`(2, 3, 5)`) is the smallest triple for which all three genus-#mi(`2`) quotient curves #mi(`Y^2 = -24 X^5 + 25`), #mi(`Y^2 = -40 X^5 + 9`), #mi(`Y^2 = 15 X^5 + 1`) have Jacobian rank #mi(`\ge 2`) (ranks #mi(`3, 2, 2`)), blocking standard Chabauty and Mordell–Weil sieves; listed as open on MathOverflow \#481127 and Left to Solve `mo-481127` with difficulty 85\/100.)_

_Proof._ Primitivity forces #mi(`2 \nmid y z`), #mi(`3 \nmid x z`), #mi(`5 \nmid x y`). Checking all three choices of largest term #mi(`A \in \{2 x^5, 3 y^5, 5 z^5\}`) with #mi(`G(5) = 0.11056`) and Lemmas A, B, D gives:
  - #mi(`A = 2 x^5`) largest (#mi(`\lambda_2 \le G(5) + 1/3`), #mi(`\lambda_3 \le 37/72`), #mi(`\lambda_5 \le 3/8`)): #mi(`H < 66.0945 \implies M < 2^{95.355}`);
  - #mi(`A = 3 y^5`) largest (#mi(`\lambda_3 \le G(5) + 11/36`), #mi(`\lambda_2 \le 13/24`), #mi(`\lambda_5 \le 3/8`)): #mi(`H < 64.6384 \implies M < 2^{93.254}`);
  - #mi(`A = 5 z^5`) largest (#mi(`\lambda_5 \le G(5) + 1/6`), #mi(`\lambda_2 \le 13/24`), #mi(`\lambda_3 \le 37/72`)): #mi(`H < 62.8040 \implies M < 2^{90.608}`).

  Thus #mi(`M < 2^{95.355}`), which (taking WLOG #mi(`z > 0`)) forces #mi(`1 \le z \le (2^{95.355}/5)^{1/5} < 399{,}162`) and #mi(`1 \le |y| \le (2^{95.355}/3)^{1/5} < 442{,}098`). Our exhaustive search checks the strictly larger box #mi(`1 \le z \le 434{,}250`) and #mi(`1 \le |y| \le 481{,}000`) (covering all #mi(`M \le 2^{95.96}`)), using exact CRT bucketing modulo #mi(`(2, 5, 11, 31)`) (where #mi(`y^5 \bmod 25`) depends only on #mi(`y \bmod 5`)) plus exact mod-#mi(`41`) and mod-#mi(`61`) filters and exact 128-bit monotonic 5th-root testing (`verify_235_omp.c`, #mi(`30.42\text{ s}`) on 4 threads; independently reproduced up to #mi(`437{,}000 \times 484{,}000`) with UBSan), returning *solely* #mi(`2(1)^5 + 3(1)^5 = 5(1)^5`). #mi(`\square`)

*Remark 6.1 (Independent ATG reproofs of #mi(`x^5 + y^5 = c z^5`) for #mi(`c \in \{68, 74, 87, 88\}`)).* The same Cover #mi(`X`) method yields rapid independent reproofs that #mi(`x^5 + y^5 = c z^5`) has no primitive nonzero solutions for #mi(`c = 88`) (#mi(`\iff 4x^5 + 4y^5 = 11z^5`), already proved via the modular method by Grechuk–Go–Eisenberg, Hexagon `2610.00531v3`, Nov. 2026, Thm. 7.10.1) and #mi(`c \in \{68, 74, 87\}`) (already proved by Halberstadt–Kraus 2004). Specifically, Lemmas A, B, D give #mi(`M < 2^{83.601}, 2^{87.659}, 2^{116.886}, 2^{120.102}`) respectively; factoring #mi(`x^5 + y^5 = s\,\Phi_5(x, y)`) with #mi(`16\,\Phi_5 = 5(d^2 + s^2)^2 - 4s^4`) (`verify_x5_y5_cz5.c`, #mi(`0.04\text{ s}`) for #mi(`c = 88`), #mi(`9.18\text{ s}`) total) excludes all solutions below these bounds.


== Theorem 7 (Corollary — Signed Rational Catalan over #mi(`S`))

_Let #mi(`U, V \in \mathbb{Q}^\times`)._
1. _For all #mi(`m \in \mathbb{Z}`) and #mi(`P, Q \ge 4`), #mi(`\pm 2^m U^P \pm V^Q = 1`) holds if and only if #mi(`m \equiv 1 \pmod P`), #mi(`U = \pm 2^{(1-m)/P}`), #mi(`V = \pm 1`) (realizing #mi(`2 - 1 = 1`))._
2. _For all #mi(`b \in \mathbb{Z}`) and #mi(`P, Q \ge 4`), #mi(`\pm 3^b U^P \pm V^Q = 1`) has *no* solutions in #mi(`(\mathbb{Q}^\times)^2`)._
3. _For all #mi(`a, b \in \mathbb{Z}`) and #mi(`P, Q \ge 5`), #mi(`\pm 2^a 3^b U^P \pm V^Q = 1`) holds if and only if #mi(`a \equiv 1 \pmod P`), #mi(`b \equiv 0 \pmod P`), #mi(`U = \pm 2^{(1-a)/P} 3^{-b/P}`), #mi(`V = \pm 1`); and #mi(`\pm 5^c U^P \pm V^Q = 1`), #mi(`\pm 7^c U^P \pm V^Q = 1`) have *no* solutions in #mi(`(\mathbb{Q}^\times)^2`)._

_Proof._ Write #mi(`U = r/s`), #mi(`V = t/w`) in lowest terms (#mi(`s, w \ge 1`)). For any prime #mi(`p \notin S`), #mi(`v_p(1) = 0`) forces #mi(`P v_p(s) = Q v_p(w)`), so #mi(`L_p := P v_p(s)`) is divisible by #mi(`R := \mathrm{lcm}(P, Q) \ge 4`). Clearing the least common denominator and cancelling any common prime power from #mi(`S`) produces a primitive integer sum #mi(`\pm u_1 X^P \pm u_2 Y^Q \pm u_3 Z^R = 0`) with #mi(`u_i`) #mi(`S`)-units and #mi(`X, Y, Z`) coprime to #mi(`S`). Applying Theorems 1, 3, and 4 leaves only #mi(`S`)-unit solutions with #mi(`X = Y = Z = 1`); since #mi(`2, 3, 4, 8, 9`) are not #mi(`\ge 4`)-th powers, #mi(`V^Q = \pm 1`) is forced, leaving only #mi(`2 - 1 = 1`). #mi(`\square`)


= 5. Lean 4 Formalization of Theorem 6

Theorem 6 is proved in Lean 4 (`v4.34.1`, Mathlib `d13f23b`) as `GeneralizedBeal.MO481127.main`, with exactly the statement of Left to Solve `mo-481127`. The proof depends only on `propext`, `Classical.choice` and `Quot.sound`, and uses no `native_decide`. OpenAI's Lean 4 Beal formalization (`OAI.NumberTheory.Beal`, Apache 2.0) differs from the text of `beal_atg.pdf` and does not formalize covers #mi(`D`) and #mi(`X`) in the form used in Sections 2–4 (`openai/math/lean/docs/385.md`). The Lean proof therefore takes a different route from the paper:

1. *Local estimate: OpenAI's cyclic fiber `Fiber.four`* (degree #mi(`4`), #mi(`q = 21/8`)), which proves Beal in Lean at threshold #mi(`M = 4`) with slope #mi(`0.54638`). We check the threshold #mi(`M = 5`) with slope #mi(`j = 0.56758`) (`valid_four_five`; the exact supremum is #mi(`\tfrac12(\mathrm{unitGain}(5,\mathrm{true}) + \mathrm{unitGain}(5,\mathrm{false})) = 0.567589\ldots`)).
2. *Low valuations on the measured term.* At a prime #mi(`p`) where the measured term #mi(`T`) has valuation #mi(`1 \le v_p(T) < 5`), the new branch `ExtInput.low` uses only the inactive local estimate and loses the gain #mi(`j \cdot v_p(T)`). Terms of valuation #mi(`1 \le v_p < 4`) pay the tax #mi(`1 - v_p/4`), as in OpenAI's `Fiber.Pays`. The global inequality `boundExt` repeats OpenAI's `Fiber.bound` with this extended input.
3. *Height bound* (`defect_height_bound`, `height_bound_235`). With #mi(`S = \{2, 3, 5\}`), the worst choice of the largest term gives
   #mitex(`(j - \tfrac12)\log T \le \tfrac12\log 2 + 2.020 + 0.56758\log 2 + \tfrac34\log 3 + \tfrac34\log 5 < (j - \tfrac12)(\log 5 + 100\log 2).`)
   Hence #mi(`\max(2|x|^5, 3|y|^5, 5|z|^5) < 5 \cdot 2^{100}`), so #mi(`|z| < 2^{20}`) and #mi(`|y| < 9 \cdot 2^{17}`). The margin in the last inequality is #mi(`0.002`). This bound is weaker than the paper's #mi(`M < 2^{95.355}`), which needs Lemmas A, B and D, and those are not formalized.
4. *Kernel-checked search* (`Sieve235`, `Sieve235Proof`, `Sieve235Part00`–`15`). Primitivity gives #mi(`y \equiv z \pmod{10}`) and #mi(`y^5 \equiv z^5 \pmod{11}`), and forces #mi(`z`) coprime to #mi(`5, 11, 31, 41, 101, 131, 151, 191, 211, 241, 251, 271`). For each odd #mi(`0 < z < 2^{20}`):
   - the five admissible residues of #mi(`y`) modulo #mi(`110`) are sieved by bit masks modulo #mi(`211, 241, 131, 191, 41, 61, 31, 151, 181, 271, 71, 251`);
   - survivors are tested exactly by an integer fifth root.

   The check runs as `decide +kernel` in #mi(`512`) batches of #mi(`1024`) values of #mi(`z`). The soundness theorem `checkBatch_ok` proves that a primitive solution other than #mi(`(1,1,1)`) would make some batch return `false`.
5. *Assembly* (`MO481127.main`). After a sign change, #mi(`z > 0`). Then #mi(`z`) is odd and #mi(`\gcd(z, y) = 1`), and the bound and the sieve exclude every solution except #mi(`(1, 1, 1)`).

The same order-5 inequality also gives Lean versions of Theorem 0 with weaker constants than Section 3: `theorem0_five_general` (#mi(`\log T \le 51\log 2 + 33.60\sum_{p\in S}\log p`)) and `theorem0_four_unit_order` (#mi(`\log T \le 74\log 2 + 16.18\sum_{p\in S}\log p`) when the valuations in #mi(`S`) are #mi(`0`), #mi(`1`) or #mi(`\ge 4`)). Theorems 1–5 and 7 are not formalized. With the `Fiber.four` bounds (#mi(`2^{62}`)–#mi(`2^{76}`) instead of #mi(`2^{51}`)–#mi(`2^{70}`)), their finite searches are much larger than the one for Theorem 6.

== Summary of Computational Verifications

All finite searches below were executed in 128-bit C \/ Python (with positive controls) and independently reproduced in C++ with UndefinedBehaviorSanitizer (`-fsanitize=undefined`):

- *Theorem 1 (#mi(`S = \{2\}, p, q, r \ge 4`)):* #mi(`5{,}095`) distinct odd #mi(`\ge 4`)-th powers #mi(`\le 2^{52}`); only #mi(`1 + 1 = 2 \cdot 1`).
- *Theorem 2 (#mi(`x^3 + y^3 = 2^m z^k`)):* #mi(`k = 4, g = 3`) (#mi(`u \le 5077, 4270, 8839`)) and odd primes #mi(`5 \le p \le 47`) (#mi(`M < 2^{70}`), #mi(`147{,}473`) factored Eisenstein pairs); no nontrivial solutions.
- *Theorem 3 (#mi(`S = \{3\}, p, q, r \ge 4`)):* #mi(`30{,}260`) unique #mi(`\ge 4`)-th powers coprime to #mi(`3`) up to #mi(`2^{61}`) (#mi(`8.0\text{ s}`)); 0 solutions.
- *Theorem 4 (#mi(`S = \{5\}, \{7\}, \{2, 3\}, p, q, r \ge 5`)):* up to #mi(`2^{64}, 2^{71}, 2^{67}`) respectively (#mi(`58.8\text{ s}`) total); 0 solutions for #mi(`\{5\}, \{7\}`) and only the 4 unit identities for #mi(`\{2, 3\}`).
- *Theorem 5a (#mi(`m = 2, p, q \ge 4`), one cube):* #mi(`22{,}695`) odd #mi(`\ge 4`)-th powers #mi(`\le 2^{61}`) (#mi(`10.0\text{ s}`)); 0 solutions.
- *Theorem 5b (#mi(`m = 1, (5+, 4+, 3)`)):* #mi(`40{,}176`) odd #mi(`\ge 5`)-th powers and #mi(`563{,}896`) odd #mi(`\ge 4`)-th powers #mi(`\le 2^{80}`) (#mi(`253.2\text{ s}`) on 4 threads); only #mi(`1 + 1 = 2 \cdot 1^3`).
- *Theorem 6 (#mi(`2x^5 + 3y^5 = 5z^5`)):* exhaustive CRT-bucketed search over #mi(`1 \le z \le 434{,}250`), #mi(`1 \le |y| \le 481{,}000`) (#mi(`30.4\text{ s}`) on 4 threads; independently verified up to #mi(`437{,}000 \times 484{,}000`)); only #mi(`(1, 1, 1)`).
- *Remark 6.1 (#mi(`x^5 + y^5 = c z^5`), #mi(`c \in \{68, 74, 87, 88\}`)):* exact #mi(`\Phi_5`)-factoring up to #mi(`2^{121}`) (#mi(`9.2\text{ s}`) total; #mi(`0.04\text{ s}`) for #mi(`c = 88`)); 0 solutions.

