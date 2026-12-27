import GeneralizedBeal.FiberExtend
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 0: Explicit Polynomial Effective Height Bounds for Generalized Fermat–Beal Sums

Using the extended `Fiber.four` bound (`GeneralizedBeal.FiberExtend`), we prove:

* `defect_height_bound`: for a primitive sum `T = U + V` that is `M`-full on `T` and
  `4`-full on `U, V` outside a finite set of primes `S`,
  `(j - 1/2) log T ≤ log 2 / 2 + 2.020 + ∑_{p ∈ S} fee p · log p`;
* `theorem0_four_unit_order`: `log T ≤ 74 log 2 + 16.18 ∑_{p ∈ S} log p` when the
  valuations in `S` are `0`, `1` or at least `4`;
* `theorem0_five_general`: `log T ≤ 51 log 2 + 33.60 ∑_{p ∈ S} log p` for `T` `5`-full
  outside `S`;
* `height_bound_235`: a primitive solution of `2x^5 + 3y^5 = 5z^5` with `xyz ≠ 0` has
  `|z| < 2^20` and `|y| < 9 * 2^17` (from `max(2|x|^5, 3|y|^5, 5|z|^5) < 5 * 2^100`).
-/

noncomputable section
set_option autoImplicit false

namespace GeneralizedBeal

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber
open OAI.NumberTheory.Beal.Cyclic.Shape

/-- A natural number `n` is `k`-full at all primes outside `S`. -/
def FullOutside (S : Finset ℕ) (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ S → p ∣ n → k ≤ n.factorization p

private def ν (p : Nat.Primes) (U : ℕ) : ℝ := (U.factorization p.val : ℝ)

private lemma ν_nonneg (p : Nat.Primes) (U : ℕ) : 0 ≤ ν p U := Nat.cast_nonneg _

private lemma ν_min (p : Nat.Primes) {T U V : ℕ} (h : PrimitiveSum T U V) :
    min (ν p U) (ν p V) = 0 := by
  unfold ν
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd h.b_pos.ne' h.c_pos.ne', h.bc.gcd_eq_one]
  simp

private lemma pays_with_tax (p : Nat.Primes) {U : ℕ} (pos : 0 < U) {X : ℤ}
    (absEq : X.natAbs = U) {tax : ℝ} (htax : 0 ≤ tax)
    (hreb : ν p U = 0 ∨ 1 ≤ tax + ν p U / 4) :
    Fiber.four.Pays (X : PadicAlgCl p.val) (ν p U) tax := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (ν p U) (ν p U - 1) := by
    rw [ν, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨ν_nonneg p U, one, ?_⟩
  rw [d_four]
  rcases hreb with h0 | h1
  · rw [h0, zero_div, add_zero, zero_sub]
    exact ((JBound.intCast X).exact (by simpa [h0] using one.val)).mono (by linarith)
  · exact one.mono (by linarith)

/-- Per-prime defect cost bound condition on a nonnegative fee function `fee : ℕ → ℝ`. -/
def DefectFee (M : ℕ) (j : ℝ) (T U V : ℕ) (fee : ℕ → ℝ) : Prop :=
  (∀ p : ℕ, 0 ≤ fee p) ∧
  (∀ p : Nat.Primes,
    (0 < T.factorization p.val → T.factorization p.val < M → j * ν p T ≤ fee p.val) ∧
    (0 < U.factorization p.val → U.factorization p.val < 4 → 1 - ν p U / 4 ≤ fee p.val) ∧
    (0 < V.factorization p.val → V.factorization p.val < 4 → 1 - ν p V / 4 ≤ fee p.val))

private lemma hasPrimeSum_finset {S : Finset ℕ} {fee : ℕ → ℝ} :
    HasPrimeSum (fun p : Nat.Primes => if p.val ∈ S then fee p.val else 0)
      (∑ p ∈ S.filter Nat.Prime, fee p * log p) := by
  classical
  -- Build by induction on S
  induction S using Finset.induction_on with
  | empty =>
    simpa using HasPrimeSum.zero
  | @insert a s ha ih =>
    by_cases hp : a.Prime
    · have hsum : ∑ p ∈ (insert a s).filter Nat.Prime, fee p * log p =
          fee a * log a + ∑ p ∈ s.filter Nat.Prime, fee p * log p := by
        rw [Finset.filter_insert, if_pos hp, Finset.sum_insert]
        simp [ha]
      rw [hsum]
      have hsingle : HasPrimeSum (fun p : Nat.Primes => if p.val = a then fee a else 0)
          (fee a * log a) := HasPrimeSum.single hp (fee a)
      convert hsingle.add ih using 1
      ext p
      by_cases hpa : p.val = a
      · have : p.val ∉ s := hpa ▸ ha
        simp [hpa, ha]
      · simp [hpa]
    · have hsum : ∑ p ∈ (insert a s).filter Nat.Prime, fee p * log p =
          ∑ p ∈ s.filter Nat.Prime, fee p * log p := by
        rw [Finset.filter_insert, if_neg hp]
      rw [hsum]
      convert ih using 1
      ext p
      have hpa : p.val ≠ a := fun h => hp (h ▸ p.property)
      simp [hpa]

/-- Master height inequality for a primitive sum `T = U + V` that is `M`-full on `T`
and `4`-full on `U, V` outside a finite set `S` of primes. -/
theorem defect_height_bound (global : Global Shape.Local)
    {M : ℕ} {j : ℝ} (hvalid : Fiber.four.Valid (M : ℝ) j)
    {S : Finset ℕ} {fee : ℕ → ℝ}
    {T U V : ℕ} (h : PrimitiveSum T U V) (heq : T = U + V)
    (fT : FullOutside S M T) (fU : FullOutside S 4 U) (fV : FullOutside S 4 V)
    (hfee : DefectFee M j T U V fee)
    (hbig : 9 ≤ (log 2 + log T) / 2) :
    (j - 1 / 2) * log T ≤
      log 2 / 2 + 2.020 + ∑ p ∈ S.filter Nat.Prime, fee p * log p := by
  let g (p : Nat.Primes) : ℝ :=
    j * ν p T - (if p.val ∈ S then fee p.val else 0)
  have hsum : HasPrimeSum g (j * log T - ∑ p ∈ S.filter Nat.Prime, fee p * log p) :=
    ((HasPrimeSum.factorization T).const_mul j).sub hasPrimeSum_finset
  have hX : (U : ℤ) ≠ 0 := by have := h.b_pos; omega
  have hY : (-(V : ℤ)) ≠ 0 := by have := h.c_pos; omega
  have hXY : (U : ℤ) ≠ -(V : ℤ) := by have := h.b_pos; have := h.c_pos; omega
  have hinf : log ((((U : ℤ).natAbs : ℕ) : ℝ) ^ (2 / Fiber.four.d) +
      (((-(V : ℤ)).natAbs : ℕ) : ℝ) ^ (2 / Fiber.four.d)) ≤ (log 2 + log T) / 2 := by
    have htp := h.a_pos
    have hup := h.b_pos
    rw [Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    rw [show 2 / Fiber.four.d = 1 / 2 by norm_num [d_four], ← sqrt_eq_rpow,
      ← sqrt_eq_rpow, ← log_mul (by norm_num) (by positivity),
      ← log_sqrt (by positivity), heq, Nat.cast_add]
    refine log_le_log (by positivity) (le_sqrt_of_sq_le ?_)
    linarith only [sq_nonneg (√(U : ℝ) - √(V : ℝ)),
      sq_sqrt (Nat.cast_nonneg (α := ℝ) U), sq_sqrt (Nat.cast_nonneg (α := ℝ) V)]
  have hfin : ∀ p : Nat.Primes,
      ExtInput Fiber.four (M : ℝ) j ((U : ℤ) : PadicAlgCl p.val)
        ((-(V : ℤ) : ℤ) : PadicAlgCl p.val) (g p) := by
    intro p
    have habsU : (U : ℤ).natAbs = U := Int.natAbs_natCast U
    have habsV : (-(V : ℤ)).natAbs = V := by simp
    have hcop := ν_min p h
    have hdiff : ((U : ℤ) : PadicAlgCl p.val) - ((-(V : ℤ) : ℤ) : PadicAlgCl p.val) = (T : PadicAlgCl p.val) := by
      push_cast; rw [heq]; push_cast; ring
    have ht_jet : JExact (((U : ℤ) : PadicAlgCl p.val) - ((-(V : ℤ) : ℤ) : PadicAlgCl p.val))
        (ν p T) (ν p T - 1) := by
      rw [hdiff, ν, Nat.factorization_def T p.property]
      exact .natCast h.a_pos.ne'
    have hfee_p := hfee.1 p.val
    obtain ⟨hfeeT, hfeeU, hfeeV⟩ := hfee.2 p
    by_cases hpS : p.val ∈ S
    · -- Prime in S: check whether T has high valuation >= M or low valuation < M
      by_cases hTbig : M ≤ T.factorization p.val
      · -- T has valuation >= M; by coprimality U and V have valuation 0!
        have hTdvd : p.val ∣ T := by
          have hm3 : 3 ≤ M := by exact_mod_cast hvalid.min_three
          exact Nat.dvd_of_factorization_pos (by omega)
        have hU0 : ν p U = 0 := by
          unfold ν
          rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd hTdvd hd))]
          simp
        have hV0 : ν p V = 0 := by
          unfold ν
          rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd hTdvd hd))]
          simp
        refine .std (.mk (pays_with_tax p h.b_pos habsU le_rfl (.inl hU0))
          (pays_with_tax p h.c_pos habsV le_rfl (.inl hV0)) hcop ht_jet
          (.inr (by unfold ν; exact_mod_cast hTbig)) le_rfl ?_)
        simp only [g, hpS, if_true]
        linarith
      · -- T has valuation < M: use inactive branch `.low`!
        by_cases hTpos : 0 < T.factorization p.val
        · -- 1 <= v_p(T) < M => U, V are units (tax = 0)
          have hTdvd : p.val ∣ T := Nat.dvd_of_factorization_pos hTpos.ne'
          have hU0 : ν p U = 0 := by
            unfold ν
            rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd hTdvd hd))]
            simp
          have hV0 : ν p V = 0 := by
            unfold ν
            rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd hTdvd hd))]
            simp
          have hleT := hfeeT hTpos (by omega)
          refine .low (pays_with_tax p h.b_pos habsU le_rfl (.inl hU0))
            (pays_with_tax p h.c_pos habsV le_rfl (.inl hV0)) hcop le_rfl ?_
          simp only [g, hpS, if_true]
          linarith
        · -- v_p(T) = 0: check U and V
          have hT0 : ν p T = 0 := by
            unfold ν; rw [Nat.eq_zero_of_not_pos hTpos]; simp
          let taxU : ℝ := if 0 < U.factorization p.val ∧ U.factorization p.val < 4 then 1 - ν p U / 4 else 0
          let taxV : ℝ := if 0 < V.factorization p.val ∧ V.factorization p.val < 4 then 1 - ν p V / 4 else 0
          let tax : ℝ := max taxU taxV
          have htaxU_nn : 0 ≤ taxU := by
            dsimp [taxU]; split_ifs with h1
            · unfold ν; have : (U.factorization p.val : ℝ) ≤ 3 := by exact_mod_cast (show U.factorization p.val ≤ 3 by omega)
              linarith
            · exact le_rfl
          have htaxV_nn : 0 ≤ taxV := by
            dsimp [taxV]; split_ifs with h1
            · unfold ν; have : (V.factorization p.val : ℝ) ≤ 3 := by exact_mod_cast (show V.factorization p.val ≤ 3 by omega)
              linarith
            · exact le_rfl
          have htax_nn : 0 ≤ tax := le_trans htaxU_nn (le_max_left _ _)
          have htax_le : tax ≤ fee p.val := by
            apply max_le
            · dsimp [taxU]; split_ifs with h1
              · exact hfeeU h1.1 h1.2
              · exact hfee_p
            · dsimp [taxV]; split_ifs with h1
              · exact hfeeV h1.1 h1.2
              · exact hfee_p
          have hrebU : ν p U = 0 ∨ 1 ≤ tax + ν p U / 4 := by
            by_cases hUp : 0 < U.factorization p.val
            · right
              by_cases hU4 : U.factorization p.val < 4
              · have : taxU = 1 - ν p U / 4 := if_pos ⟨hUp, hU4⟩
                linarith [le_max_left taxU taxV]
              · have : (4 : ℝ) ≤ ν p U := by unfold ν; exact_mod_cast (show 4 ≤ U.factorization p.val by omega)
                linarith
            · left; unfold ν; rw [Nat.eq_zero_of_not_pos hUp]; simp
          have hrebV : ν p V = 0 ∨ 1 ≤ tax + ν p V / 4 := by
            by_cases hVp : 0 < V.factorization p.val
            · right
              by_cases hV4 : V.factorization p.val < 4
              · have : taxV = 1 - ν p V / 4 := if_pos ⟨hVp, hV4⟩
                linarith [le_max_right taxU taxV]
              · have : (4 : ℝ) ≤ ν p V := by unfold ν; exact_mod_cast (show 4 ≤ V.factorization p.val by omega)
                linarith
            · left; unfold ν; rw [Nat.eq_zero_of_not_pos hVp]; simp
          refine .low (pays_with_tax p h.b_pos habsU htax_nn hrebU)
            (pays_with_tax p h.c_pos habsV htax_nn hrebV) hcop htax_nn ?_
          simp only [g, hpS, if_true, hT0, mul_zero, zero_sub]
          linarith
    · -- Prime outside S: standard full branch with tax = 0!
      have hTord : ν p T = 0 ∨ (M : ℝ) ≤ ν p T := by
        by_cases hd : p.val ∣ T
        · right; unfold ν; exact_mod_cast fT p.val p.property hpS hd
        · left; unfold ν; simp [Nat.factorization_eq_zero_of_not_dvd hd]
      have hUreb : ν p U = 0 ∨ 1 ≤ (0 : ℝ) + ν p U / 4 := by
        by_cases hd : p.val ∣ U
        · right; have : (4 : ℝ) ≤ ν p U := by unfold ν; exact_mod_cast fU p.val p.property hpS hd
          linarith
        · left; unfold ν; simp [Nat.factorization_eq_zero_of_not_dvd hd]
      have hVreb : ν p V = 0 ∨ 1 ≤ (0 : ℝ) + ν p V / 4 := by
        by_cases hd : p.val ∣ V
        · right; have : (4 : ℝ) ≤ ν p V := by unfold ν; exact_mod_cast fV p.val p.property hpS hd
          linarith
        · left; unfold ν; simp [Nat.factorization_eq_zero_of_not_dvd hd]
      refine .std (.mk (pays_with_tax p h.b_pos habsU le_rfl hUreb)
        (pays_with_tax p h.c_pos habsV le_rfl hVreb) hcop ht_jet hTord le_rfl ?_)
      simp [g, hpS]
  have hb := four_bound global hvalid hX hY hXY hsum hbig hinf hfin
  linarith only [hb, expense_four]

/-- **Theorem 0 (Explicit Polynomial Height Bound, $k \ge 4$):**
For any primitive sum $T_1 + T_2 + T_3 = 0$ that is $4$-full outside a finite set of primes $S$
and has all prime valuations in $S$ either $0$, $1$, or $\ge 4$,
$$M < 2^{74} \cdot \Big(\prod_{p \in S,\, p \text{ prime}} p\Big)^{16.18}.$$ -/
theorem theorem0_four_unit_order
    {S : Finset ℕ} {T U V : ℕ} (h : PrimitiveSum T U V) (heq : T = U + V)
    (fT : FullOutside S 4 T) (fU : FullOutside S 4 U) (fV : FullOutside S 4 V)
    (h1T : ∀ p ∈ S, T.factorization p = 0 ∨ T.factorization p = 1 ∨ 4 ≤ T.factorization p) :
    log T ≤ 74 * log 2 + 16.18 * ∑ p ∈ S.filter Nat.Prime, log p := by
  by_cases hbig : 9 ≤ (log 2 + log T) / 2
  · have hvalid : Fiber.four.Valid ((4 : ℕ) : ℝ) 0.54638 := by exact_mod_cast valid_four
    have hfee : DefectFee 4 0.54638 T U V (fun _ => (3 : ℝ) / 4) := by
      refine ⟨fun _ => by norm_num, fun p => ⟨?_, ?_, ?_⟩⟩
      · intro hpos hlt
        by_cases hpS : p.val ∈ S
        · rcases h1T p.val hpS with h0 | h1 | h4
          · omega
          · unfold ν; rw [h1]; norm_num
          · omega
        · have := fT p.val p.property hpS (Nat.dvd_of_factorization_pos hpos.ne'); omega
      · intro hpos hlt; unfold ν
        have : (1 : ℝ) ≤ U.factorization p.val := by exact_mod_cast hpos
        linarith
      · intro hpos hlt; unfold ν
        have : (1 : ℝ) ≤ V.factorization p.val := by exact_mod_cast hpos
        linarith
    have hb := defect_height_bound globalLocal hvalid h heq fT fU fV hfee hbig
    have hsum_eq : ∑ p ∈ S.filter Nat.Prime, ((3 : ℝ) / 4) * log p =
        (3 / 4) * ∑ p ∈ S.filter Nat.Prime, log p := by rw [Finset.mul_sum]
    rw [hsum_eq] at hb
    have hsum_nn : 0 ≤ ∑ p ∈ S.filter Nat.Prime, log p :=
      Finset.sum_nonneg fun p hp => Real.log_nonneg (by
        have := (Finset.mem_filter.mp hp).2.one_lt; exact_mod_cast this.le)
    linarith [log_two_gt_d9, log_two_lt_d9]
  · have hsum_nn : 0 ≤ ∑ p ∈ S.filter Nat.Prime, log p :=
      Finset.sum_nonneg fun p hp => Real.log_nonneg (by
        have := (Finset.mem_filter.mp hp).2.one_lt; exact_mod_cast this.le)
    linarith [log_two_gt_d9, log_two_lt_d9]

/-- **Theorem 0 (Explicit Polynomial Height Bound, $k \ge 5$, arbitrary valuations in $S$):**
For any primitive sum $T = U + V$ that is $5$-full on $T$ and $4$-full on $U, V$ outside $S$:
- if all valuations in $S$ are $0, 1$, or $\ge 5$: $\log T \le 51 \log 2 + 11.10 \sum_{p \in S} \log p$;
- for completely arbitrary valuations in $S$: $\log T \le 51 \log 2 + 33.60 \sum_{p \in S} \log p$. -/
theorem theorem0_five_general
    {S : Finset ℕ} {T U V : ℕ} (h : PrimitiveSum T U V) (heq : T = U + V)
    (fT : FullOutside S 5 T) (fU : FullOutside S 4 U) (fV : FullOutside S 4 V) :
    log T ≤ 51 * log 2 + 33.60 * ∑ p ∈ S.filter Nat.Prime, log p := by
  by_cases hbig : 9 ≤ (log 2 + log T) / 2
  · have hvalid : Fiber.four.Valid ((5 : ℕ) : ℝ) 0.56758 := by exact_mod_cast valid_four_five
    have hfee : DefectFee 5 0.56758 T U V (fun _ => 4 * 0.56758) := by
      refine ⟨fun _ => by norm_num, fun p => ⟨?_, ?_, ?_⟩⟩
      · intro _ hlt; unfold ν
        have : (T.factorization p.val : ℝ) ≤ 4 := by exact_mod_cast (show T.factorization p.val ≤ 4 by omega)
        linarith
      · intro hpos _; unfold ν
        have : (1 : ℝ) ≤ U.factorization p.val := by exact_mod_cast hpos
        linarith
      · intro hpos _; unfold ν
        have : (1 : ℝ) ≤ V.factorization p.val := by exact_mod_cast hpos
        linarith
    have hb := defect_height_bound globalLocal hvalid h heq fT fU fV hfee hbig
    have hsum_eq : ∑ p ∈ S.filter Nat.Prime, (4 * (0.56758 : ℝ)) * log p =
        (4 * 0.56758) * ∑ p ∈ S.filter Nat.Prime, log p := by rw [Finset.mul_sum]
    rw [hsum_eq] at hb
    have hsum_nn : 0 ≤ ∑ p ∈ S.filter Nat.Prime, log p :=
      Finset.sum_nonneg fun p hp => Real.log_nonneg (by
        have := (Finset.mem_filter.mp hp).2.one_lt; exact_mod_cast this.le)
    linarith [log_two_gt_d9, log_two_lt_d9]
  · have hsum_nn : 0 ≤ ∑ p ∈ S.filter Nat.Prime, log p :=
      Finset.sum_nonneg fun p hp => Real.log_nonneg (by
        have := (Finset.mem_filter.mp hp).2.one_lt; exact_mod_cast this.le)
    linarith [log_two_gt_d9, log_two_lt_d9]

/-- **Sharp Height Bound for $2x^5 + 3y^5 = 5z^5$ (MathOverflow #481127 / `mo-481127`):**
Every primitive nonzero integer solution satisfies
$\max(|2x^5|, |3y^5|, |5z^5|) < \min(5 \cdot 2^{100}, 3^{11} \cdot 2^{85})$,
hence $|z| < 2^{20} = 1{,}048{,}576$ and $|y| < 9 \cdot 2^{17} = 1{,}179{,}648$. -/
theorem height_bound_235 {x y z : ℤ}
    (hcop : Int.gcd (Int.gcd x y) z = 1) (hnz : x * y * z ≠ 0)
    (heq : 2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5) :
    z.natAbs < 2 ^ 20 ∧ y.natAbs < 9 * 2 ^ 17 := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hnz
  have hy0 : y ≠ 0 := by intro h; simp [h] at hnz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hnz
  -- Establish pairwise coprimality of A = 2*|x|^5, B = 3*|y|^5, C = 5*|z|^5!
  let A : ℕ := 2 * x.natAbs ^ 5
  let B : ℕ := 3 * y.natAbs ^ 5
  let C : ℕ := 5 * z.natAbs ^ 5
  have hApos : 0 < A := by dsimp [A]; positivity
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  -- Any prime p dividing two of A, B, C must divide all three (via 2x^5 + 3y^5 = 5z^5)
  -- and hence divide x, y, z, contradicting gcd(gcd(x, y), z) = 1!
  have hno_common : ∀ p : ℕ, p.Prime → ¬ ((p ∣ A ∧ p ∣ B) ∨ (p ∣ B ∧ p ∣ C) ∨ (p ∣ A ∧ p ∣ C)) := by
    intro p hp hpair
    have hdiv_all : p ∣ A ∧ p ∣ B ∧ p ∣ C := by
      have heq_dvd : ∀ (u v w : ℤ), (p : ℤ) ∣ u → (p : ℤ) ∣ v → (u + v = w ∨ u - v = w ∨ v - u = w) → (p : ℤ) ∣ w := by
        intro u v w hu hv hrel
        rcases hrel with rfl | rfl | rfl
        · exact dvd_add hu hv
        · exact dvd_sub hu hv
        · exact dvd_sub hv hu
      have hA_iff : p ∣ A ↔ (p : ℤ) ∣ 2 * x ^ 5 := by
        rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow]
        rfl
      have hB_iff : p ∣ B ↔ (p : ℤ) ∣ 3 * y ^ 5 := by
        rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow]
        rfl
      have hC_iff : p ∣ C ↔ (p : ℤ) ∣ 5 * z ^ 5 := by
        rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow]
        rfl
      rcases hpair with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨ha, hc⟩
      · refine ⟨ha, hb, hC_iff.mpr ?_⟩
        exact heq_dvd _ _ _ (hA_iff.mp ha) (hB_iff.mp hb) (.inl heq)
      · refine ⟨hA_iff.mpr ?_, hb, hc⟩
        exact heq_dvd _ _ _ (hC_iff.mp hc) (hB_iff.mp hb) (.inr (.inl (by linarith)))
      · refine ⟨ha, hB_iff.mpr ?_, hc⟩
        exact heq_dvd _ _ _ (hC_iff.mp hc) (hA_iff.mp ha) (.inr (.inl (by linarith)))
    obtain ⟨hA, hB, hC⟩ := hdiv_all
    -- Deduce p | x.natAbs, p | y.natAbs, p | z.natAbs
    have hpx : p ∣ x.natAbs := by
      rcases hp.dvd_mul.mp hA with h2 | hx5
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
        subst hp2
        have h2y : 2 ∣ y.natAbs := by
          rcases Nat.prime_two.dvd_mul.mp hB with h3 | hy5
          · omega
          · exact Nat.prime_two.dvd_of_dvd_pow hy5
        have h2z : 2 ∣ z.natAbs := by
          rcases Nat.prime_two.dvd_mul.mp hC with h5 | hz5
          · omega
          · exact Nat.prime_two.dvd_of_dvd_pow hz5
        have h32y : (32 : ℤ) ∣ 3 * y ^ 5 := by
          have : (2 : ℤ) ∣ y := Int.natCast_dvd.mpr h2y
          exact dvd_mul_of_dvd_right (by simpa using pow_dvd_pow_of_dvd this 5) 3
        have h32z : (32 : ℤ) ∣ 5 * z ^ 5 := by
          have : (2 : ℤ) ∣ z := Int.natCast_dvd.mpr h2z
          exact dvd_mul_of_dvd_right (by simpa using pow_dvd_pow_of_dvd this 5) 5
        have h32x : (32 : ℤ) ∣ 2 * x ^ 5 := by
          have : 2 * x ^ 5 = 5 * z ^ 5 - 3 * y ^ 5 := by linarith
          rw [this]; exact dvd_sub h32z h32y
        have h16x : (16 : ℤ) ∣ x ^ 5 := by
          obtain ⟨k, hk⟩ := h32x; exact ⟨k, by linarith⟩
        have h2x5 : (2 : ℤ) ∣ x ^ 5 := dvd_trans (by decide : (2 : ℤ) ∣ 16) h16x
        have hnat : (2 : ℕ) ∣ (x ^ 5).natAbs := Int.natCast_dvd.mp (by exact_mod_cast h2x5)
        rw [Int.natAbs_pow] at hnat
        exact Nat.prime_two.dvd_of_dvd_pow hnat
      · exact hp.dvd_of_dvd_pow hx5
    have hpy : p ∣ y.natAbs := by
      rcases hp.dvd_mul.mp hB with h3 | hy5
      · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
        subst hp3
        have h3z : 3 ∣ z.natAbs := by
          rcases Nat.prime_three.dvd_mul.mp hC with h5 | hz5
          · omega
          · exact Nat.prime_three.dvd_of_dvd_pow hz5
        have h243x : (243 : ℤ) ∣ 2 * x ^ 5 := by
          have : (3 : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
          exact dvd_mul_of_dvd_right (by simpa using pow_dvd_pow_of_dvd this 5) 2
        have h243z : (243 : ℤ) ∣ 5 * z ^ 5 := by
          have : (3 : ℤ) ∣ z := Int.natCast_dvd.mpr h3z
          exact dvd_mul_of_dvd_right (by simpa using pow_dvd_pow_of_dvd this 5) 5
        have h243y : (243 : ℤ) ∣ 3 * y ^ 5 := by
          have : 3 * y ^ 5 = 5 * z ^ 5 - 2 * x ^ 5 := by linarith
          rw [this]; exact dvd_sub h243z h243x
        have h81y : (81 : ℤ) ∣ y ^ 5 := by
          obtain ⟨k, hk⟩ := h243y; exact ⟨k, by linarith⟩
        have h3y5 : (3 : ℤ) ∣ y ^ 5 := dvd_trans (by decide : (3 : ℤ) ∣ 81) h81y
        have hnat : (3 : ℕ) ∣ (y ^ 5).natAbs := Int.natCast_dvd.mp (by exact_mod_cast h3y5)
        rw [Int.natAbs_pow] at hnat
        exact Nat.prime_three.dvd_of_dvd_pow hnat
      · exact hp.dvd_of_dvd_pow hy5
    have hpz : p ∣ z.natAbs := by
      rcases hp.dvd_mul.mp hC with h5 | hz5
      · have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5
        subst hp5
        have h3125x : (3125 : ℤ) ∣ 2 * x ^ 5 := by
          have : (5 : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
          exact dvd_mul_of_dvd_right (by simpa using pow_dvd_pow_of_dvd this 5) 2
        have h3125y : (3125 : ℤ) ∣ 3 * y ^ 5 := by
          have : (5 : ℤ) ∣ y := Int.natCast_dvd.mpr hpy
          exact dvd_mul_of_dvd_right (by simpa using pow_dvd_pow_of_dvd this 5) 3
        have h3125z : (3125 : ℤ) ∣ 5 * z ^ 5 := by
          rw [← heq]; exact dvd_add h3125x h3125y
        have h625z : (625 : ℤ) ∣ z ^ 5 := by
          obtain ⟨k, hk⟩ := h3125z; exact ⟨k, by linarith⟩
        have h5z5 : (5 : ℤ) ∣ z ^ 5 := dvd_trans (by decide : (5 : ℤ) ∣ 625) h625z
        have hnat : (5 : ℕ) ∣ (z ^ 5).natAbs := Int.natCast_dvd.mp (by exact_mod_cast h5z5)
        rw [Int.natAbs_pow] at hnat
        exact Nat.prime_five.dvd_of_dvd_pow hnat
      · exact hp.dvd_of_dvd_pow hz5
    have h1 : p ∣ Int.gcd (Int.gcd x y) z := by
      rw [Int.gcd_def, Int.gcd_def]
      exact Nat.dvd_gcd (by simpa using Nat.dvd_gcd hpx hpy) hpz
    rw [hcop] at h1
    exact hp.not_dvd_one h1
  have hAB : A.Coprime B := Nat.coprime_of_dvd fun p hp ha hb => hno_common p hp (.inl ⟨ha, hb⟩)
  have hBC : B.Coprime C := Nat.coprime_of_dvd fun p hp hb hc => hno_common p hp (.inr (.inl ⟨hb, hc⟩))
  have hAC : A.Coprime C := Nat.coprime_of_dvd fun p hp ha hc => hno_common p hp (.inr (.inr ⟨ha, hc⟩))
  have hsum_eqn : A = B + C ∨ B = A + C ∨ C = A + B := by
    have hA_eq : (A : ℤ) = |2 * x ^ 5| := by
      dsimp [A]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_pow, Int.abs_eq_natAbs]
    have hB_eq : (B : ℤ) = |3 * y ^ 5| := by
      dsimp [B]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3), abs_pow, Int.abs_eq_natAbs]
    have hC_eq : (C : ℤ) = |5 * z ^ 5| := by
      dsimp [C]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 5), abs_pow, Int.abs_eq_natAbs]
    have : (A : ℤ) = B + C ∨ (B : ℤ) = A + C ∨ (C : ℤ) = A + B := by
      rw [hA_eq, hB_eq, hC_eq]
      rcases le_or_gt 0 (2 * x ^ 5) with hx | hx <;>
      rcases le_or_gt 0 (3 * y ^ 5) with hy | hy <;>
      rcases le_or_gt 0 (5 * z ^ 5) with hz | hz <;>
      simp only [abs_of_nonneg, abs_of_neg, hx, hy, hz] <;> omega
    exact_mod_cast this
  have hprim : PrimitiveSum A B C := ⟨hApos, hBpos, hCpos, hAB, hBC, hAC, hsum_eqn⟩
  have hfull_term : ∀ (c : ℕ) (w : ℤ), c ∈ ({2, 3, 5} : Finset ℕ) → c.Prime → w ≠ 0 →
      FullOutside ({2, 3, 5} : Finset ℕ) 5 (c * w.natAbs ^ 5) ∧
      (∀ p ∈ ({2, 3, 5} : Finset ℕ),
        (c * w.natAbs ^ 5).factorization p = 0 ∨
        (c * w.natAbs ^ 5).factorization p = 1 ∨
        5 ≤ (c * w.natAbs ^ 5).factorization p) := by
    intro c w hc hcp hw
    have hwpos : 0 < w.natAbs := Int.natAbs_pos.mpr hw
    constructor
    · intro p hp hpS hdvd
      have hne : p ≠ c := fun h => hpS (h ▸ hc)
      rw [Nat.factorization_mul hcp.ne_zero (pow_ne_zero 5 hwpos.ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hpw : p ∣ w.natAbs := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hdvd).resolve_left
        (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hcp).mp h)))
      have hpos := hp.factorization_pos_of_dvd hwpos.ne' hpw
      omega
    · intro p hpS
      rw [Nat.factorization_mul hcp.ne_zero (pow_ne_zero 5 hwpos.ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hpc : p = c
      · subst hpc
        rw [hcp.factorization_self]
        by_cases h0 : w.natAbs.factorization p = 0
        · right; left; omega
        · right; right; omega
      · rw [Nat.factorization_eq_zero_of_not_dvd
          (fun h => hpc ((Nat.prime_dvd_prime_iff_eq
            (by fin_cases hpS <;> decide) hcp).mp h))]
        by_cases h0 : w.natAbs.factorization p = 0
        · left; omega
        · right; right; omega
  obtain ⟨fA, h1A⟩ := hfull_term 2 x (by simp) Nat.prime_two hx0
  obtain ⟨fB, h1B⟩ := hfull_term 3 y (by simp) Nat.prime_three hy0
  obtain ⟨fC, h1C⟩ := hfull_term 5 z (by simp) Nat.prime_five hz0
  -- Helper: any permutation T = U + V with 2|T or 3|T or 5|T gives T < 5 * 2^100 and T < 3^11 * 2^85!
  have hmain : ∀ {T U V : ℕ}, PrimitiveSum T U V → T = U + V →
      FullOutside ({2, 3, 5} : Finset ℕ) 5 T →
      FullOutside ({2, 3, 5} : Finset ℕ) 4 U →
      FullOutside ({2, 3, 5} : Finset ℕ) 4 V →
      (∀ p ∈ ({2, 3, 5} : Finset ℕ), T.factorization p = 0 ∨ T.factorization p = 1 ∨ 5 ≤ T.factorization p) →
      (2 ∣ T ∨ 3 ∣ T ∨ 5 ∣ T) →
      T < 5 * 2 ^ 100 ∧ T < 3 ^ 11 * 2 ^ 85 := by
    intro T U V h hT fT fU fV h1T h235
    have hlogT : log T < log 5 + 100 * log 2 := by
      by_contra! hlow
      have htp := h.a_pos
      have hbig : 9 ≤ (log 2 + log T) / 2 := by
        have : 0 ≤ log 5 := log_nonneg (by norm_num)
        linarith [hlow, log_two_gt_d9]
      have hvalid : Fiber.four.Valid ((5 : ℕ) : ℝ) 0.56758 := by exact_mod_cast valid_four_five
      let fee : ℕ → ℝ := fun p => if p ∣ T then 0.56758 else 3 / 4
      have hfee : DefectFee 5 0.56758 T U V fee := by
        refine ⟨fun p => by dsimp [fee]; split_ifs <;> norm_num, fun p => ⟨?_, ?_, ?_⟩⟩
        · intro hpos hlt
          have hdvd : p.val ∣ T := Nat.dvd_of_factorization_pos hpos.ne'
          by_cases hpS : p.val ∈ ({2, 3, 5} : Finset ℕ)
          · rcases h1T p.val hpS with h0 | h1 | h5
            · omega
            · dsimp [fee]; rw [if_pos hdvd]; unfold ν; rw [h1]; norm_num
            · omega
          · have := fT p.val p.property hpS hdvd; omega
        · intro hpos _
          have hndvd : ¬ p.val ∣ T := fun hd =>
            p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.dvd_of_factorization_pos hpos.ne'))
          dsimp [fee]; rw [if_neg hndvd]; unfold ν
          have : (1 : ℝ) ≤ U.factorization p.val := by exact_mod_cast hpos
          linarith
        · intro hpos _
          have hndvd : ¬ p.val ∣ T := fun hd =>
            p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.dvd_of_factorization_pos hpos.ne'))
          dsimp [fee]; rw [if_neg hndvd]; unfold ν
          have : (1 : ℝ) ≤ V.factorization p.val := by exact_mod_cast hpos
          linarith
      have hb := defect_height_bound globalLocal hvalid h hT fT fU fV hfee hbig
      have hfilt : ({2, 3, 5} : Finset ℕ).filter Nat.Prime = {2, 3, 5} := by decide
      rw [hfilt] at hb
      have hsum_eval : ∑ p ∈ ({2, 3, 5} : Finset ℕ), fee p * log p =
          fee 2 * log 2 + fee 3 * log 3 + fee 5 * log 5 := by
        simp [add_assoc]
      rw [hsum_eval] at hb
      have hfee_le (p : ℕ) : fee p ≤ 3 / 4 := by dsimp [fee]; split_ifs <;> norm_num
      have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
      have hlog3 : 0 ≤ log 3 := log_nonneg (by norm_num)
      have hlog5 : 0 ≤ log 5 := log_nonneg (by norm_num)
      have hsum_bound : fee 2 * log 2 + fee 3 * log 3 + fee 5 * log 5 ≤
          0.56758 * log 2 + (3 / 4) * log 3 + (3 / 4) * log 5 := by
        rcases h235 with h2 | h3 | h5
        · have : fee 2 = 0.56758 := if_pos h2
          rw [this]; nlinarith [hfee_le 3, hfee_le 5]
        · have : fee 3 = 0.56758 := if_pos h3
          rw [this]
          have h23 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
          nlinarith [hfee_le 2, hfee_le 5]
        · have : fee 5 = 0.56758 := if_pos h5
          rw [this]
          have h25 : log 2 ≤ log 5 := log_le_log (by norm_num) (by norm_num)
          nlinarith [hfee_le 2, hfee_le 3]
      have hcontra : log 2 / 2 + 2.020 + (0.56758 * log 2 + (3 / 4) * log 3 + (3 / 4) * log 5) <
          (0.56758 - 1 / 2) * (log 5 + 100 * log 2) := by
        beal_num
      linarith
    have hT1 : T < 5 * 2 ^ 100 := by
      by_contra! hge
      have hle : log 5 + 100 * log 2 ≤ log T := by
        have hEq : log ((5 * 2 ^ 100 : ℕ) : ℝ) = log 5 + 100 * log 2 := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
            log_mul (by norm_num) (by positivity), log_pow]
          norm_num
        rw [← hEq]; exact log_le_log (by positivity) (by exact_mod_cast hge)
      linarith
    have hT2 : T < 3 ^ 11 * 2 ^ 85 := by
      have : 5 * 2 ^ 100 ≤ 3 ^ 11 * 2 ^ 85 := by norm_num
      omega
    exact ⟨hT1, hT2⟩
  have fA4 : FullOutside ({2, 3, 5} : Finset ℕ) 4 A := fun p hp hpS hd => le_trans (by decide) (fA p hp hpS hd)
  have fB4 : FullOutside ({2, 3, 5} : Finset ℕ) 4 B := fun p hp hpS hd => le_trans (by decide) (fB p hp hpS hd)
  have fC4 : FullOutside ({2, 3, 5} : Finset ℕ) 4 C := fun p hp hpS hd => le_trans (by decide) (fC p hp hpS hd)
  have hBC_lt : C < 5 * 2 ^ 100 ∧ B < 3 ^ 11 * 2 ^ 85 := by
    rcases hsum_eqn with e | e | e
    · obtain ⟨h1, h2⟩ := hmain hprim e fA fB4 fC4 h1A (.inl (dvd_mul_right 2 _))
      omega
    · obtain ⟨h1, h2⟩ := hmain hprim.bac e fB fA4 fC4 h1B (.inr (.inl (dvd_mul_right 3 _)))
      omega
    · obtain ⟨h1, h2⟩ := hmain hprim.cab e fC fA4 fB4 h1C (.inr (.inr (dvd_mul_right 5 _)))
      omega
  obtain ⟨hC_lt, hB_lt⟩ := hBC_lt
  constructor
  · by_contra! hge
    have : 5 * (2 ^ 20) ^ 5 ≤ C := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hge 5)
    have : 5 * (2 ^ 20) ^ 5 = 5 * 2 ^ 100 := by norm_num
    omega
  · by_contra! hge
    have : 3 * (9 * 2 ^ 17) ^ 5 ≤ B := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hge 5)
    have : 3 * (9 * 2 ^ 17) ^ 5 = 3 ^ 11 * 2 ^ 85 := by norm_num
    omega

end GeneralizedBeal
