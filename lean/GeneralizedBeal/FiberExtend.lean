import OAI.NumberTheory.Beal.Cyclic.FiberGlobal
import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Numerics
import OAI.NumberTheory.Beal.PrimitiveSum

/-!
# The `Fiber.four` height bound with low valuations on the measured term

OpenAI's `Fiber.bound` (`OAI.NumberTheory.Beal.Cyclic.FiberGlobal`) requires, at every
prime, the valuation `t` of the measured term `X - Y` to be `0` or at least the threshold `M`.
For equations with coefficients the measured term can have valuation `1 ≤ t < M` at the
primes of the coefficients. This file allows that case: such a prime contributes the inactive
local estimate only, with gain `-tax` (the branch `ExtInput.low`).

The global part (`envelope`, `Roots`, `localPair`, `boundExt`) follows the proof of
`Fiber.bound` in `openai/math` (Apache 2.0) line by line; only the local input changes.
We also check the order-5 threshold `Fiber.four.Valid 5 0.56758`.
-/

noncomputable section
set_option autoImplicit false

namespace GeneralizedBeal

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber
open OAI.NumberTheory.Beal.Cyclic.Shape

/-- The global spectral inequality of `OAI.NumberTheory.Beal`. -/
theorem globalLocal : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

/-- Order-5 threshold for `Fiber.four`: gain slope `0.56758` (the exact supremum is
`0.567589…`). -/
lemma valid_four_five : Fiber.four.Valid 5 0.56758 := by
  constructor <;> simp [unitGain, Fiber.q, minM, Fiber.s, score, weightLog, same, cap] <;> beal_num

/-- Local input at one prime: either OpenAI's `Fiber.Input`, or the low branch, where the
measured term may have any valuation and only the inactive estimate is used. -/
inductive ExtInput {p : Nat.Primes} (F : Fiber) (M j : ℝ)
    (X Y : PadicAlgCl p.val) (g : ℝ) : Prop where
  | std (h : F.Input M j X Y g)
  | low {x y tax : ℝ}
      (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
      (nn : 0 ≤ tax) (le : g ≤ -tax)

/-- The inactive estimate of `FiberLocal.inactive`, for `Fiber.four`. -/
private lemma four_inactive {p : Nat.Primes} {X Y r : PadicAlgCl p.val} {x y tax : ℝ}
    (hx : Fiber.four.Pays X x tax) (hy : Fiber.four.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ Fiber.four.k = X / Y) :
    Fiber.four.s.Local p Fiber.four.q r (-tax - Fiber.four.loss p.val) := by
  have hk : VExact p.val (2 : PadicAlgCl p.val) (if p.val = 2 then (1 : ℝ) else 0) :=
    VExact.two
  have vx := hx.nonneg
  have vy := hy.nonneg
  have hp : JExact (r ^ 2) (x - y) (x - y - (tax + (x + y) / 4)) := by
    have hr2 : r ^ 2 = X / Y := by simpa [Fiber.k] using hr
    rw [hr2]
    have hx' : JExact X x (x - (tax + (x + y) / 4)) :=
      hx.rebate.mono (by rw [d_four]; linarith)
    have hy' : JExact Y y (y - (tax + (x + y) / 4)) :=
      hy.rebate.mono (by rw [d_four]; linarith)
    exact JExact.div_loss hx' hy'
  have h := hp.of_pow (n := 2) (by simpa using hk)
  rw [sub_sub _ (tax + _) _] at h
  have abs_eq : |x - y| = x + y := by
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonpos (by linarith)]; linarith only [cop, min_eq_left hxy]
    · rw [abs_of_nonneg (by linarith)]; linarith only [cop, min_eq_right hxy]
  have hD : 0 ≤ tax + (x + y) / 4 + (if p.val = 2 then (1 : ℝ) else 0) := by
    split_ifs <;> linarith
  refine .inactive h hD (le_min ?_ ?_)
  · simp only [Fiber.s, Fiber.loss, Shape.vd, Shape.wild, Shape.n]
    split_ifs <;> linarith
  · simp only [abs_div, abs_eq, Nat.cast_ofNat, abs_two]
    simp only [Fiber.s, Fiber.loss, Shape.vd, Shape.wild, Shape.n]
    split_ifs <;> norm_num <;> linarith

private lemma ExtInput.padMin {p : Nat.Primes} {M j : ℝ} {X Y a b : PadicAlgCl p.val} {g : ℝ}
    (h : ExtInput Fiber.four M j X Y g)
    (ha : a ^ Fiber.four.k = X) (hb : b ^ Fiber.four.k = Y) :
    Fiber.four.s.padMin a b = 0 := by
  cases h with
  | std hs => exact hs.padMin ha hb
  | low hx hy cop _ _ =>
    subst X Y
    have vx := hx.one.val.of_pow Fiber.four.k_pos.ne'
    have vy := hy.one.val.of_pow Fiber.four.k_pos.ne'
    rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
    rw [cop, zero_div, mul_zero]

private lemma ExtInput.gain {p : Nat.Primes} {M j : ℝ} {X Y r : PadicAlgCl p.val} {g : ℝ}
    (hvalid : Fiber.four.Valid M j) (h : ExtInput Fiber.four M j X Y g)
    (hr : r ^ Fiber.four.k = X / Y) :
    ∃ a b, Fiber.four.s.Local p Fiber.four.q r a ∧
      Fiber.four.s.Local p Fiber.four.q (Fiber.four.mate r) b ∧
      2 * (g - Fiber.four.loss p.val) ≤ a + b := by
  cases h with
  | std hs => exact hs.gain hvalid hr
  | @low x y tax hx hy cop nn le =>
    refine ⟨_, _, four_inactive hx hy cop nn hr,
      four_inactive hx hy cop nn ((Fiber.four.mate_pow r).trans hr), ?_⟩
    linarith

/-! ### Global part, following `Fiber.bound` -/

private def OK (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

private lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h

variable {ι : Type}

private lemma avoids {F : Fiber} {X Y : ι → Qbar} (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold Fiber.k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)

private lemma envelope [Fintype ι] {F : Fiber} {X Y : ι → Qbar} (fam : F.Family X Y)
    (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, OK r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : OK r := by
    obtain ⟨i, eq⟩ := (mem r).mp hr
    exact avoids fam i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i, h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h | ⟨r, h, rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i, eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.map σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h | ⟨r, h, rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩

private lemma arch_pow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ) / F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), Fiber.d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

private structure Roots (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i) ^ F.k = X
  hb : ∀ i, (b i) ^ F.k = Y
  mate : a false / b false = F.mate (a true / b true)

private lemma roots (F : Fiber) (X Y : Qbar) : Nonempty (Roots F X Y) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_ | _) <;> simp [mate_pow, ha]
  · unfold Fiber.mate; split <;> simp [neg_div]

private lemma localPair {M j : ℝ} (h : Fiber.four.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots Fiber.four X Y) {g : ℝ}
    (inp : ExtInput Fiber.four M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, Fiber.four.s.Local p Fiber.four.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        Fiber.four.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - Fiber.four.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i)) ^ Fiber.four.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i)) ^ Fiber.four.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a, b, ha, hb, ge⟩ :=
    inp.gain h (show (σ (rt.a true) / σ (rt.b true)) ^ Fiber.four.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (Fiber.four.mate z) = Fiber.four.mate (σ z) := by
        unfold Fiber.mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

/-- `Fiber.bound` with the extended local input. -/
theorem boundExt [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) {M j : ℝ} (h : Fiber.four.Valid M j)
    {X Y : ι → Qbar} (fam : Fiber.four.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, Fiber.four.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, ExtInput Fiber.four M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + Fiber.four.expense (Fintype.card ι) := by
  let t (i : ι) := (roots Fiber.four (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w, hw⟩ := Fiber.four.s.exists_root Qbar
  obtain ⟨R, mem, card, avoid, stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have sumLoss : HasPrimeSum (fun p : Nat.Primes => Fiber.four.loss p.val)
      Fiber.four.totalLoss := by
    simpa [Fiber.loss, Fiber.s, Shape.vd, Shape.wild, Shape.n, Fiber.totalLoss] using
      HasPrimeSum.two
  have net := sum.sub sumLoss
  rw [Fiber.expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global Fiber.four.s w R a b Fiber.four.q A _ _ hw stable avoid ab Fiber.four.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u, inp, ge⟩ := atFinite p σ
    choose f loc total using fun i => localPair h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : Fiber.four.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := Fiber.four.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_, ab (Classical.ofNonempty)⟩
    gcongr
    rw [Fiber.d, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * Fiber.four.k : ℝ) := by
      exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg Fiber.four.s.n)]

/-- The extended `Fiber.four` height bound for a pair of integers `X, Y` (the measured
term is `X - Y`), as in OpenAI's `on_PrimSum`. -/
theorem four_bound (global : Global Shape.Local) {M j : ℝ} (hvalid : Fiber.four.Valid M j)
    {X Y : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0) (hXY : X ≠ Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (hsum : HasPrimeSum g G)
    (hbig : 9 ≤ A)
    (hinf : log ((X.natAbs : ℝ) ^ (2 / Fiber.four.d) + (Y.natAbs : ℝ) ^ (2 / Fiber.four.d)) ≤ A)
    (hfin : ∀ p : Nat.Primes,
      ExtInput Fiber.four M j (X : PadicAlgCl p.val) (Y : PadicAlgCl p.val) (g p)) :
    G ≤ A + Fiber.four.expense 1 := by
  have fam : Fiber.four.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have x : (X : Qbar) ≠ 0 := by exact_mod_cast hX
    have y : (Y : Qbar) ≠ 0 := by exact_mod_cast hY
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast hXY
    exact ⟨fun _ => x, fun _ => y, fun _ => xy, fun h => absurd h (by decide), by simp⟩
  rw [← Fintype.card_unit]
  refine boundExt global hvalid fam hsum hbig ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [Fiber.arch, norm, norm]
    exact hinf
  · intro p σ
    rw [map_intCast, map_intCast]
    exact ⟨fun _ => g p, fun _ => hfin p, by simp⟩

end GeneralizedBeal
