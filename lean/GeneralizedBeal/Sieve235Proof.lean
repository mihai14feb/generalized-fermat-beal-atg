import GeneralizedBeal.Sieve235
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Prime

/-!
# Soundness proof for `GeneralizedBeal.Sieve235` (`M = 110` wheel)

Proves that whenever `checkBatch lo n = true`, there is no non-trivial primitive
solution `(x, y, z)` to `2x^5 + 3y^5 = 5z^5` with `z = 2*(lo + i) + 1` (`i < n`)
and `|y| < 9 * 2^17 = 1,179,648`.
-/

set_option autoImplicit false

namespace GeneralizedBeal.Sieve235

/-- A hypothetical non-trivial primitive solution `(x, y, z)` with `z > 0`. -/
structure Point235 (z : ℕ) (y : ℤ) : Prop where
  hz_pos : 0 < z
  hy_ne : y ≠ 0
  hcop : z.Coprime y.natAbs
  hne_triv : ¬ (z = 1 ∧ y = 1)
  hpow : ∃ x : ℤ, x ≠ 0 ∧ 2 * x ^ 5 + 3 * y ^ 5 = 5 * (z : ℤ) ^ 5

/-! ### Bit-level soundness lemmas -/

private theorem unionBit {n k a : ℕ} {f : ℕ → ℕ} (ha : a < n)
    (h : (f a).testBit k) : (unionBits n f).testBit k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((f n) ||| unionBits n f).testBit k = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le (show a ≤ n by omega) with hlt | heq
    · exact .inr (ih hlt)
    · exact .inl (heq ▸ h)

private theorem low_eq (n : ℕ) : low n = 2 ^ n - 1 := by
  unfold low
  change (1 <<< n) - 1 = _
  rw [Nat.one_shiftLeft]

private theorem testBit_low {n k : ℕ} (hk : k < n) : (low n).testBit k := by
  rw [low_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private theorem shift_test {m k s : ℕ} (h : m.testBit k) :
    (m <<< s).testBit (s + k) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), by simpa using h⟩

private theorem copiesMul_mul_succ {q n w : ℕ} (hq : 0 < q) :
    copiesMul q (n + 1) * w = 2 ^ q * (copiesMul q n * w) + w := by
  have hp : 2 ≤ 2 ^ q := Nat.one_lt_two_pow (by omega)
  have hf (b : ℕ) : copiesMul q b * w = (∑ i ∈ Finset.range b, (2 ^ q) ^ i) * w := by
    rw [Nat.geomSum_eq hp, copiesMul, low_eq, low_eq, pow_mul]
    rfl
  rw [hf, hf, geom_sum_succ, add_mul, mul_assoc, one_mul]

private theorem copiesMul_bit {q n w k : ℕ} (hq : 0 < q) (hw : w < 2 ^ q)
    (hk : k < q * n) : (copiesMul q n * w).testBit k = w.testBit (k % q) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [Nat.mul_succ] at hk
    rw [copiesMul_mul_succ hq, Nat.testBit_two_pow_mul_add _ hw]
    split
    next h => rw [Nat.mod_eq_of_lt h]
    next h =>
      have he : (k - q) % q = k % q := by
        rw [← Nat.add_mod_right (k - q) q, Nat.sub_add_cancel (by omega)]
      rw [ih (by omega), he]

/-! ### Fifth-power residue table soundness -/

private theorem duplicate_column {q d v : ℕ} (hv : v < q + q)
    (h : d.testBit (v % q * q)) :
    (d ||| (d <<< (q * q))).testBit (v * q) := by
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hv' : v < q
  · rw [Nat.mod_eq_of_lt hv'] at h
    exact .inl h
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hv')
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (show u < q by omega)] at h
    right
    rw [add_mul]
    exact shift_test h

private theorem dots_bit {z : ℕ} {y : ℤ} (pt : Point235 z y) {q v : ℕ} (hq : 0 < q)
    (hv : v < q + q) (hvEq : (v : ZMod q) = 5 * (z : ZMod q) ^ 5 - 3 * (y : ZMod q) ^ 5) :
    (dots q).testBit (v * q) := by
  obtain ⟨x, _, hx⟩ := pt.hpow
  let a : ℕ := (x % (q : ℤ)).toNat
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have ha_eq : (a : ℤ) = x % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x hqZ.ne')
  have ha_lt : a < q := by
    have : (a : ℤ) < q := by rw [ha_eq]; exact Int.emod_lt_of_pos x hqZ
    exact_mod_cast this
  have ha_zmod : (a : ZMod q) = (x : ZMod q) := by
    rw [← Int.cast_natCast, ha_eq, ZMod.intCast_mod]
  let r := (2 * a ^ 5) % q
  have hr_lt : r < q := Nat.mod_lt _ hq
  have hr_zmod : (r : ZMod q) = 2 * (x : ZMod q) ^ 5 := by
    dsimp [r]; rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ha_zmod]; norm_cast
  have hvr : (v : ZMod q) = (r : ZMod q) := by
    rw [hvEq, hr_zmod]
    have hx' := congrArg (fun u : ℤ => (u : ZMod q)) hx
    push_cast at hx'
    linear_combination -hx'
  unfold dots
  apply duplicate_column hv
  apply unionBit ha_lt
  change (1 <<< (r * q)).testBit (v % q * q) = true
  rw [Nat.one_shiftLeft]
  have hmod_eq : v % q = r := by
    have hvq : ((v % q : ℕ) : ZMod q) = (r : ZMod q) := by rw [ZMod.natCast_mod, hvr]
    haveI : NeZero q := ⟨hq.ne'⟩
    have hv1 := congrArg ZMod.val hvq
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq), ZMod.val_natCast_of_lt hr_lt] at hv1
  rw [hmod_eq]
  exact Nat.testBit_two_pow_self

private theorem rowFrom_bit {z : ℕ} {y : ℤ} (pt : Point235 z y) {q t step b : ℕ}
    (hq : 0 < q) (ht : t < q) (hy : (y : ZMod q) = step * t - b) :
    (rowFrom q (table q step b) (low q) z).testBit t := by
  let zm := z % q
  let z2 := (zm * zm) % q
  let z4 := (z2 * z2) % q
  let z5 := (5 * ((z4 * zm) % q)) % q
  have hz5_lt : z5 < q := Nat.mod_lt _ hq
  have hz5_eq : (z5 : ZMod q) = 5 * (z : ZMod q) ^ 5 := by
    dsimp [z5, z4, z2, zm]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
    ring
  let u := (step * t + (q - b % q)) % q
  let r := (3 * u ^ 5) % q
  have hr_lt : r < q := Nat.mod_lt _ hq
  have hu_eq : (u : ZMod q) = (y : ZMod q) := by
    dsimp [u]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ hq).le,
      ZMod.natCast_mod, ZMod.natCast_self, hy, zero_sub, sub_eq_add_neg]
  have hr_eq : (r : ZMod q) = 3 * (y : ZMod q) ^ 5 := by
    dsimp [r]; rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, hu_eq]; norm_cast
  change (((table q step b) >>> (z5 * q)) &&& low q).testBit t = true
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
  refine ⟨?_, testBit_low ht⟩
  apply unionBit ht
  change ((dots q) >>> ((q - r) * q - t)).testBit (z5 * q + t) = true
  rw [Nat.testBit_shiftRight]
  have hge : t ≤ (q - r) * q := by
    have h1 : 1 ≤ q - r := by omega
    have h2 : q ≤ (q - r) * q := by simpa using Nat.mul_le_mul_right q h1
    omega
  have hidx : (q - r) * q - t + (z5 * q + t) = (z5 + (q - r)) * q := by
    rw [add_mul]
    generalize (q - r) * q = P at hge ⊢
    generalize z5 * q = Q
    omega
  rw [hidx]
  apply dots_bit pt hq (by omega)
  rw [Nat.cast_add, Nat.cast_sub hr_lt.le, ZMod.natCast_self, hz5_eq, hr_eq]
  ring

private theorem rowFrom_bound (q tbl z : ℕ) :
    rowFrom q tbl (low q) z < 2 ^ q := by
  have h : rowFrom q tbl (low q) z ≤ low q := Nat.and_le_right
  have h2 : low q < 2 ^ q := by
    rw [low_eq]
    have := Nat.two_pow_pos q
    omega
  exact lt_of_le_of_lt h h2

private theorem base_bit {z : ℕ} {y : ℤ} (pt : Point235 z y) {q t : ℕ}
    (hq : 0 < q) (ht : t < width)
    (hy : (y : ZMod q) = (M : ZMod q) * t - bias) :
    (copiesMul q (width / q + 1) * rowFrom q (table q M bias) (low q) z).testBit t := by
  have hlt : t < q * (width / q + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div width q
    have := Nat.mod_lt width hq
    omega
  rw [copiesMul_bit hq (rowFrom_bound ..) hlt]
  apply rowFrom_bit pt hq (Nat.mod_lt _ hq)
  rw [hy, ZMod.natCast_mod]

/-! ### Modular obstructions (`skipZ` and `y ≡ z (mod 10)`) -/

private theorem no_sol_mod_prime {p : ℕ} (hp : p.Prime)
    (hnone : ∀ a : ZMod p, (2 : ZMod p) * a ^ 5 + 3 ≠ 0)
    {z : ℕ} {y : ℤ} (pt : Point235 z y) (hz : z % p = 0) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, _, heq⟩ := pt.hpow
  have hpz : p ∣ z := Nat.dvd_of_mod_eq_zero hz
  have hpy_ndvd : ¬ p ∣ y.natAbs := fun hpy =>
    hp.not_dvd_one (pt.hcop.gcd_eq_one ▸ Nat.dvd_gcd hpz hpy)
  have hy_ne0 : (y : ZMod p) ≠ 0 := by
    intro h0
    have hpdvd : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0
    exact hpy_ndvd (Int.natCast_dvd.mp hpdvd)
  have hz_eq0 : (z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z p).mpr hpz
  have hmod := congrArg (fun u : ℤ => (u : ZMod p)) heq
  push_cast at hmod
  rw [hz_eq0, zero_pow (by decide : 5 ≠ 0), mul_zero] at hmod
  have hy5 : (y : ZMod p) ^ 5 ≠ 0 := pow_ne_zero 5 hy_ne0
  have hratio : 2 * ((x : ZMod p) / (y : ZMod p)) ^ 5 + 3 = 0 := by
    have e : 2 * ((x : ZMod p) / (y : ZMod p)) ^ 5 + 3 =
        (2 * (x : ZMod p) ^ 5 + 3 * (y : ZMod p) ^ 5) / (y : ZMod p) ^ 5 := by
      field_simp
    rw [e, hmod, zero_div]
  exact hnone ((x : ZMod p) / (y : ZMod p)) hratio

private theorem z_mod_five_ne_zero {z : ℕ} {y : ℤ} (pt : Point235 z y) : z % 5 ≠ 0 := by
  intro hz5
  obtain ⟨x, _, heq⟩ := pt.hpow
  have h5z : 5 ∣ z := Nat.dvd_of_mod_eq_zero hz5
  have h5y_ndvd : ¬ 5 ∣ y.natAbs := fun h5y =>
    Nat.prime_five.not_dvd_one (pt.hcop.gcd_eq_one ▸ Nat.dvd_gcd h5z h5y)
  have hy_ne0 : (y : ZMod 5) ≠ 0 := by
    intro h0
    exact h5y_ndvd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp h0))
  have hmod25 := congrArg (fun u : ℤ => (u : ZMod 25)) heq
  push_cast at hmod25
  have h5z_zmod : (5 : ZMod 25) * (z : ZMod 25) ^ 5 = 0 := by
    obtain ⟨k, hk⟩ := h5z
    rw [hk]
    push_cast
    have h25 : (25 : ZMod 25) = 0 := by decide
    have e : (5 : ZMod 25) * (5 * (k : ZMod 25)) ^ 5 = 25 * (625 * (k : ZMod 25) ^ 5) := by
      ring
    rw [e, h25, zero_mul]
  rw [h5z_zmod] at hmod25
  have hcheck : ∀ a b : ZMod 25, 2 * a ^ 5 + 3 * b ^ 5 = 0 → b.val % 5 = 0 := by
    decide +kernel
  have hb5 := hcheck (x : ZMod 25) (y : ZMod 25) hmod25
  have h5y : (5 : ℤ) ∣ y := by
    have h25 : (y : ZMod 25).val % 5 = 0 := hb5
    have hmod5 : (y : ZMod 5) = 0 := by
      have : ∀ u : ZMod 25, u.val % 5 = 0 →
          (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) u = 0 := by
        decide +kernel
      simpa using this (y : ZMod 25) h25
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp hmod5
  exact h5y_ndvd (Int.natCast_dvd.mp h5y)

private theorem skipZ_false {z : ℕ} {y : ℤ} (pt : Point235 z y) :
    skipZ z = false := by
  suffices h : skipZ z ≠ true by cases h' : skipZ z <;> simp_all
  intro h
  unfold skipZ at h
  simp only [Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with ((((((((((h5 | h11) | h31) | h41) | h101) | h131) | h151) | h191) | h211) | h241) | h251) | h271
  · exact z_mod_five_ne_zero pt h5
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h11
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h31
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h41
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h101
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h131
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h151
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h191
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h211
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h241
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h251
  · exact no_sol_mod_prime (by norm_num) (by decide +kernel) pt h271

private theorem y_mod_five_eq {z : ℕ} {y : ℤ} (pt : Point235 z y) :
    (y : ZMod 5) = (z : ZMod 5) := by
  obtain ⟨x, _, heq⟩ := pt.hpow
  have hmod25 := congrArg (fun u : ℤ => (u : ZMod 25)) heq
  push_cast at hmod25
  have hcheck : ∀ a b c : ZMod 25, 2 * a ^ 5 + 3 * b ^ 5 = 5 * c ^ 5 →
      (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) b =
      (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) c := by
    decide +kernel
  simpa using hcheck (x : ZMod 25) (y : ZMod 25) (z : ZMod 25) hmod25

private theorem y_mod_two_eq {z : ℕ} {y : ℤ} (pt : Point235 z y) (hz : z % 2 = 1) :
    y % 2 = 1 := by
  obtain ⟨x, _, hx⟩ := pt.hpow
  have h2 := congrArg (fun u : ℤ => (u : ZMod 2)) hx
  push_cast at h2
  have hz2 : (z : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod z 2, hz, Nat.cast_one]
  rw [hz2] at h2
  have key : ∀ a b : ZMod 2, 2 * a ^ 5 + 3 * b ^ 5 = 5 * 1 ^ 5 → b = 1 := by decide
  have hy2 := key _ _ h2
  rcases Int.emod_two_eq_zero_or_one y with h | h
  · exfalso
    have h0 : (y : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mpr (Int.dvd_of_emod_eq_zero h)
    rw [h0] at hy2
    exact absurd hy2 (by decide)
  · exact h

private theorem y_mod_ten_eq {z : ℕ} {y : ℤ} (pt : Point235 z y) (hz : z % 2 = 1) :
    y % 10 = (z % 10 : ℕ) := by
  have hy2 : y % 2 = 1 := y_mod_two_eq pt hz
  have hy5 : (y : ZMod 5) = (z : ZMod 5) := y_mod_five_eq pt
  have h5 : (5 : ℤ) ∣ (y - z) := by
    have : ((y - z : ℤ) : ZMod 5) = 0 := by push_cast; rw [hy5, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y - z) 5).mp this
  obtain ⟨k, hk⟩ := h5
  omega

private theorem choices11_mod (z : ℕ) : choices11 (z % 11) = choices11 z := by
  unfold choices11
  rw [show (z % 11).mod 11 = z.mod 11 from Nat.mod_mod z 11]

private theorem get_digit11 {z : ℕ} {y : ℤ} (pt : Point235 z y) :
    ∃ d11 ∈ choices11 z, d11 ≤ 100 ∧ ∃ a : ℤ, (100 : ℤ) * y = d11 + 110 * a := by
  obtain ⟨x, _, heq⟩ := pt.hpow
  have hz11 : z % 11 ≠ 0 := fun h => no_sol_mod_prime (by norm_num) (by decide +kernel) pt h
  obtain ⟨t, ht, htEq⟩ : ∃ t : ℕ, t < 11 ∧ (t : ℤ) = (10 * y) % 11 :=
    ⟨((10 * y) % 11).toNat, by omega, by omega⟩
  have hmod11 := congrArg (fun u : ℤ => (u : ZMod 11)) heq
  push_cast at hmod11
  have hty : (10 * (y : ZMod 11)) = ((t : ℕ) : ZMod 11) := by
    have e : ((10 * y : ℤ) : ZMod 11) = ((t : ℤ) : ZMod 11) := by
      rw [ZMod.intCast_eq_intCast_iff']
      push_cast
      omega
    push_cast at e
    exact e
  have hc_ne : (z : ZMod 11) ≠ 0 := by
    intro h0
    exact hz11 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff z 11).mp h0))
  have key : ∀ a b c : ZMod 11, c ≠ 0 → 2 * a ^ 5 + 3 * b ^ 5 = 5 * c ^ 5 →
      10 * (10 * b).val ∈ choices11 c.val := by
    decide +kernel
  have hres := key (x : ZMod 11) (y : ZMod 11) (z : ZMod 11) hc_ne hmod11
  rw [hty, ZMod.val_natCast_of_lt ht, ZMod.val_natCast 11 z, choices11_mod] at hres
  refine ⟨10 * t, hres, by omega, (10 * y) / 11, ?_⟩
  push_cast
  omega

private theorem wheel_decomp {z : ℕ} {y : ℤ} (pt : Point235 z y)
    (hz_odd : z % 2 = 1) (hy : y.natAbs < 9 * 2 ^ 17) :
    ∃ d11 ∈ choices11 z, ∃ t : ℕ,
      padStep ≤ t ∧ t < width ∧
        ((M : ℤ) * t - bias) + ((11 * (z % 10) + d11 : ℕ) : ℤ) = y := by
  obtain ⟨d11, h11, hd11, a11, e11⟩ := get_digit11 pt
  have hy10 := y_mod_ten_eq pt hz_odd
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = y / 10 + a11 - y := ⟨_, rfl⟩
  have hz10 : z % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hy_eq : y = ((11 * (z % 10) + d11 : ℕ) : ℤ) + 110 * k := by
    push_cast
    omega
  have hy' : y.natAbs < 1179648 := by simpa using hy
  have hy_bound : -(1179647 : ℤ) ≤ y ∧ y ≤ 1179647 := by omega
  refine ⟨d11, h11, (k + 11000).toNat, ?_, ?_, ?_⟩
  · unfold padStep; push_cast at hy_eq; omega
  · unfold width; push_cast at hy_eq; omega
  · unfold M bias; push_cast at hy_eq ⊢; omega

/-! ### Prime shift bit soundness -/

private theorem shifted_prime_bit {z : ℕ} {y : ℤ} (pt : Point235 z y)
    {q d t : ℕ}
    (hq_pos : 0 < q) (hq_le : q ≤ 271) (hq_inv : (M * negInv q + 1) % q = 0)
    (ht_lo : padStep ≤ t) (ht_hi : t < width)
    (hyeq : ((M : ℤ) * t - bias) + (d : ℤ) = y) :
    ((copiesMul q (width / q + 1) * rowFrom q (table q M bias) (low q) z) <<<
      shiftOf q (negInv q) d).testBit t = true := by
  have hsh : shiftOf q (negInv q) d ≤ padStep := by
    have : shiftOf q (negInv q) d < q := Nat.mod_lt _ hq_pos
    unfold padStep; omega
  have hspec : (M : ZMod q) * (shiftOf q (negInv q) d : ZMod q) = -(d : ZMod q) := by
    have h : (M : ZMod q) * (negInv q : ZMod q) + 1 = 0 := by
      rw [← Nat.cast_mul, ← Nat.cast_add_one, ← ZMod.natCast_mod, hq_inv]; simp
    change (M : ZMod q) * (((negInv q * d) % q : ℕ) : ZMod q) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_one_mul]
  have ht_eq : t = shiftOf q (negInv q) d + (t - shiftOf q (negInv q) d) := by omega
  rw [ht_eq]
  apply shift_test
  apply base_bit pt hq_pos (by omega)
  have hcast := congrArg (fun u : ℤ => (u : ZMod q)) hyeq.symm
  push_cast at hcast
  rw [hcast, Nat.cast_sub (by omega)]
  linear_combination hspec

private theorem not_empty {m k : ℕ} (h : m.testBit k) : m.beq 0 = false := by
  have hm : m ≠ 0 := by rintro rfl; simp at h
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact hm

private theorem shift_not_empty {p s k : ℕ} (h : (p <<< s).testBit k) : p.beq 0 = false := by
  have hp : p ≠ 0 := by rintro rfl; simp [Nat.zero_shiftLeft] at h
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact hp

private theorem allBits_ok {p : ℕ → Bool} {fuel start m k : ℕ}
    (h : allBits p fuel start m) (hm : m.testBit k) : p (start + k) := by
  induction fuel generalizing start m k with
  | zero =>
    change (m.beq 0 || ((m.beq 1) && p start)) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    have he : m = 1 := Nat.eq_of_beq_eq_true h.1
    rw [he, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
    simpa [hm] using h.2
  | succ fuel ih =>
    let w := 1 <<< fuel
    change (m.beq 0 || (allBits p fuel start (m &&& low w) &&
      allBits p fuel (start + w) (m >>> w))) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    by_cases hk : k < w
    · apply ih h.1
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, testBit_low hk⟩
    · have he : w + (k - w) = k := by omega
      have hm' : (m >>> w).testBit (k - w) := by rw [Nat.testBit_shiftRight, he, hm]
      simpa only [add_assoc, he] using ih h.2 hm'

private theorem reject235_ok {z : ℕ} {y : ℤ} (h : reject235 z y = true)
    (pt : Point235 z y) : False := by
  obtain ⟨x, hx0, heq⟩ := pt.hpow
  have hnum : (5 * (z : ℤ) ^ 5 - 3 * y ^ 5).natAbs = 2 * x.natAbs ^ 5 := by
    have : 5 * (z : ℤ) ^ 5 - 3 * y ^ 5 = 2 * x ^ 5 := by linarith
    simp [this, Int.natAbs_mul, Int.natAbs_pow]
  have hmod2 : (2 * x.natAbs ^ 5) % 2 = 0 := by omega
  have hdiv2 : (2 * x.natAbs ^ 5) / 2 = x.natAbs ^ 5 := by omega
  have hne0 : 2 * x.natAbs ^ 5 ≠ 0 := by
    have : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
    positivity
  unfold reject235 at h
  dsimp only at h
  rw [hnum, hmod2, hdiv2] at h
  generalize bisect5 (x.natAbs ^ 5) 21 0 = a at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ((((hy0 | htriv) | hcop) | h0) | hne) | ⟨hlt1, hlt2⟩
  · exact pt.hy_ne hy0
  · exact pt.hne_triv htriv
  · exact hcop pt.hcop.gcd_eq_one
  · omega
  · exact hne0 hne
  · rcases le_or_gt x.natAbs a with hxa | hxa
    · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa 5) hlt1
    · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa 5) hlt2

/-! ### Main soundness theorems -/

private theorem rec_of_false {X c : Bool}
    (h : Bool.rec (motive := fun _ => Bool) X true c = true) (hc : c = false) : X = true := by
  subst hc
  exact h

private theorem or_false_of {a b : Bool} (ha : a = false) (hb : b = false) :
    (a || b) = false := by
  subst ha
  subst hb
  rfl

private theorem band {t a b : ℕ} (ha : a.testBit t = true) (hb : b.testBit t = true) :
    (a &&& b).testBit t = true := by
  rw [Nat.testBit_and, ha, hb]
  rfl

theorem checkZ_ok {z : ℕ} {y : ℤ} (h : checkZ z = true)
    (pt : Point235 z y) (hz_odd : z % 2 = 1) (hy : y.natAbs < 9 * 2 ^ 17) : False := by
  obtain ⟨d11, h11, t, ht_lo, ht_hi, hyeq⟩ := wheel_decomp pt hz_odd hy
  have hb211 := shifted_prime_bit pt (q := 211) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb241 := shifted_prime_bit pt (q := 241) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb131 := shifted_prime_bit pt (q := 131) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb191 := shifted_prime_bit pt (q := 191) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb41 := shifted_prime_bit pt (q := 41) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb61 := shifted_prime_bit pt (q := 61) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb31 := shifted_prime_bit pt (q := 31) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb151 := shifted_prime_bit pt (q := 151) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb181 := shifted_prime_bit pt (q := 181) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb271 := shifted_prime_bit pt (q := 271) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb71 := shifted_prime_bit pt (q := 71) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  have hb251 := shifted_prime_bit pt (q := 251) (by norm_num) (by norm_num) (by decide +kernel)
    ht_lo ht_hi hyeq
  -- `skipZ z = false`, then none of the eight forced masks is empty.
  unfold checkZ at h
  have h1 := rec_of_false h (skipZ_false pt)
  dsimp only at h1
  have h2 := rec_of_false h1
    (or_false_of (or_false_of (or_false_of (or_false_of (or_false_of (or_false_of
      (or_false_of (shift_not_empty hb211) (shift_not_empty hb241)) (shift_not_empty hb131))
      (shift_not_empty hb191)) (shift_not_empty hb41)) (shift_not_empty hb61))
      (shift_not_empty hb31)) (shift_not_empty hb151))
  -- The digit of `y` passes every mask, so the exact test is reached.
  have hd := List.all_eq_true.mp h2 d11 h11
  unfold checkDigit at hd
  dsimp only at hd
  have hm8 := band (band (band (band (band (band (band (band (testBit_low ht_hi) hb211) hb241)
    hb131) hb191) hb41) hb61) hb31) hb151
  have hd9 := rec_of_false hd (not_empty hm8)
  have hm9 := band hm8 hb181
  have hd10 := rec_of_false hd9 (not_empty hm9)
  have hm10 := band hm9 hb271
  have hd11 := rec_of_false hd10 (not_empty hm10)
  have hm11 := band hm10 hb71
  have hd12 := rec_of_false hd11 (not_empty hm11)
  have hm12 := band hm11 hb251
  have hd13 := rec_of_false hd12 (not_empty hm12)
  have hrej := allBits_ok hd13 hm12
  simp only [Nat.zero_add] at hrej
  change reject235 z (((M : ℤ) * (t : ℤ) - (bias : ℤ)) + ((11 * (z % 10) + d11 : ℕ) : ℤ)) = true
    at hrej
  rw [hyeq] at hrej
  exact reject235_ok hrej pt

theorem checkBatch_ok {lo n i : ℕ} {y : ℤ} (h : checkBatch lo n = true)
    (hi : i < n) (pt : Point235 (2 * (lo + i) + 1) y) (hy : y.natAbs < 9 * 2 ^ 17) : False := by
  unfold checkBatch at h
  have hcheck : checkZ (2 * (lo + i) + 1) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (checkBatch lo n && checkZ (2 * (lo + n) + 1)) = true at h
      rw [Bool.and_eq_true] at h
      rcases lt_or_eq_of_le (show i ≤ n by omega) with hlt | rfl
      · exact ih h.1 hlt
      · exact h.2
  exact checkZ_ok hcheck pt (by omega) hy

end GeneralizedBeal.Sieve235
