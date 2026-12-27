import GeneralizedBeal.Theorem0
import GeneralizedBeal.Sieve235Proof
import GeneralizedBeal.Sieve235Combine
import GeneralizedBeal.Sieve235Part00
import GeneralizedBeal.Sieve235Part01
import GeneralizedBeal.Sieve235Part02
import GeneralizedBeal.Sieve235Part03
import GeneralizedBeal.Sieve235Part04
import GeneralizedBeal.Sieve235Part05
import GeneralizedBeal.Sieve235Part06
import GeneralizedBeal.Sieve235Part07
import GeneralizedBeal.Sieve235Part08
import GeneralizedBeal.Sieve235Part09
import GeneralizedBeal.Sieve235Part10
import GeneralizedBeal.Sieve235Part11
import GeneralizedBeal.Sieve235Part12
import GeneralizedBeal.Sieve235Part13
import GeneralizedBeal.Sieve235Part14
import GeneralizedBeal.Sieve235Part15

/-!
# `2x^5 + 3y^5 = 5z^5` (MathOverflow #481127, Left to Solve `mo-481127`)

The only primitive solutions with `xyz ≠ 0` are `±(1, 1, 1)`.

* `height_bound_235` (from the extended `Fiber.four` inequality at order 5)
  gives `|z| < 2^20` and `|y| < 9 * 2^17`;
* the kernel-checked sieve `checkBatch 0 (2^19)` excludes every odd
  `0 < z < 2^20` with `|y| < 9 * 2^17` except `(y, z) = (1, 1)`.
-/

set_option autoImplicit false

namespace GeneralizedBeal.MO481127

open GeneralizedBeal.Sieve235

theorem checkBatch_all : checkBatch 0 (32768 * 16) = true :=
  checkBatch_chunks 0 32768 16 fun m hm => by
    interval_cases m
    exacts [Part00.part, Part01.part, Part02.part, Part03.part, Part04.part,
      Part05.part, Part06.part, Part07.part, Part08.part, Part09.part,
      Part10.part, Part11.part, Part12.part, Part13.part, Part14.part,
      Part15.part]

/-- A prime dividing `y` and `z` divides `x`. -/
private theorem prime_dvd_x {x y z : ℤ} (heq : 2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5)
    {p : ℕ} (hp : p.Prime) (hy : (p : ℤ) ∣ y) (hz : (p : ℤ) ∣ z) : (p : ℤ) ∣ x := by
  have h5 : (p : ℤ) ^ 5 ∣ 2 * x ^ 5 := by
    rw [show 2 * x ^ 5 = 5 * z ^ 5 - 3 * y ^ 5 by linarith]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz 5) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 5) _)
  by_contra hpx
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime ((p : ℤ) ^ 5) (x ^ 5) :=
    ((Prime.coprime_iff_not_dvd hp').mpr hpx).pow
  have h2 : (p : ℤ) ^ 5 ∣ 2 := hcop.dvd_of_dvd_mul_right h5
  have hle : p ^ 5 ≤ 2 := by
    have := Int.le_of_dvd (by norm_num) h2
    exact_mod_cast this
  have := hp.two_le
  have : 2 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left this 5
  omega

private theorem not_common {x y z : ℤ} (hcop : Int.gcd (Int.gcd x y) z = 1)
    (heq : 2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5)
    {p : ℕ} (hp : p.Prime) (hy : (p : ℤ) ∣ y) (hz : (p : ℤ) ∣ z) : False := by
  have hx := prime_dvd_x heq hp hy hz
  have hxy : p ∣ Int.gcd x y := Int.dvd_gcd hx hy
  have hg : p ∣ Int.gcd (Int.gcd x y) z :=
    Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hxy) hz
  rw [hcop] at hg
  exact hp.not_dvd_one hg

private theorem coprime_zy {x y z : ℤ} (hcop : Int.gcd (Int.gcd x y) z = 1)
    (heq : 2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5) : z.natAbs.Coprime y.natAbs := by
  refine Nat.coprime_of_dvd fun p hp hz hy => not_common hcop heq hp ?_ ?_
  · exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hy)
  · exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hz)

private theorem z_odd {x y z : ℤ} (hcop : Int.gcd (Int.gcd x y) z = 1)
    (heq : 2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5) : z % 2 = 1 := by
  have h2 := congrArg (fun u : ℤ => (u : ZMod 2)) heq
  push_cast at h2
  have key : ∀ a b c : ZMod 2, 2 * a ^ 5 + 3 * b ^ 5 = 5 * c ^ 5 → c = 0 → b = 0 := by
    decide
  rcases Int.emod_two_eq_zero_or_one z with hz | hz
  · exfalso
    have hz0 : (z : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr
      (Int.dvd_of_emod_eq_zero hz)
    have hy0 := key _ _ _ h2 hz0
    have hy : ((2 : ℕ) : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp hy0
    exact not_common hcop heq Nat.prime_two hy (by exact_mod_cast Int.dvd_of_emod_eq_zero hz)
  · exact hz

private theorem x_eq_one {x : ℤ} (h : x ^ 5 = 1) : x = 1 := by
  have ha : x.natAbs ^ 5 = 1 := by
    have := congrArg Int.natAbs h
    rwa [Int.natAbs_pow, Int.natAbs_one] at this
  have h1 : x.natAbs = 1 := (pow_eq_one_iff.mp ha).resolve_right (by norm_num)
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx, h1]; rfl
  · rw [hx, h1] at h; norm_num at h

private theorem pos_case {x y z : ℤ} (hcop : Int.gcd (Int.gcd x y) z = 1)
    (hnz : x * y * z ≠ 0) (heq : 2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5) (hz : 0 < z) :
    x = 1 ∧ y = 1 ∧ z = 1 := by
  obtain ⟨hzb, hyb⟩ := height_bound_235 hcop hnz heq
  have hx0 : x ≠ 0 := by intro h; simp [h] at hnz
  have hy0 : y ≠ 0 := by intro h; simp [h] at hnz
  by_cases htriv : z = 1 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := htriv
    refine ⟨x_eq_one (by linarith), rfl, rfl⟩
  exfalso
  have hodd := z_odd hcop heq
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z = 2 * k + 1 := ⟨(z / 2).toNat, by omega⟩
  have hkb : k < 32768 * 16 := by omega
  have hzN : (2 * (0 + k) + 1 : ℕ) = z.natAbs := by omega
  have pt : Point235 (2 * (0 + k) + 1) y := by
    refine ⟨by omega, hy0, ?_, ?_, ⟨x, hx0, ?_⟩⟩
    · rw [hzN]; exact coprime_zy hcop heq
    · rintro ⟨h1, rfl⟩; exact htriv ⟨by omega, rfl⟩
    · rw [heq, hk]; push_cast; ring
  exact checkBatch_ok checkBatch_all hkb pt hyb

/-- **MathOverflow #481127 / Left to Solve `mo-481127`.** -/
theorem main : ∀ x y z : ℤ,
    Int.gcd (Int.gcd x y) z = 1 → x * y * z ≠ 0 →
    2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5 →
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = -1 ∧ y = -1 ∧ z = -1) := by
  intro x y z hcop hnz heq
  rcases lt_trichotomy z 0 with hz | hz | hz
  · right
    have hcop' : Int.gcd (Int.gcd (-x) (-y)) (-z) = 1 := by
      simpa [Int.gcd_neg] using hcop
    have hnz' : (-x) * (-y) * (-z) ≠ 0 := by
      intro h; apply hnz; linear_combination -h
    have heq' : 2 * (-x) ^ 5 + 3 * (-y) ^ 5 = 5 * (-z) ^ 5 := by linear_combination -heq
    obtain ⟨h1, h2, h3⟩ := pos_case hcop' hnz' heq' (by omega)
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact absurd (by simp [hz]) hnz
  · exact .inl (pos_case hcop hnz heq hz)

end GeneralizedBeal.MO481127
