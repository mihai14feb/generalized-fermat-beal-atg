import GeneralizedBeal.Sieve235

/-!
# Combining kernel-checked sieve batches

`checkBatch lo n` checks the odd values `z = 2 * (lo + i) + 1` for `i < n`.
This file proves that consecutive batches concatenate, so that the
`decide +kernel` certificates of the parts `Sieve235PartNN` can be glued into
one statement `checkBatch 0 (2 ^ 19) = true`. It only uses Lean core, so the
parts stay light.
-/

set_option autoImplicit false

namespace GeneralizedBeal.Sieve235

theorem checkBatch_succ (lo n : Nat) :
    checkBatch lo (n + 1) = (checkBatch lo n && checkZ (2 * (lo + n) + 1)) := rfl

theorem checkBatch_append {lo a : Nat} (h₁ : checkBatch lo a = true) :
    ∀ {b : Nat}, checkBatch (lo + a) b = true → checkBatch lo (a + b) = true
  | 0, _ => h₁
  | b + 1, h => by
    rw [checkBatch_succ, Bool.and_eq_true] at h
    rw [← Nat.add_assoc, checkBatch_succ, Bool.and_eq_true]
    refine ⟨checkBatch_append h₁ h.1, ?_⟩
    rw [← Nat.add_assoc]
    exact h.2

/-- Glue `k` consecutive chunks of length `c`. -/
theorem checkBatch_chunks (lo c : Nat) :
    ∀ k : Nat, (∀ m, m < k → checkBatch (lo + c * m) c = true) →
      checkBatch lo (c * k) = true
  | 0, _ => rfl
  | k + 1, h => by
    rw [Nat.mul_succ]
    exact checkBatch_append (checkBatch_chunks lo c k fun m hm => h m (by omega))
      (h k (by omega))

end GeneralizedBeal.Sieve235
