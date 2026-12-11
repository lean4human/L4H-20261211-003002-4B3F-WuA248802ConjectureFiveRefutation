import Mathlib

def wishpool_target_prop : Prop :=
  ¬ (∀ n : ℕ, n % 5 ≠ 2 →
    Nat.minFac ((2 : ℕ) ^ (2 ^ (138 * n + 6) + 2) + 3) = 1669)
