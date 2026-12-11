import Target

-- The excluded residue for the fifth conjecture is n = 2 mod 5.
-- At n = 51 the progression index is 7044 = 58 * 121 + 26,
-- so the number is divisible by 1399, strictly smaller than 1669.

private def squareIter (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % d
  | k + 1, x =>
    let y := squareIter d k x
    (y * y) % d

private theorem squareIter_mod (d k x : ℕ) :
    squareIter d k x % d = squareIter d k x := by
  cases k <;> simp [squareIter]

private theorem squareIter_add (d i j x : ℕ) :
    squareIter d (i + j) x = squareIter d j (squareIter d i x) := by
  induction j with
  | zero => simp [squareIter, squareIter_mod]
  | succ j ih =>
    change (squareIter d (i + j) x * squareIter d (i + j) x) % d =
      (squareIter d j (squareIter d i x) * squareIter d j (squareIter d i x)) % d
    rw [ih]

private theorem squareIter_eq (d k x : ℕ) :
    squareIter d k x = x ^ (2 ^ k) % d := by
  induction k with
  | zero => simp [squareIter]
  | succ k ih =>
    simp only [squareIter, ih, pow_succ (2 : ℕ), pow_mul, pow_two]
    exact (Nat.mul_mod _ _ _).symm

private theorem residue_eq (d k : ℕ) :
    (2 ^ (2 ^ k + 2) + 3) % d = (squareIter d k 2 * 4 + 3) % d := by
  have h : 2 ^ (2 ^ k) ≡ squareIter d k 2 [MOD d] := by
    simp [Nat.ModEq, squareIter_eq]
  have h' := (h.mul (Nat.ModEq.refl 4)).add (Nat.ModEq.refl 3)
  simpa [Nat.ModEq, pow_add] using h'

private theorem progression (n : ℕ) :
    squareIter 1399 (58 * n + 26) 2 = squareIter 1399 26 2 := by
  have period : squareIter 1399 58 (squareIter 1399 26 2) =
      squareIter 1399 26 2 := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 58 * (n + 1) + 26 = (58 * n + 26) + 58 by omega,
      squareIter_add, ih, period]

private theorem minFac_bound (n : ℕ) :
    Nat.minFac ((2 : ℕ) ^ (2 ^ (58 * n + 26) + 2) + 3) ≤ 1399 := by
  apply Nat.minFac_le_of_dvd (by decide)
  apply Nat.dvd_of_mod_eq_zero
  rw [residue_eq, progression]
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro h
  have contradiction (n m : ℕ) (hidx : 138 * n + 6 = 58 * m + 26)
      (hn : n % 5 ≠ 2) : False := by
    have hle := minFac_bound m
    have heq := h n hn
    rw [hidx] at heq
    rw [heq] at hle
    omega
  exact contradiction 51 121 (by decide) (by decide)
