import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Defs

/-- The A347858 factorial ratio, with fractional factorials evaluated by Gamma. -/
noncomputable def a347858 (n : ℕ) : ℝ :=
  (Nat.factorial (9 * n) : ℝ) /
      ((Nat.factorial (3 * n) : ℝ) * (Nat.factorial (2 * n) : ℝ)) *
    (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + 9 * (n : ℝ) / 2))

/-- Bala's prime-power supercongruence for the integer values of A347858. -/
def wishpool_target_prop : Prop :=
  ∀ (p n k : ℕ), p.Prime → 5 ≤ p → 0 < n → 0 < k →
    ∃ x y : ℤ,
      (x : ℝ) = a347858 (n * p ^ k) ∧
      (y : ℝ) = a347858 (n * p ^ (k - 1)) ∧
      Int.ModEq ((p : ℤ) ^ (3 * k)) x y
