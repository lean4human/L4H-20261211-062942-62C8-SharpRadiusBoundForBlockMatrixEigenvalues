import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  ∀ r ε : ℝ, 0 < r → 0 < ε →
    ∃ n : ℕ, 0 < n ∧
      ∃ (A N B : Matrix (Fin n) (Fin n) ℂ) (center : ℂ) (j : Fin n),
        let M := Matrix.fromBlocks A N N.conjTranspose B
        M.PosSemidef ∧
        N.conjTranspose * N = N * N.conjTranspose ∧
        (∀ z : ℂ, Polynomial.eval z (Matrix.charpoly N) = 0 → ‖z - center‖ ≤ r) ∧
        ∃ (fullEigenvalues : Fin (2 * n) → ℝ) (sumEigenvalues : Fin n → ℝ)
          (i : Fin (2 * n)),
          i.val = 2 * j.val ∧
          Antitone fullEigenvalues ∧
          Antitone sumEigenvalues ∧
          Matrix.charpoly M =
            ∏ k : Fin (2 * n), (Polynomial.X - Polynomial.C (Complex.ofReal (fullEigenvalues k))) ∧
          Matrix.charpoly (A + B) =
            ∏ k : Fin n, (Polynomial.X - Polynomial.C (Complex.ofReal (sumEigenvalues k))) ∧
          fullEigenvalues i ≥ sumEigenvalues j + r - ε
