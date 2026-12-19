import Erdos848.Bridge
import Erdos848.Asymptotic

/-!
# The 1/50 stability theorem for Erdős Problem 848

`erdos_848.variants.stability`: for every `ε > 0` there is `N₀` such that for all
`N ≥ N₀`, every `A ⊆ {0, …, N - 1}` with `a * b + 1` not squarefree for all `a, b ∈ A`
(including `a = b`) that is contained in neither residue class `7 (mod 25)` nor
`18 (mod 25)` has `|A| ≤ (1/50 + ε) N`.

This is the main theorem of P. J. Lee, "A sharp stability threshold for Erdős Problem
848" (the upper bound; sharpness is separate). The all-`N` solution of Problem 848 itself
is due to A. C. Li and is not used here.

Proof: the per-type bounds (`card_le_weighted`), the maximization over the 439 valid
pairs of closed signature sets (`weighted_le`, from `max_le`), and the elementary bound
`π'(N) ≤ 4^m + N / m` (`eps_bookkeeping`).
-/

namespace Erdos848

/-- A8.8: the main inequality with explicit error terms. -/
theorem card_le_main (A : Finset ℕ) (N : ℕ) (hA : A ⊆ Finset.range N) (hadm : IsAdmissible A)
    (h7 : ∃ a ∈ A, a % 25 ≠ 7) (h18 : ∃ a ∈ A, a % 25 ≠ 18) :
    (A.card : ℝ) ≤ (N : ℝ) / 50 + 2700 * (Nat.primeCounting' N : ℝ)
      + 900 * (2 * ((Tpair : ℝ) + 1) ^ 2 + 1) := by
  have h1 := card_le_weighted A N hA hadm
  have h2 := weighted_le A h7 h18
  have hN : (0 : ℝ) ≤ (N : ℝ) / 900 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hN
  linarith

end Erdos848

open Erdos848 in
/-- The sharp stability threshold for Erdős Problem 848 (upper bound): an admissible set
    contained in neither extremal class has density at most `1/50 + ε`. -/
theorem erdos_848.variants.stability (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) →
      ¬ (∀ a ∈ A, a % 25 = 7) → ¬ (∀ a ∈ A, a % 25 = 18) →
      (A.card : ℝ) ≤ (1 / 50 + ε) * N := by
  obtain ⟨N₀, hN₀⟩ := eps_bookkeeping (900 * (2 * ((Tpair : ℝ) + 1) ^ 2 + 1)) ε hε
  refine ⟨N₀, fun N hN A hA hadm h7 h18 => ?_⟩
  push Not at h7 h18
  have h := card_le_main A N hA hadm h7 h18
  have h2 := hN₀ N hN
  linarith
