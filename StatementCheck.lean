import Erdos848

/-!
Check file (not part of the library): the approved statement, restated verbatim, is
closed by the proved theorem, and the theorem's axioms are printed.
-/

example (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) →
      ¬ (∀ a ∈ A, a % 25 = 7) → ¬ (∀ a ∈ A, a % 25 = 18) →
      (A.card : ℝ) ≤ (1 / 50 + ε) * N :=
  erdos_848.variants.stability ε hε

#check @erdos_848.variants.stability
#print axioms erdos_848.variants.stability
#print axioms Erdos848.card_le_main
#print axioms Erdos848.weighted_le
#print axioms Erdos848.jcap

#check @Erdos848.sharpness
#print axioms Erdos848.sharpness
