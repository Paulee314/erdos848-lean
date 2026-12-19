import Erdos848.Events

/-!
# Sharpness of the 1/50 threshold (paper Proposition 2.1)

The two residue-class constructions `{n : n ≡ 7 or 93 (mod 100)}` and
`{n : n ≡ 57 or 43 (mod 100)}` are admissible, meet both extremal classes, and have at
least `N / 50 - 2` elements below `N`. Hence the constant `1/50` in the stability
theorem cannot be lowered (`sharpness`).

Within a class the products are `≡ 50 (mod 100)`, so `25 ∣ a * b + 1`; across the two
classes `a * b + 1 ≡ 52 (mod 100)`, so `4 ∣ a * b + 1`.
-/

namespace Erdos848

theorem not_squarefree_of_sq_dvd {n d : ℕ} (hd : 2 ≤ d) (h : d * d ∣ n) : ¬ Squarefree n := by
  intro hs
  have hu := hs d h
  rw [Nat.isUnit_iff] at hu
  omega

/-- `a * b + 1` modulo `m` depends only on `a` and `b` modulo `m`. -/
theorem mul_add_one_mod_congr {a b u v m : ℕ} (ha : a % m = u % m) (hb : b % m = v % m) :
    (a * b + 1) % m = (u * v + 1) % m := by
  rw [mul_add_one_mod a b, ha, hb, ← mul_add_one_mod]

/-- The integers below `N` congruent to `u` or `v` modulo 100. -/
def twoClass (N u v : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => n % 100 = u ∨ n % 100 = v)

/-- A two-class set is admissible when `25 ∣ u² + 1`, `25 ∣ v² + 1` and `4 ∣ u v + 1`. -/
theorem twoClass_admissible (N u v : ℕ) (hu : (u * u + 1) % 25 = 0)
    (hv : (v * v + 1) % 25 = 0) (huv : (u * v + 1) % 4 = 0) :
    IsAdmissible (twoClass N u v) := by
  have hvu : (v * u + 1) % 4 = 0 := by
    rw [Nat.mul_comm]
    exact huv
  intro a ha b hb
  have ha' := (Finset.mem_filter.1 ha).2
  have hb' := (Finset.mem_filter.1 hb).2
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · apply not_squarefree_of_sq_dvd (d := 5) (by norm_num)
    have h : (a * b + 1) % 25 = 0 := by
      rw [mul_add_one_mod_congr (u := u) (v := u) (by omega) (by omega)]
      exact hu
    exact Nat.dvd_of_mod_eq_zero h
  · apply not_squarefree_of_sq_dvd (d := 2) (by norm_num)
    have h : (a * b + 1) % 4 = 0 := by
      rw [mul_add_one_mod_congr (u := u) (v := v) (by omega) (by omega)]
      exact huv
    exact Nat.dvd_of_mod_eq_zero h
  · apply not_squarefree_of_sq_dvd (d := 2) (by norm_num)
    have h : (a * b + 1) % 4 = 0 := by
      rw [mul_add_one_mod_congr (u := v) (v := u) (by omega) (by omega)]
      exact hvu
    exact Nat.dvd_of_mod_eq_zero h
  · apply not_squarefree_of_sq_dvd (d := 5) (by norm_num)
    have h : (a * b + 1) % 25 = 0 := by
      rw [mul_add_one_mod_congr (u := v) (v := v) (by omega) (by omega)]
      exact hv
    exact Nat.dvd_of_mod_eq_zero h

/-- A two-class set has at least `2 * (N / 100)` elements. -/
theorem twoClass_card_ge (N u v : ℕ) (hu : u < 100) (hv : v < 100) (huv : u ≠ v) :
    2 * (N / 100) ≤ (twoClass N u v).card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (2 * (N / 100)))
    (t := twoClass N u v) (fun j => 100 * (j / 2) + (if j % 2 = 0 then u else v))
    (fun j hj => by
      have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩)
      · beta_reduce
        split_ifs <;> omega
      · beta_reduce
        split_ifs <;> omega)
    (fun j _ j' _ h => by
      have h' : 100 * (j / 2) + (if j % 2 = 0 then u else v)
          = 100 * (j' / 2) + (if j' % 2 = 0 then u else v) := h
      split_ifs at h' <;> omega)
  simpa using h

/-- A two-class set has at least `N / 50 - 2` elements. -/
theorem twoClass_card_real (N u v : ℕ) (hu : u < 100) (hv : v < 100) (huv : u ≠ v) :
    (N : ℝ) / 50 - 2 ≤ ((twoClass N u v).card : ℝ) := by
  have h1 : N < N / 100 * 100 + 100 := Nat.lt_div_mul_add (by norm_num)
  have h2 := twoClass_card_ge N u v hu hv huv
  have h1R : (N : ℝ) < ((N / 100 * 100 + 100 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2R : ((2 * (N / 100) : ℕ) : ℝ) ≤ ((twoClass N u v).card : ℝ) := by exact_mod_cast h2
  push_cast at h1R h2R
  linarith

/-- Paper Proposition 2.1 for `{7, 93}`: admissible, in neither extremal class once
    `N ≥ 94`, with at least `N / 50 - 2` elements. -/
theorem twoClass_7_93 (N : ℕ) :
    IsAdmissible (twoClass N 7 93) ∧ (N : ℝ) / 50 - 2 ≤ ((twoClass N 7 93).card : ℝ) ∧
      (94 ≤ N → ¬ InClass25 (twoClass N 7 93) 7 ∧ ¬ InClass25 (twoClass N 7 93) 18) := by
  refine ⟨twoClass_admissible N 7 93 (by norm_num) (by norm_num) (by norm_num),
    twoClass_card_real N 7 93 (by norm_num) (by norm_num) (by norm_num), fun hN => ⟨?_, ?_⟩⟩
  · intro hall
    have h := hall 93 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by norm_num⟩)
    exact absurd h (by norm_num)
  · intro hall
    have h := hall 7 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by norm_num⟩)
    exact absurd h (by norm_num)

/-- Paper Proposition 2.1 for `{57, 43}`. -/
theorem twoClass_57_43 (N : ℕ) :
    IsAdmissible (twoClass N 57 43) ∧ (N : ℝ) / 50 - 2 ≤ ((twoClass N 57 43).card : ℝ) ∧
      (58 ≤ N → ¬ InClass25 (twoClass N 57 43) 7 ∧ ¬ InClass25 (twoClass N 57 43) 18) := by
  refine ⟨twoClass_admissible N 57 43 (by norm_num) (by norm_num) (by norm_num),
    twoClass_card_real N 57 43 (by norm_num) (by norm_num) (by norm_num), fun hN => ⟨?_, ?_⟩⟩
  · intro hall
    have h := hall 43 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by norm_num⟩)
    exact absurd h (by norm_num)
  · intro hall
    have h := hall 57 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by norm_num⟩)
    exact absurd h (by norm_num)

/-- Sharpness of `1/50`: for every `ε > 0` and all large `N` there is an admissible set
    below `N`, in neither extremal class, with at least `(1/50 - ε) N` elements. -/
theorem sharpness (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A : Finset ℕ, A ⊆ Finset.range N ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) ∧
      ¬ (∀ a ∈ A, a % 25 = 7) ∧ ¬ (∀ a ∈ A, a % 25 = 18) ∧
      (1 / 50 - ε) * N ≤ (A.card : ℝ) := by
  refine ⟨max 94 ⌈2 / ε⌉₊, fun N hN => ?_⟩
  have h94 : 94 ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨hadm, hcard, hmix⟩ := twoClass_7_93 N
  obtain ⟨h7, h18⟩ := hmix h94
  refine ⟨twoClass N 7 93, Finset.filter_subset _ _, hadm, h7, h18, ?_⟩
  have hc : (2 : ℝ) / ε ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (2 / ε)
    have h2 : ((⌈2 / ε⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hN
    linarith
  have h3 := mul_le_mul_of_nonneg_left hc hε.le
  have e : ε * (2 / ε) = 2 := by
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
  linarith

end Erdos848
