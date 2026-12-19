import Mathlib

/-!
# The error terms are `o(N)` (blueprint A8.9, A8.10)

* `primeCounting'_le`: `π'(N) ≤ 4^m + N / m` for every `m > 0`. The primes in `[4^m, N)`
  multiply to at most the primorial `N# ≤ 4^N`, so there are at most `N / m` of them.
  This is all in `ℕ`: no logarithms and no Chebyshev functions.
* `eps_bookkeeping`: for every constant `C` and `ε > 0` there is `N₀` with
  `N / 50 + 2700 π'(N) + C ≤ (1/50 + ε) N` for `N ≥ N₀`. No limits are used: `ε` picks
  `m`, then `N₀`, both with `Nat.ceil`.
-/

namespace Erdos848

open scoped Nat

/-- A8.9: `π'(N) ≤ 4^m + N / m`. -/
theorem primeCounting'_le (m N : ℕ) (hm : 0 < m) : Nat.primeCounting' N ≤ 4 ^ m + N / m := by
  rw [← Nat.primesBelow_card_eq_primeCounting']
  have hmem : ∀ p ∈ N.primesBelow, p < N ∧ p.Prime := by
    intro p hp
    simpa only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range] using hp
  have hcover : N.primesBelow ⊆ (N.primesBelow.filter (fun p => p < 4 ^ m))
      ∪ (N.primesBelow.filter (fun p => 4 ^ m ≤ p)) := by
    intro p hp
    rcases lt_or_ge p (4 ^ m) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩)
  have h1 : (N.primesBelow.filter (fun p => p < 4 ^ m)).card ≤ 4 ^ m := by
    have hsub : N.primesBelow.filter (fun p => p < 4 ^ m) ⊆ Finset.range (4 ^ m) :=
      fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2
    simpa using Finset.card_le_card hsub
  have h2 : (N.primesBelow.filter (fun p => 4 ^ m ≤ p)).card ≤ N / m := by
    have hpow : (4 ^ m) ^ (N.primesBelow.filter (fun p => 4 ^ m ≤ p)).card
        ≤ ∏ p ∈ N.primesBelow.filter (fun p => 4 ^ m ≤ p), p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p hp => (Finset.mem_filter.1 hp).2)
    have hsub : N.primesBelow.filter (fun p => 4 ^ m ≤ p)
        ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
      intro p hp
      have hp' := hmem p (Finset.mem_filter.1 hp).1
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp'.2⟩
    have hdvd : ∏ p ∈ N.primesBelow.filter (fun p => 4 ^ m ≤ p), p ∣ primorial N :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hle : ∏ p ∈ N.primesBelow.filter (fun p => 4 ^ m ≤ p), p ≤ 4 ^ N :=
      (Nat.le_of_dvd (primorial_pos N) hdvd).trans (primorial_le_four_pow N)
    have h4 : 4 ^ (m * (N.primesBelow.filter (fun p => 4 ^ m ≤ p)).card) ≤ 4 ^ N := by
      rw [pow_mul]
      exact hpow.trans hle
    have hmc : m * (N.primesBelow.filter (fun p => 4 ^ m ≤ p)).card ≤ N :=
      (Nat.pow_le_pow_iff_right (by norm_num)).1 h4
    exact (Nat.le_div_iff_mul_le hm).2 (by rw [Nat.mul_comm]; exact hmc)
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))

/-- A8.10: the `ε`, `N₀` bookkeeping, with no limits. -/
theorem eps_bookkeeping (C ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) / 50 + 2700 * (Nat.primeCounting' N : ℝ) + C
      ≤ (1 / 50 + ε) * N := by
  have hε0 : ε ≠ 0 := hε.ne'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈5400 / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hmpos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hm0 : (m : ℝ) ≠ 0 := hmR.ne'
  have h5400 : (5400 : ℝ) ≤ ε * m := by
    have h1 : 5400 / ε ≤ (m : ℝ) := by
      have hc := Nat.le_ceil (5400 / ε)
      have h2 : ((⌈5400 / ε⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by
        rw [hm]
        push_cast
        linarith
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hε.le
    have e : ε * (5400 / ε) = 5400 := by
      field_simp
    linarith
  refine ⟨⌈2 * (2700 * (4 : ℝ) ^ m + |C|) / ε⌉₊ + 1, fun N hN => ?_⟩
  have hNR : 2 * (2700 * (4 : ℝ) ^ m + |C|) / ε ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (2 * (2700 * (4 : ℝ) ^ m + |C|) / ε)
    have h2 : ((⌈2 * (2700 * (4 : ℝ) ^ m + |C|) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hN
    push_cast at h2
    linarith
  have h2B : 2 * (2700 * (4 : ℝ) ^ m + |C|) ≤ ε * N := by
    have h3 := mul_le_mul_of_nonneg_left hNR hε.le
    have e : ε * (2 * (2700 * (4 : ℝ) ^ m + |C|) / ε) = 2 * (2700 * (4 : ℝ) ^ m + |C|) := by
      field_simp
    linarith
  have hpi : (Nat.primeCounting' N : ℝ) ≤ (4 : ℝ) ^ m + (N : ℝ) / m := by
    have h1 : ((Nat.primeCounting' N : ℕ) : ℝ) ≤ ((4 ^ m + N / m : ℕ) : ℝ) := by
      exact_mod_cast primeCounting'_le m N hmpos
    have h2 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
    push_cast at h1
    linarith
  have hx0 : (0 : ℝ) ≤ (N : ℝ) / m := by positivity
  have h4 := mul_le_mul_of_nonneg_left h5400 hx0
  have hxm : ε * (N : ℝ) = (N : ℝ) / m * (ε * m) := by
    field_simp
  have hC : C ≤ |C| := le_abs_self C
  linarith

end Erdos848
