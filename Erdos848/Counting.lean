import Erdos848.Events

/-!
# Counting primitives

Elementary replacements for the paper's truncation lemma (Lemma 4.1): a set below `N`
inside one residue class modulo `m` has at most `N / m + 1` elements, and for one prime
`q ≥ 7` the solutions of `q ^ 2 ∣ a * b + 1` of a fixed type lie in one class modulo
`900 * q ^ 2` (blueprint Part 2, C2.1 to C2.4).
-/

namespace Erdos848

/-- C2.1: a set below `N` whose elements are pairwise congruent modulo `m` has at most
    `N / m + 1` elements. -/
theorem card_le_of_pairwise_modEq (m N : ℕ) (hm : 0 < m) (X : Finset ℕ)
    (hX : X ⊆ Finset.range N) (h : ∀ a ∈ X, ∀ a' ∈ X, a ≡ a' [MOD m]) :
    (X.card : ℝ) ≤ (N : ℝ) / m + 1 := by
  have hcard : X.card ≤ N / m + 1 := by
    have hmaps : ∀ a ∈ X, a / m ∈ Finset.range (N / m + 1) := by
      intro a ha
      have haN : a < N := Finset.mem_range.1 (hX ha)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right haN.le))
    have hinj : ∀ a ∈ X, ∀ a' ∈ X, a / m = a' / m → a = a' := by
      intro a ha a' ha' hdiv
      have hmod : a % m = a' % m := h a ha a' ha'
      calc a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
        _ = m * (a' / m) + a' % m := by rw [hdiv, hmod]
        _ = a' := Nat.div_add_mod a' m
    have hle := Finset.card_le_card_of_injOn (fun a => a / m)
      (fun a ha => Finset.mem_coe.2 (hmaps a (Finset.mem_coe.1 ha)))
      (fun a ha a' ha' hd => hinj a (Finset.mem_coe.1 ha) a' (Finset.mem_coe.1 ha') hd)
    simpa using hle
  have h1 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
  have h2 : (X.card : ℝ) ≤ ((N / m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  push_cast at h2
  linarith

/-- C2.2: two solutions of `q ^ 2 ∣ x * b + 1` are congruent modulo `q ^ 2`. -/
theorem modEq_of_sq_dvd (q a a' b : ℕ) (hq : q.Prime)
    (h : q ^ 2 ∣ a * b + 1) (h' : q ^ 2 ∣ a' * b + 1) : a ≡ a' [MOD q ^ 2] := by
  have hqb : ¬ q ∣ b := by
    intro hd
    have h1 : q ∣ a * b + 1 := dvd_trans (dvd_pow_self q (by norm_num)) h
    have h2 : q ∣ a * b := Dvd.dvd.mul_left hd a
    have h3 : q ∣ 1 := (Nat.dvd_add_right h2).1 h1
    exact hq.one_lt.ne' (Nat.dvd_one.1 h3)
  have hcop : Nat.Coprime (q ^ 2) b :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqb)
  have hmod : a * b + 1 ≡ a' * b + 1 [MOD q ^ 2] := by
    have e1 : (a * b + 1) % q ^ 2 = 0 := Nat.mod_eq_zero_of_dvd h
    have e2 : (a' * b + 1) % q ^ 2 = 0 := Nat.mod_eq_zero_of_dvd h'
    exact e1.trans e2.symm
  have hmul : a * b ≡ a' * b [MOD q ^ 2] := Nat.ModEq.add_right_cancel' 1 hmod
  exact Nat.ModEq.cancel_right_of_coprime hcop hmul

/-- C2.3: only primes below `N` matter. -/
theorem lt_of_sq_dvd (q a b N : ℕ) (hq : 2 ≤ q) (ha : a < N) (hb : b < N)
    (h : q ^ 2 ∣ a * b + 1) : q < N := by
  by_contra hlt
  push Not at hlt
  have hle : q ^ 2 ≤ a * b + 1 := Nat.le_of_dvd (Nat.succ_pos _) h
  rw [pow_two] at hle
  have ha' : a + 1 ≤ q := by omega
  have hb' : b + 1 ≤ q := by omega
  have hmul : (a + 1) * (b + 1) ≤ q * q := Nat.mul_le_mul ha' hb'
  have e : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  rw [e] at hmul
  have hq2 : 2 * 2 ≤ q * q := Nat.mul_le_mul hq hq
  have hab : a + b ≤ 0 := by linarith
  have ha0 : a = 0 := by omega
  subst ha0
  have h1 : q * q ≤ 1 := by simpa using hle
  omega

/-- A prime `q ≥ 7` is coprime to 900. -/
theorem coprime_900_of_prime (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q) : Nat.Coprime 900 q := by
  have h : ¬ q ∣ 900 := by
    intro hd
    have e : (900 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 ^ 2 := by norm_num
    rw [e] at hd
    rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h5
    · rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h3
      · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h2)
        omega
      · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h3)
        omega
    · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h5)
      omega
  exact ((Nat.Prime.coprime_iff_not_dvd hq).2 h).symm

/-- C2.4: one prime `q ≥ 7`, the `P` event: one class modulo `900 * q ^ 2`. -/
theorem count_P_prime (N s b q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q) :
    (((Finset.range N).filter (fun a => typeOf a = s ∧ q ^ 2 ∣ a * b + 1)).card : ℝ)
      ≤ (N : ℝ) / (900 * (q : ℝ) ^ 2) + 1 := by
  have hcop : Nat.Coprime 900 (q ^ 2) :=
    Nat.Coprime.pow_right 2 (coprime_900_of_prime q hq h7)
  have hpos : 0 < 900 * q ^ 2 := by positivity
  have h := card_le_of_pairwise_modEq (900 * q ^ 2) N hpos
    ((Finset.range N).filter (fun a => typeOf a = s ∧ q ^ 2 ∣ a * b + 1))
    (Finset.filter_subset _ _)
    (fun a ha a' ha' => by
      have h1 := (Finset.mem_filter.1 ha).2
      have h2 := (Finset.mem_filter.1 ha').2
      have m900 : a ≡ a' [MOD 900] := by
        have e1 : a % 900 = s := h1.1
        have e2 : a' % 900 = s := h2.1
        exact e1.trans e2.symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1
        ⟨m900, modEq_of_sq_dvd q a a' b hq h1.2 h2.2⟩)
  push_cast at h
  exact h

end Erdos848
