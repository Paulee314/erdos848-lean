import Erdos848.LocalFacts

/-!
# Sieve events and the local facts in the form the counting uses

Paper Section 3 (Lemma 3.1, F1 to F3), restated for integers rather than residue lists:
the events `P_b(a)` and `D(a)`, the class `C`, and the three consequences the per-type
bounds need (blueprint Part 1).
-/

namespace Erdos848

/-- `P_b(a)`: some prime `q ≥ 7` has `q ^ 2 ∣ a * b + 1`. -/
def Pev (b a : ℕ) : Prop := ∃ q, q.Prime ∧ 7 ≤ q ∧ q ^ 2 ∣ a * b + 1

/-- The prime set `𝒟 = {p prime : p ≡ 1 (mod 4), p ≥ 13}`. -/
def InD (p : ℕ) : Prop := p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p

/-- `D(a)`: some `p ∈ 𝒟` has `p ^ 2 ∣ a * a + 1`. -/
def Dev (a : ℕ) : Prop := ∃ p, InD p ∧ p ^ 2 ∣ a * a + 1

/-- The class `C`: residue 7 or 18 modulo 25. -/
def InC (s : ℕ) : Prop := s % 25 = 7 ∨ s % 25 = 18

instance (s : ℕ) : Decidable (InC s) := by unfold InC; infer_instance

/-- The elements of `A` of type `s`. -/
def fiber (A : Finset ℕ) (s : ℕ) : Finset ℕ := A.filter (fun a => typeOf a = s)

/-- `a * b + 1` modulo `m` only sees `a` and `b` modulo `m`. -/
theorem mul_add_one_mod (a b m : ℕ) :
    (a * b + 1) % m = ((a % m) * (b % m) + 1) % m :=
  (((Nat.mod_modEq a m).mul (Nat.mod_modEq b m)).add_right 1).symm

/-- F1: `4 ∤ a^2 + 1`. -/
theorem not_four_dvd_sq_add_one (a : ℕ) : ¬ 4 ∣ a * a + 1 := by
  intro h
  have h1 : (a * a + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [mul_add_one_mod] at h1
  have h3 : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (a % 4) <;> omega

/-- F1: `9 ∤ a^2 + 1`. -/
theorem not_nine_dvd_sq_add_one (a : ℕ) : ¬ 9 ∣ a * a + 1 := by
  intro h
  have h1 : (a * a + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [mul_add_one_mod] at h1
  have h3 : a % 9 < 9 := Nat.mod_lt _ (by norm_num)
  interval_cases (a % 9) <;> omega

/-- F1: `25 ∣ a^2 + 1` forces `a ≡ 7` or `18 (mod 25)`. -/
theorem inC_of_25_dvd (a : ℕ) (h : 25 ∣ a * a + 1) : InC a := by
  have h1 : (a * a + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [mul_add_one_mod] at h1
  have h3 : a % 25 < 25 := Nat.mod_lt _ (by norm_num)
  unfold InC
  interval_cases (a % 25) <;> omega

/-- L1.1: residues of the type modulo a divisor of 900 agree with those of `a`. -/
theorem typeOf_mod (a d : ℕ) (hd : d ∣ 900) : typeOf a % d = a % d := by
  unfold typeOf
  exact Nat.mod_mod_of_dvd a hd

/-- L1.2: `InC` is a property of the type. -/
theorem inC_typeOf (a : ℕ) : InC (typeOf a) ↔ InC a := by
  unfold InC
  rw [typeOf_mod a 25 (by norm_num)]

/-- L1.3: a non-squarefree number not divisible by 4, 9 or 25 has `q ^ 2 ∣ n` for a
    prime `q ≥ 7`. -/
theorem exists_bigPrime_sq_dvd (n : ℕ) (hsf : ¬ Squarefree n)
    (h4 : ¬ 4 ∣ n) (h9 : ¬ 9 ∣ n) (h25 : ¬ 25 ∣ n) :
    ∃ q, q.Prime ∧ 7 ≤ q ∧ q ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsf
  push Not at hsf
  obtain ⟨q, hq0, hdvd⟩ := hsf
  have hq : q.Prime := hq0
  refine ⟨q, hq, ?_, by rwa [pow_two]⟩
  by_contra hlt
  push Not at hlt
  have h2 := hq.two_le
  interval_cases q
  · exact h4 (by simpa using hdvd)
  · exact h9 (by simpa using hdvd)
  · exact absurd hq (by norm_num)
  · exact h25 (by simpa using hdvd)
  · exact absurd hq (by norm_num)

/-- L1.4 (F2): if the types are not glued and `a * b + 1` is not squarefree, then `P_b(a)`. -/
theorem pev_of_not_glued (a b : ℕ) (hsf : ¬ Squarefree (a * b + 1))
    (hg : ¬ Glued (typeOf a) (typeOf b)) : Pev b a := by
  rw [← glued_typeOf] at hg
  unfold Glued at hg
  push Not at hg
  exact exists_bigPrime_sq_dvd _ hsf hg.1 hg.2.1 hg.2.2

/-- L1.5 (F1): for `a` outside `C`, `a * a + 1` not squarefree gives `D(a)`. -/
theorem dev_of_not_squarefree (a : ℕ) (ha : ¬ InC a)
    (hsf : ¬ Squarefree (a * a + 1)) : Dev a := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsf
  push Not at hsf
  obtain ⟨p, hp0, hdvd⟩ := hsf
  have hp : p.Prime := hp0
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact not_four_dvd_sq_add_one a (by simpa using hdvd)
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact not_nine_dvd_sq_add_one a (by simpa using hdvd)
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact ha (inC_of_25_dvd a (by simpa using hdvd))
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h43 : p % 4 ≠ 3 := by
    intro h3
    haveI : Fact p.Prime := ⟨hp⟩
    exact f1_prime_three_mod_four p h3 a (dvd_trans (dvd_mul_right p p) hdvd)
  have h41 : p % 4 = 1 := by omega
  refine ⟨p, ⟨hp, h41, ?_⟩, by rwa [pow_two]⟩
  by_contra hlt
  push Not at hlt
  have h2 := hp.two_le
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

/-- L1.6 (F3): a type outside `C` is not glued to itself. -/
theorem not_glued_self (s : ℕ) (hs : ¬ InC s) : ¬ Glued s s := by
  unfold Glued
  rintro (h | h | h)
  · exact not_four_dvd_sq_add_one s h
  · exact not_nine_dvd_sq_add_one s h
  · exact hs (inC_of_25_dvd s h)

/-- L1.7 (F3): a type in `C` is glued to every type with the same residue modulo 25. -/
theorem glued_of_same25 (s t : ℕ) (hs : InC s) (h : t % 25 = s % 25) : Glued s t := by
  right; right
  rw [Nat.dvd_iff_mod_eq_zero, mul_add_one_mod, h]
  rcases hs with h7 | h18
  · simp [h7]
  · simp [h18]

end Erdos848
