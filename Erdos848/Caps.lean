import Erdos848.Counting
import Erdos848.NumericBounds

/-!
# The two caps (blueprint Part 4)

* `kcap`: a set of integers below `N` of one type, all satisfying `P_b`, has at most
  `(N / 900) * (Ks / 10^6) + π'(N)` elements (paper Lemma 4.2, by a union bound over
  all primes `7 ≤ q < N`; no truncation is needed).
* `jcap`: a set of integers below `N` of one type, all satisfying `D ∧ P_b`, has at most
  `(N / 900) * (Js / 10^6) + 3 π'(N) + 2 (Tpair + 1)^2` elements (replaces paper
  Lemma 4.3 by a union bound: prime pairs up to the fixed cutoff `Tpair`, and the two
  large-prime tails).

The sets are arbitrary finsets, so no decidability of the events is involved.
-/

namespace Erdos848

instance (p : ℕ) : Decidable (InD p) := by unfold InD; infer_instance

/-- A set of primes below `N` has at most `π'(N)` elements. -/
theorem card_le_primeCounting' (N : ℕ) (P : Finset ℕ) (h : ∀ p ∈ P, p.Prime ∧ p < N) :
    (P.card : ℝ) ≤ (Nat.primeCounting' N : ℝ) := by
  have hsub : P ⊆ N.primesBelow := by
    intro p hp
    simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range]
    exact ⟨(h p hp).2, (h p hp).1⟩
  have hle := Finset.card_le_card hsub
  rw [Nat.primesBelow_card_eq_primeCounting'] at hle
  exact_mod_cast hle

/-- Union bound for the `P` event over a set `Q` of primes `q ≥ 7`. -/
theorem count_P_over (N s b : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 7 ≤ q)
    (X : Finset ℕ) (hX : X ⊆ Finset.range N) (htype : ∀ a ∈ X, typeOf a = s)
    (h : ∀ a ∈ X, ∃ q ∈ Q, q ^ 2 ∣ a * b + 1) :
    (X.card : ℝ) ≤ (N : ℝ) / 900 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ^ 2 + Q.card := by
  have hsub : X ⊆ Q.biUnion (fun q =>
      (Finset.range N).filter (fun a => typeOf a = s ∧ q ^ 2 ∣ a * b + 1)) := by
    intro a ha
    obtain ⟨q, hq, hd⟩ := h a ha
    exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨hX ha, htype a ha, hd⟩⟩
  have h1 : (X.card : ℝ) ≤ ((∑ q ∈ Q,
      ((Finset.range N).filter (fun a => typeOf a = s ∧ q ^ 2 ∣ a * b + 1)).card : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Nat.cast_sum] at h1
  have h2 : ∑ q ∈ Q, (((Finset.range N).filter
      (fun a => typeOf a = s ∧ q ^ 2 ∣ a * b + 1)).card : ℝ)
      ≤ ∑ q ∈ Q, ((N : ℝ) / 900 * (1 / (q : ℝ) ^ 2) + 1) := by
    apply Finset.sum_le_sum
    intro q hq
    have hc := count_P_prime N s b q (hQ q hq).1 (hQ q hq).2
    have e : (N : ℝ) / (900 * (q : ℝ) ^ 2) = (N : ℝ) / 900 * (1 / (q : ℝ) ^ 2) := by
      rw [div_mul_div_comm, mul_one]
    rw [e] at hc
    exact hc
  have h3 : ∑ q ∈ Q, ((N : ℝ) / 900 * (1 / (q : ℝ) ^ 2) + 1)
      = (N : ℝ) / 900 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ^ 2 + Q.card := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Union bound for the `D` event over a set `P` of primes in `𝒟`. -/
theorem count_D_over (N s : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, InD p)
    (X : Finset ℕ) (hX : X ⊆ Finset.range N) (htype : ∀ a ∈ X, typeOf a = s)
    (h : ∀ a ∈ X, ∃ p ∈ P, p ^ 2 ∣ a * a + 1) :
    (X.card : ℝ) ≤ 2 * ((N : ℝ) / 900 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) + 2 * P.card := by
  have hsub : X ⊆ P.biUnion (fun p =>
      (Finset.range N).filter (fun a => typeOf a = s ∧ p ^ 2 ∣ a * a + 1)) := by
    intro a ha
    obtain ⟨p, hp, hd⟩ := h a ha
    exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hX ha, htype a ha, hd⟩⟩
  have h1 : (X.card : ℝ) ≤ ((∑ p ∈ P,
      ((Finset.range N).filter (fun a => typeOf a = s ∧ p ^ 2 ∣ a * a + 1)).card : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Nat.cast_sum] at h1
  have h2 : ∑ p ∈ P, (((Finset.range N).filter
      (fun a => typeOf a = s ∧ p ^ 2 ∣ a * a + 1)).card : ℝ)
      ≤ ∑ p ∈ P, 2 * ((N : ℝ) / 900 * (1 / (p : ℝ) ^ 2) + 1) := by
    apply Finset.sum_le_sum
    intro p hp
    have hc := count_D_prime N s p (hP p hp)
    have e : (N : ℝ) / (900 * (p : ℝ) ^ 2) = (N : ℝ) / 900 * (1 / (p : ℝ) ^ 2) := by
      rw [div_mul_div_comm, mul_one]
    rw [e] at hc
    exact hc
  have h3 : ∑ p ∈ P, 2 * ((N : ℝ) / 900 * (1 / (p : ℝ) ^ 2) + 1)
      = 2 * ((N : ℝ) / 900 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) + 2 * P.card := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    ring
  linarith

/-- K4.1 (the `k` bound; paper Lemma 4.2). -/
theorem kcap (N s b : ℕ) (hb : b < N) (X : Finset ℕ) (hX : X ⊆ Finset.range N)
    (htype : ∀ a ∈ X, typeOf a = s) (hP : ∀ a ∈ X, Pev b a) :
    (X.card : ℝ) ≤ (N : ℝ) / 900 * ((Ks : ℝ) / 10 ^ 6) + (Nat.primeCounting' N : ℝ) := by
  have hQ : ∀ q ∈ (Finset.range N).filter (fun q => q.Prime ∧ 7 ≤ q), q.Prime ∧ 7 ≤ q :=
    fun q hq => (Finset.mem_filter.1 hq).2
  have h := count_P_over N s b ((Finset.range N).filter (fun q => q.Prime ∧ 7 ≤ q)) hQ X hX
    htype (fun a ha => by
      obtain ⟨q, hq, h7, hd⟩ := hP a ha
      have haN : a < N := Finset.mem_range.1 (hX ha)
      exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2
        (lt_of_sq_dvd q a b N hq.two_le haN hb hd), hq, h7⟩, hd⟩)
  have hk := sum_bigPrime_le_kB ((Finset.range N).filter (fun q => q.Prime ∧ 7 ≤ q)) hQ
  have hc := card_le_primeCounting' N ((Finset.range N).filter (fun q => q.Prime ∧ 7 ≤ q))
    (fun q hq => ⟨(Finset.mem_filter.1 hq).2.1, Finset.mem_range.1 (Finset.mem_filter.1 hq).1⟩)
  have hN : (0 : ℝ) ≤ (N : ℝ) / 900 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hk hN
  have h2 := mul_le_mul_of_nonneg_left kcap_numeric hN
  linarith

/-! ## Prime pairs up to the cutoff -/

/-- The integers below `N` of type `s` with `p ^ 2 ∣ a * a + 1` and `q ^ 2 ∣ a * b + 1`. -/
def pairSet (N s b p q : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun a => typeOf a = s ∧ p ^ 2 ∣ a * a + 1 ∧ q ^ 2 ∣ a * b + 1)

/-- The density weight of the pair `(p, q)`: `1/p²` on the diagonal, plus `2/(p² q²)`. -/
noncomputable def pairWeight (p q : ℕ) : ℝ :=
  (if p = q then (1 : ℝ) / (p : ℝ) ^ 2 else 0)
    + 2 * ((1 : ℝ) / (p : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2))

/-- One pair: at most `(N / 900) * pairWeight p q + 2` elements. -/
theorem pairSet_card_le (N s b p q : ℕ) (hp : InD p) (hq : q.Prime) (h7 : 7 ≤ q) :
    ((pairSet N s b p q).card : ℝ) ≤ (N : ℝ) / 900 * pairWeight p q + 2 := by
  have hN : (0 : ℝ) ≤ (N : ℝ) / 900 := by positivity
  by_cases hpq : p = q
  · subst hpq
    have hsubF : pairSet N s b p p
        ⊆ (Finset.range N).filter (fun a => typeOf a = s ∧ p ^ 2 ∣ a * b + 1) := by
      intro a ha
      have hm := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨hm.1, hm.2.1, hm.2.2.2⟩
    have hc := count_P_prime N s b p hq h7
    have hle : ((pairSet N s b p p).card : ℝ) ≤ (N : ℝ) / (900 * (p : ℝ) ^ 2) + 1 :=
      le_trans (by exact_mod_cast Finset.card_le_card hsubF) hc
    have e : (N : ℝ) / (900 * (p : ℝ) ^ 2) = (N : ℝ) / 900 * (1 / (p : ℝ) ^ 2) := by
      rw [div_mul_div_comm, mul_one]
    rw [e] at hle
    have hnn : (0 : ℝ) ≤ (N : ℝ) / 900 * (2 * (1 / (p : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2))) := by
      positivity
    unfold pairWeight
    rw [if_pos rfl, mul_add]
    linarith
  · have hc := count_DP_pair N s b p q hp hq h7 hpq
    have e : (N : ℝ) / (900 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2)
        = (N : ℝ) / 900 * (1 / (p : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2)) := by
      rw [one_div_mul_one_div, div_mul_div_comm, mul_one, mul_assoc]
    rw [e] at hc
    have hcF : ((pairSet N s b p q).card : ℝ)
        ≤ 2 * ((N : ℝ) / 900 * (1 / (p : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2)) + 1) := hc
    unfold pairWeight
    rw [if_neg hpq, zero_add]
    linarith

/-- The weights of all pairs sum to at most `dB * (1 + 2 * kB)`. -/
theorem sum_pairWeight_le (PS QS : Finset ℕ) (hPS : ∀ p ∈ PS, InD p)
    (hQS : ∀ q ∈ QS, q.Prime ∧ 7 ≤ q) :
    ∑ pq ∈ PS ×ˢ QS, pairWeight pq.1 pq.2 ≤ dB * (1 + 2 * kB) := by
  have hd := sum_D_le_dB PS hPS
  have hk := sum_bigPrime_le_kB QS hQS
  have hk0 : (0 : ℝ) ≤ ∑ q ∈ QS, (1 : ℝ) / (q : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h1 : ∑ pq ∈ PS ×ˢ QS, (if pq.1 = pq.2 then (1 : ℝ) / (pq.1 : ℝ) ^ 2 else 0)
      ≤ ∑ p ∈ PS, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.sum_product]
    apply Finset.sum_le_sum
    intro p _
    show ∑ q ∈ QS, (if p = q then (1 : ℝ) / (p : ℝ) ^ 2 else 0) ≤ 1 / (p : ℝ) ^ 2
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_rfl
    · positivity
  have h2 : ∑ pq ∈ PS ×ˢ QS, 2 * ((1 : ℝ) / (pq.1 : ℝ) ^ 2 * (1 / (pq.2 : ℝ) ^ 2))
      = 2 * ((∑ p ∈ PS, (1 : ℝ) / (p : ℝ) ^ 2) * ∑ q ∈ QS, (1 : ℝ) / (q : ℝ) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]
  have h3 : (∑ p ∈ PS, (1 : ℝ) / (p : ℝ) ^ 2) * ∑ q ∈ QS, (1 : ℝ) / (q : ℝ) ^ 2 ≤ dB * kB :=
    mul_le_mul hd hk hk0 dB_nonneg
  unfold pairWeight
  rw [Finset.sum_add_distrib, h2]
  linarith

/-- K4.5: small pairs `p, q ≤ T`, for any cutoff `T`. -/
theorem count_smallPairs (N s b T : ℕ) (X : Finset ℕ) (hX : X ⊆ Finset.range N)
    (htype : ∀ a ∈ X, typeOf a = s)
    (h : ∀ a ∈ X, ∃ p q, InD p ∧ p ≤ T ∧ q.Prime ∧ 7 ≤ q ∧ q ≤ T ∧
      p ^ 2 ∣ a * a + 1 ∧ q ^ 2 ∣ a * b + 1) :
    (X.card : ℝ) ≤ (N : ℝ) / 900 * (dB * (1 + 2 * kB)) + 2 * ((T : ℝ) + 1) ^ 2 := by
  have hPSm : ∀ p ∈ (Finset.range (T + 1)).filter (fun p => InD p), InD p :=
    fun p hp => (Finset.mem_filter.1 hp).2
  have hQSm : ∀ q ∈ (Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q),
      q.Prime ∧ 7 ≤ q := fun q hq => (Finset.mem_filter.1 hq).2
  have hsub : X ⊆ (((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
      ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q))).biUnion
      (fun pq : ℕ × ℕ => pairSet N s b pq.1 pq.2) := by
    intro a ha
    obtain ⟨p, q, hp, hpT, hq, h7, hqT, hd1, hd2⟩ := h a ha
    refine Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq, h7⟩
    · exact Finset.mem_filter.2 ⟨hX ha, htype a ha, hd1, hd2⟩
  have h1 : (X.card : ℝ) ≤ ((∑ pq ∈ ((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
      ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q)),
      (pairSet N s b pq.1 pq.2).card : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Nat.cast_sum] at h1
  have h2 : ∑ pq ∈ ((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
      ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q)),
      ((pairSet N s b pq.1 pq.2).card : ℝ)
      ≤ ∑ pq ∈ ((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
      ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q)),
      ((N : ℝ) / 900 * pairWeight pq.1 pq.2 + 2) := by
    apply Finset.sum_le_sum
    intro pq hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq
    exact pairSet_card_le N s b pq.1 pq.2 (hPSm _ hp) (hQSm _ hq).1 (hQSm _ hq).2
  have h3 : ∑ pq ∈ ((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
      ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q)),
      ((N : ℝ) / 900 * pairWeight pq.1 pq.2 + 2)
      = (N : ℝ) / 900 * ∑ pq ∈ ((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
        ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q)), pairWeight pq.1 pq.2
        + 2 * ((((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
          ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q))).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hw := sum_pairWeight_le _ _ hPSm hQSm
  have hN : (0 : ℝ) ≤ (N : ℝ) / 900 := by positivity
  have hw' := mul_le_mul_of_nonneg_left hw hN
  have hcardN : (((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
      ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q))).card
      ≤ (T + 1) * (T + 1) := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  have hcardR : ((((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
      ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q))).card : ℝ)
      ≤ ((T : ℝ) + 1) ^ 2 := by
    have hc : ((((Finset.range (T + 1)).filter (fun p => InD p)) ×ˢ
        ((Finset.range (T + 1)).filter (fun q => q.Prime ∧ 7 ≤ q))).card : ℝ)
        ≤ (((T + 1) * (T + 1) : ℕ) : ℝ) := by exact_mod_cast hcardN
    push_cast at hc
    have e : ((T : ℝ) + 1) ^ 2 = ((T : ℝ) + 1) * ((T : ℝ) + 1) := by ring
    rw [e]
    exact hc
  linarith

/-- K4.6 (the `j` bound; replaces paper Lemma 4.3 by a union bound). -/
theorem jcap (N s b : ℕ) (hb : b < N) (X : Finset ℕ) (hX : X ⊆ Finset.range N)
    (htype : ∀ a ∈ X, typeOf a = s) (hDP : ∀ a ∈ X, Dev a ∧ Pev b a) :
    (X.card : ℝ) ≤ (N : ℝ) / 900 * ((Js : ℝ) / 10 ^ 6)
      + (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2) := by
  classical
  have hcover : X ⊆ X.filter (fun a => ∃ p, InD p ∧ Tpair < p ∧ p ^ 2 ∣ a * a + 1)
      ∪ (X.filter (fun a => ∃ q, q.Prime ∧ 7 ≤ q ∧ Tpair < q ∧ q ^ 2 ∣ a * b + 1)
      ∪ X.filter (fun a => ∃ p q, InD p ∧ p ≤ Tpair ∧ q.Prime ∧ 7 ≤ q ∧ q ≤ Tpair ∧
          p ^ 2 ∣ a * a + 1 ∧ q ^ 2 ∣ a * b + 1)) := by
    intro a ha
    obtain ⟨⟨p, hp, hpd⟩, ⟨q, hq, h7, hqd⟩⟩ := hDP a ha
    by_cases hpT : Tpair < p
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, p, hp, hpT, hpd⟩)
    · by_cases hqT : Tpair < q
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨ha, q, hq, h7, hqT, hqd⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨ha, p, q, hp, not_lt.1 hpT, hq, h7, not_lt.1 hqT, hpd, hqd⟩))
  have hcard : (X.card : ℝ)
      ≤ ((X.filter (fun a => ∃ p, InD p ∧ Tpair < p ∧ p ^ 2 ∣ a * a + 1)).card : ℝ)
      + (((X.filter (fun a => ∃ q, q.Prime ∧ 7 ≤ q ∧ Tpair < q ∧ q ^ 2 ∣ a * b + 1)).card : ℝ)
      + ((X.filter (fun a => ∃ p q, InD p ∧ p ≤ Tpair ∧ q.Prime ∧ 7 ≤ q ∧ q ≤ Tpair ∧
          p ^ 2 ∣ a * a + 1 ∧ q ^ 2 ∣ a * b + 1)).card : ℝ)) := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le
      (X.filter (fun a => ∃ p, InD p ∧ Tpair < p ∧ p ^ 2 ∣ a * a + 1))
      (X.filter (fun a => ∃ q, q.Prime ∧ 7 ≤ q ∧ Tpair < q ∧ q ^ 2 ∣ a * b + 1)
      ∪ X.filter (fun a => ∃ p q, InD p ∧ p ≤ Tpair ∧ q.Prime ∧ 7 ≤ q ∧ q ≤ Tpair ∧
          p ^ 2 ∣ a * a + 1 ∧ q ^ 2 ∣ a * b + 1))
    have h3 := Finset.card_union_le
      (X.filter (fun a => ∃ q, q.Prime ∧ 7 ≤ q ∧ Tpair < q ∧ q ^ 2 ∣ a * b + 1))
      (X.filter (fun a => ∃ p q, InD p ∧ p ≤ Tpair ∧ q.Prime ∧ 7 ≤ q ∧ q ≤ Tpair ∧
          p ^ 2 ∣ a * a + 1 ∧ q ^ 2 ∣ a * b + 1))
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_left h3 _))
  have hT1 : 1 ≤ Tpair := by unfold Tpair; norm_num
  -- large `p` in the `D` event
  have hPDm : ∀ p ∈ (Finset.range N).filter (fun p => InD p ∧ Tpair < p), InD p :=
    fun p hp => (Finset.mem_filter.1 hp).2.1
  have hx1 := count_D_over N s ((Finset.range N).filter (fun p => InD p ∧ Tpair < p)) hPDm
    (X.filter (fun a => ∃ p, InD p ∧ Tpair < p ∧ p ^ 2 ∣ a * a + 1))
    ((Finset.filter_subset _ _).trans hX)
    (fun a ha => htype a (Finset.mem_filter.1 ha).1)
    (fun a ha => by
      obtain ⟨p, hp, hpT, hpd⟩ := (Finset.mem_filter.1 ha).2
      have haN : a < N := Finset.mem_range.1 (hX (Finset.mem_filter.1 ha).1)
      exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2
        (lt_of_sq_dvd p a a N hp.1.two_le haN haN hpd), hp, hpT⟩, hpd⟩)
  have hs1 := sum_inv_sq_tail Tpair hT1 ((Finset.range N).filter (fun p => InD p ∧ Tpair < p))
    (fun p hp => (Finset.mem_filter.1 hp).2.2)
  have hc1 := card_le_primeCounting' N ((Finset.range N).filter (fun p => InD p ∧ Tpair < p))
    (fun p hp => ⟨(Finset.mem_filter.1 hp).2.1.1, Finset.mem_range.1 (Finset.mem_filter.1 hp).1⟩)
  -- large `q` in the `P` event
  have hQBm : ∀ q ∈ (Finset.range N).filter (fun q => q.Prime ∧ 7 ≤ q ∧ Tpair < q),
      q.Prime ∧ 7 ≤ q := fun q hq =>
    ⟨(Finset.mem_filter.1 hq).2.1, (Finset.mem_filter.1 hq).2.2.1⟩
  have hx2 := count_P_over N s b
    ((Finset.range N).filter (fun q => q.Prime ∧ 7 ≤ q ∧ Tpair < q)) hQBm
    (X.filter (fun a => ∃ q, q.Prime ∧ 7 ≤ q ∧ Tpair < q ∧ q ^ 2 ∣ a * b + 1))
    ((Finset.filter_subset _ _).trans hX)
    (fun a ha => htype a (Finset.mem_filter.1 ha).1)
    (fun a ha => by
      obtain ⟨q, hq, h7, hqT, hqd⟩ := (Finset.mem_filter.1 ha).2
      have haN : a < N := Finset.mem_range.1 (hX (Finset.mem_filter.1 ha).1)
      exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2
        (lt_of_sq_dvd q a b N hq.two_le haN hb hqd), hq, h7, hqT⟩, hqd⟩)
  have hs2 := sum_inv_sq_tail Tpair hT1
    ((Finset.range N).filter (fun q => q.Prime ∧ 7 ≤ q ∧ Tpair < q))
    (fun q hq => (Finset.mem_filter.1 hq).2.2.2)
  have hc2 := card_le_primeCounting' N
    ((Finset.range N).filter (fun q => q.Prime ∧ 7 ≤ q ∧ Tpair < q))
    (fun q hq => ⟨(Finset.mem_filter.1 hq).2.1, Finset.mem_range.1 (Finset.mem_filter.1 hq).1⟩)
  -- small pairs
  have hx3 := count_smallPairs N s b Tpair
    (X.filter (fun a => ∃ p q, InD p ∧ p ≤ Tpair ∧ q.Prime ∧ 7 ≤ q ∧ q ≤ Tpair ∧
      p ^ 2 ∣ a * a + 1 ∧ q ^ 2 ∣ a * b + 1))
    ((Finset.filter_subset _ _).trans hX)
    (fun a ha => htype a (Finset.mem_filter.1 ha).1) (fun a ha => (Finset.mem_filter.1 ha).2)
  have hN : (0 : ℝ) ≤ (N : ℝ) / 900 := by positivity
  have hm1 := mul_le_mul_of_nonneg_left hs1 hN
  have hm2 := mul_le_mul_of_nonneg_left hs2 hN
  have hnum := mul_le_mul_of_nonneg_left jcap_numeric hN
  have e3 : (N : ℝ) / 900 * (dB * (1 + 2 * kB) + 3 / (Tpair : ℝ))
      = (N : ℝ) / 900 * (dB * (1 + 2 * kB)) + 3 * ((N : ℝ) / 900 * (1 / (Tpair : ℝ))) := by
    ring
  rw [e3] at hnum
  linarith

end Erdos848
