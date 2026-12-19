import Erdos848.Numeric
import Erdos848.Events

/-!
# The prime-sum bounds behind the caps `Ks` and `Js` (route A)

From the kernel sums of `Numeric.lean` to real inequalities (blueprint Part 3):

* `sum_bigPrime_le_kB`: any finite set of primes `q ≥ 7` has `∑ 1/q² ≤ kB`;
* `sum_D_le_dB`: any finite set of primes `p ∈ 𝒟` has `∑ 1/p² ≤ dB`;
* `kcap_numeric`: `kB ≤ Ks / 10^6`;
* `jcap_numeric`: `dB * (1 + 2 * kB) + 3 / Tpair ≤ Js / 10^6`, with the fixed pair cutoff
  `Tpair = 250000`.

Primes up to `Tnum = 10^4` are covered by the lists; larger ones by the telescoping tail
`∑_{n > T} 1/n² ≤ 1/T` (for `𝒟`, applied to `m = (p - 1) / 4`).
-/

namespace Erdos848

/-! ## The ceiling bound -/

/-- `a ≤ ⌈a / b⌉ * b`. -/
theorem le_ceil_div_mul (a b : ℕ) (hb : 0 < b) : a ≤ (a + b - 1) / b * b := by
  have h : a + b - 1 < (a + b - 1) / b * b + b := Nat.lt_div_mul_add hb
  generalize (a + b - 1) / b * b = x at h ⊢
  omega

/-- N3.3: `1 / n² ≤ ⌈10^12 / n²⌉ / 10^12`. -/
theorem inv_sq_le_ceilScaled (n : ℕ) (hn : 0 < n) :
    (1 : ℝ) / (n : ℝ) ^ 2 ≤ (ceilScaled n : ℝ) / 10 ^ 12 := by
  have hN : 10 ^ 12 ≤ ceilScaled n * (n * n) := le_ceil_div_mul (10 ^ 12) (n * n) (Nat.mul_pos hn hn)
  have hR : ((10 ^ 12 : ℕ) : ℝ) ≤ ((ceilScaled n * (n * n) : ℕ) : ℝ) := by exact_mod_cast hN
  push_cast at hR
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (1 : ℝ) ≤ (ceilScaled n : ℝ) / 10 ^ 12 * (n : ℝ) ^ 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)
  have e : (ceilScaled n : ℝ) / 10 ^ 12 * (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2)
      = (ceilScaled n : ℝ) / 10 ^ 12 := by
    have hn0 : (n : ℝ) ≠ 0 := hnr.ne'
    field_simp
  rw [e, one_mul] at h2
  exact h2

/-! ## Membership of primes in the lists -/

/-- `P97` as a list product. -/
theorem P97_eq_prod : P97 = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97] : List ℕ).prod := by decide +kernel

/-- A prime above 97 is coprime to `P97`. -/
theorem gcd_P97_of_prime (q : ℕ) (hq : q.Prime) (h : 97 < q) : Nat.gcd q P97 = 1 := by
  have hnd : ¬ q ∣ P97 := by
    intro hd
    rw [P97_eq_prod] at hd
    obtain ⟨a, ha, hda⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
    have ha97 : 0 < a ∧ a ≤ 97 := by
      simp at ha
      omega
    have := Nat.le_of_dvd ha97.1 hda
    omega
  exact (Nat.Prime.coprime_iff_not_dvd hq).2 hnd

/-- N3.4: every prime `7 ≤ q ≤ Tnum` is in `kList`. -/
theorem mem_kList (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q) (hT : q ≤ Tnum) : q ∈ kList := by
  by_cases h100 : q ≤ 100
  · unfold kList
    interval_cases q <;>
      first
        | exact List.mem_append_left _ (by decide)
        | exact absurd hq (by norm_num)
  · have h101 : 101 ≤ q := by omega
    have hg : Nat.gcd q P97 = 1 := gcd_P97_of_prime q hq (by omega)
    unfold kList
    refine List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_range.2 (by omega), ?_⟩)
    simp [h101, hg]

/-- N3.5: every `p ∈ 𝒟` with `p ≤ Tnum` is in `dList`. -/
theorem mem_dList (p : ℕ) (hp : InD p) (hT : p ≤ Tnum) : p ∈ dList := by
  obtain ⟨hpp, h41, h13⟩ := hp
  by_cases h100 : p ≤ 100
  · unfold dList
    interval_cases p <;>
      first
        | exact List.mem_append_left _ (by decide)
        | omega
        | exact absurd hpp (by norm_num)
  · have h101 : 101 ≤ p := by omega
    have hg : Nat.gcd p P97 = 1 := gcd_P97_of_prime p hpp (by omega)
    unfold dList
    refine List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_range.2 (by omega), ?_⟩)
    simp [h101, h41, hg]

/-! ## Sums over the lists -/

/-- A sum over the elements of a list is at most the list sum (no `Nodup` needed). -/
theorem sum_toFinset_le_sum_map (f : ℕ → ℕ) (L : List ℕ) :
    ∑ x ∈ L.toFinset, f x ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact le_trans ih (Nat.le_add_left _ _)
    · rw [Finset.sum_insert h]
      exact Nat.add_le_add_left ih _

/-- A set of positive members of a list `L` has `∑ 1/q² ≤ (∑_{n ∈ L} ⌈10^12/n²⌉) / 10^12`. -/
theorem sum_inv_sq_le_list (L : List ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q ∈ L ∧ 0 < q) :
    ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ^ 2 ≤ ((L.map ceilScaled).sum : ℝ) / 10 ^ 12 := by
  have h1 : ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ^ 2 ≤ ∑ q ∈ S, (ceilScaled q : ℝ) / 10 ^ 12 :=
    Finset.sum_le_sum (fun q hq => inv_sq_le_ceilScaled q (hS q hq).2)
  have h2 : ∑ q ∈ S, (ceilScaled q : ℝ) / 10 ^ 12
      ≤ ∑ q ∈ L.toFinset, (ceilScaled q : ℝ) / 10 ^ 12 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => List.mem_toFinset.2 (hS q hq).1) (fun _ _ _ => by positivity)
  have h3 : ∑ q ∈ L.toFinset, (ceilScaled q : ℝ) / 10 ^ 12
      = ((∑ q ∈ L.toFinset, ceilScaled q : ℕ) : ℝ) / 10 ^ 12 := by
    rw [Nat.cast_sum, Finset.sum_div]
  have h4 : ((∑ q ∈ L.toFinset, ceilScaled q : ℕ) : ℝ) ≤ ((L.map ceilScaled).sum : ℝ) := by
    exact_mod_cast sum_toFinset_le_sum_map ceilScaled L
  have h5 : ((∑ q ∈ L.toFinset, ceilScaled q : ℕ) : ℝ) / 10 ^ 12
      ≤ ((L.map ceilScaled).sum : ℝ) / 10 ^ 12 := by
    have hpos : (0 : ℝ) < 10 ^ 12 := by positivity
    have := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 12)
    rw [div_eq_mul_one_div, div_eq_mul_one_div ((L.map ceilScaled).sum : ℝ)]
    exact this
  linarith

/-! ## Tails -/

/-- Telescoping step. -/
theorem inv_sq_succ_le (x : ℝ) (hx : 1 ≤ x) :
    1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have e : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    have h1 : x ≠ 0 := hx0.ne'
    have h2 : x + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- `∑_{i < k} 1/(T+1+i)² ≤ 1/T - 1/(T+k)`. -/
theorem tail_range (T k : ℕ) (hT : 1 ≤ T) :
    ∑ i ∈ Finset.range k, (1 : ℝ) / ((T + 1 + i : ℕ) : ℝ) ^ 2
      ≤ 1 / (T : ℝ) - 1 / ((T : ℝ) + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hx : (1 : ℝ) ≤ (T : ℝ) + k := by
      have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hstep := inv_sq_succ_le ((T : ℝ) + k) hx
    have e1 : ((T + 1 + k : ℕ) : ℝ) = (T : ℝ) + k + 1 := by
      push_cast
      ring
    have e2 : (T : ℝ) + ((k + 1 : ℕ) : ℝ) = (T : ℝ) + k + 1 := by
      push_cast
      ring
    rw [e1, e2]
    linarith

/-- N3.8: a finite set of integers above `T` has `∑ 1/n² ≤ 1/T`. -/
theorem sum_inv_sq_tail (T : ℕ) (hT : 1 ≤ T) (S : Finset ℕ) (hS : ∀ n ∈ S, T < n) :
    ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (T : ℝ) := by
  have hsub : S ⊆ (Finset.range (S.sup id)).image (fun i => T + 1 + i) := by
    intro n hn
    have h1 := hS n hn
    have h2 : n ≤ S.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_image.2 ⟨n - T - 1, Finset.mem_range.2 (by omega), by omega⟩
  have hinj : Set.InjOn (fun i => T + 1 + i) (Finset.range (S.sup id) : Set ℕ) := by
    intro a _ b _ h
    have h' : T + 1 + a = T + 1 + b := h
    omega
  have h1 : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ^ 2
      ≤ ∑ n ∈ (Finset.range (S.sup id)).image (fun i => T + 1 + i), (1 : ℝ) / (n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ n ∈ (Finset.range (S.sup id)).image (fun i => T + 1 + i), (1 : ℝ) / (n : ℝ) ^ 2
      = ∑ i ∈ Finset.range (S.sup id), (1 : ℝ) / ((T + 1 + i : ℕ) : ℝ) ^ 2 :=
    Finset.sum_image hinj
  have h3 := tail_range T (S.sup id) hT
  have h4 : (0 : ℝ) ≤ 1 / ((T : ℝ) + (S.sup id : ℕ)) := by positivity
  linarith

/-- One term of the `𝒟` tail: `1/(4m+1)² ≤ (1/16) * (1/m²)`. -/
theorem inv_sq_four_mul_add_one (m : ℕ) (hm : 0 < m) :
    (1 : ℝ) / ((4 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 16 * (1 / (m : ℝ) ^ 2) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 : ℝ) / ((4 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (16 * (m : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith
  rw [one_div_mul_one_div]
  exact h1

/-- A finite set of integers `p ≡ 1 (mod 4)` above `10^4` has `∑ 1/p² ≤ (1/16) * (1/2499)`. -/
theorem sum_inv_sq_tail_mod4 (S : Finset ℕ) (hS : ∀ p ∈ S, p % 4 = 1 ∧ 10000 < p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 16 * (1 / 2499) := by
  have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ S, 1 / 16 * ((1 : ℝ) / ((p / 4 : ℕ) : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro p hp
    have h := hS p hp
    have e : 4 * (p / 4) + 1 = p := by omega
    have ht := inv_sq_four_mul_add_one (p / 4) (by omega)
    rw [e] at ht
    exact ht
  have hinj : Set.InjOn (fun p : ℕ => p / 4) (S : Set ℕ) := by
    intro a ha b hb h
    have h' : a / 4 = b / 4 := h
    have h1 := (hS a (Finset.mem_coe.1 ha)).1
    have h2 := (hS b (Finset.mem_coe.1 hb)).1
    omega
  have h2 : ∑ p ∈ S, 1 / 16 * ((1 : ℝ) / ((p / 4 : ℕ) : ℝ) ^ 2)
      = 1 / 16 * ∑ m ∈ S.image (fun p : ℕ => p / 4), (1 : ℝ) / (m : ℝ) ^ 2 := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
  have h3 : ∑ m ∈ S.image (fun p : ℕ => p / 4), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((2499 : ℕ) : ℝ) := by
    apply sum_inv_sq_tail 2499 (by norm_num)
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
    have h := hS p hp
    show 2499 < p / 4
    omega
  have h4 : (1 : ℝ) / ((2499 : ℕ) : ℝ) = 1 / 2499 := by norm_num
  rw [h4] at h3
  have h5 : (1 : ℝ) / 16 * ∑ m ∈ S.image (fun p : ℕ => p / 4), (1 : ℝ) / (m : ℝ) ^ 2
      ≤ 1 / 16 * (1 / 2499) := mul_le_mul_of_nonneg_left h3 (by norm_num)
  linarith

/-! ## The two constants and the caps -/

/-- Upper bound for `∑_{q ≥ 7 prime} 1/q²`. -/
noncomputable def kB : ℝ := 51126493835 / 10 ^ 12 + 1 / 10 ^ 4

/-- Upper bound for `∑_{p ∈ 𝒟} 1/p²`. -/
noncomputable def dB : ℝ := 13808895655 / 10 ^ 12 + 1 / 16 * (1 / 2499)

/-- The fixed cutoff for prime pairs in the `D ∧ P` count. -/
def Tpair : ℕ := 250000

theorem kB_nonneg : 0 ≤ kB := by unfold kB; positivity

theorem dB_nonneg : 0 ≤ dB := by unfold dB; positivity

/-- N3.6: any finite set of primes `q ≥ 7` has `∑ 1/q² ≤ kB`. -/
theorem sum_bigPrime_le_kB (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 7 ≤ q) :
    ∑ q ∈ S, (1 : ℝ) / (q : ℝ) ^ 2 ≤ kB := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun q => q ≤ Tnum)
    (fun q => (1 : ℝ) / (q : ℝ) ^ 2)
  have hsmall : ∑ q ∈ S.filter (fun q => q ≤ Tnum), (1 : ℝ) / (q : ℝ) ^ 2
      ≤ 51126493835 / 10 ^ 12 := by
    have h := sum_inv_sq_le_list kList (S.filter (fun q => q ≤ Tnum)) (fun q hq => by
      have h1 := Finset.mem_filter.1 hq
      have h2 := hS q h1.1
      exact ⟨mem_kList q h2.1 h2.2 h1.2, by omega⟩)
    rw [kList_sum] at h
    exact_mod_cast h
  have hbig : ∑ q ∈ S.filter (fun q => ¬ q ≤ Tnum), (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 10 ^ 4 := by
    have h := sum_inv_sq_tail Tnum (by unfold Tnum; norm_num)
      (S.filter (fun q => ¬ q ≤ Tnum)) (fun q hq => not_le.1 (Finset.mem_filter.1 hq).2)
    have e : (1 : ℝ) / ((Tnum : ℕ) : ℝ) = 1 / 10 ^ 4 := by unfold Tnum; norm_num
    rw [e] at h
    exact h
  unfold kB
  linarith

/-- N3.7: any finite set of primes `p ∈ 𝒟` has `∑ 1/p² ≤ dB`. -/
theorem sum_D_le_dB (S : Finset ℕ) (hS : ∀ p ∈ S, InD p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ dB := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ Tnum)
    (fun p => (1 : ℝ) / (p : ℝ) ^ 2)
  have hsmall : ∑ p ∈ S.filter (fun p => p ≤ Tnum), (1 : ℝ) / (p : ℝ) ^ 2
      ≤ 13808895655 / 10 ^ 12 := by
    have h := sum_inv_sq_le_list dList (S.filter (fun p => p ≤ Tnum)) (fun p hp => by
      have h1 := Finset.mem_filter.1 hp
      have h2 := hS p h1.1
      have h13 := h2.2.2
      exact ⟨mem_dList p h2 h1.2, by omega⟩)
    rw [dList_sum] at h
    exact_mod_cast h
  have hbig : ∑ p ∈ S.filter (fun p => ¬ p ≤ Tnum), (1 : ℝ) / (p : ℝ) ^ 2
      ≤ 1 / 16 * (1 / 2499) := by
    apply sum_inv_sq_tail_mod4
    intro p hp
    have h1 := Finset.mem_filter.1 hp
    have h2 := (hS p h1.1).2.1
    have h3 : ¬ p ≤ Tnum := h1.2
    unfold Tnum at h3
    exact ⟨h2, by omega⟩
  unfold dB
  linarith

/-- N3.9: the `k` cap fits under `Ks`. -/
theorem kcap_numeric : kB ≤ (Ks : ℝ) / 10 ^ 6 := by
  unfold kB Ks
  norm_num

/-- N3.10: the `j` cap, with the pair cutoff `Tpair`, fits under `Js`. -/
theorem jcap_numeric : dB * (1 + 2 * kB) + 3 / (Tpair : ℝ) ≤ (Js : ℝ) / 10 ^ 6 := by
  unfold dB kB Tpair Js
  norm_num

end Erdos848
