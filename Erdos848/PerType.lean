import Erdos848.Caps

/-!
# Per-type bounds and the weighted count (blueprint Part 5 and A8.1, A8.2)

Paper Proposition 5.1 with explicit errors. For an admissible `A ⊆ range N`, the
elements of type `s` number at most

* `N / 900 + 1` always;
* `(N / 900) * (Ks / 10^6) + π'(N)` when some type present in `A` is not glued to `s`;
* `(N / 900) * (Js / 10^6) + 3 π'(N) + 2 (Tpair + 1)^2` when `s` is outside `C`
  (this is where the diagonal condition is used).

Summing over the at most 900 types gives `card_le_weighted`.
-/

namespace Erdos848

instance (s t : ℕ) : Decidable (Glued s t) := by unfold Glued; infer_instance

theorem fiber_subset (A : Finset ℕ) (s : ℕ) : fiber A s ⊆ A := Finset.filter_subset _ _

theorem typeOf_of_mem_fiber {A : Finset ℕ} {s a : ℕ} (h : a ∈ fiber A s) : typeOf a = s :=
  (Finset.mem_filter.1 h).2

/-- T5.1: the trivial bound (weight 1). -/
theorem fiber_card_trivial (A : Finset ℕ) (N s : ℕ) (hA : A ⊆ Finset.range N) :
    ((fiber A s).card : ℝ) ≤ (N : ℝ) / 900 + 1 := by
  have h := card_le_of_pairwise_modEq 900 N (by norm_num) (fiber A s)
    ((fiber_subset A s).trans hA)
    (fun a ha a' ha' => by
      have e1 : a % 900 = s := typeOf_of_mem_fiber ha
      have e2 : a' % 900 = s := typeOf_of_mem_fiber ha'
      exact e1.trans e2.symm)
  exact_mod_cast h

/-- T5.2: a type with a non-glued partner type `t` present in `A` (weight `Ks / 10^6`). -/
theorem fiber_card_C (A : Finset ℕ) (N s t : ℕ) (hA : A ⊆ Finset.range N)
    (hadm : IsAdmissible A) (ht : t ∈ A.image typeOf) (hng : ¬ Glued s t) :
    ((fiber A s).card : ℝ)
      ≤ (N : ℝ) / 900 * ((Ks : ℝ) / 10 ^ 6) + (Nat.primeCounting' N : ℝ) := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht
  exact kcap N s b (Finset.mem_range.1 (hA hb)) (fiber A s) ((fiber_subset A s).trans hA)
    (fun a ha => typeOf_of_mem_fiber ha)
    (fun a ha => pev_of_not_glued a b (hadm a (fiber_subset A s ha) b hb)
      (by rw [typeOf_of_mem_fiber ha]; exact hng))

/-- T5.3: a type outside `C` (weight `Js / 10^6`); uses the diagonal condition. -/
theorem fiber_card_nonC (A : Finset ℕ) (N s : ℕ) (hA : A ⊆ Finset.range N)
    (hadm : IsAdmissible A) (hs : ¬ InC s) :
    ((fiber A s).card : ℝ)
      ≤ (N : ℝ) / 900 * ((Js : ℝ) / 10 ^ 6)
        + (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2) := by
  rcases (fiber A s).eq_empty_or_nonempty with hemp | ⟨b, hb⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hbA := fiber_subset A s hb
    have hbs : typeOf b = s := typeOf_of_mem_fiber hb
    exact jcap N s b (Finset.mem_range.1 (hA hbA)) (fiber A s) ((fiber_subset A s).trans hA)
      (fun a ha => typeOf_of_mem_fiber ha)
      (fun a ha => by
        have haA := fiber_subset A s ha
        have has : typeOf a = s := typeOf_of_mem_fiber ha
        refine ⟨dev_of_not_squarefree a ?_ (hadm a haA a haA),
          pev_of_not_glued a b (hadm a haA b hbA) ?_⟩
        · intro hC
          exact hs (has ▸ (inC_typeOf a).2 hC)
        · rw [has, hbs]
          exact not_glued_self s hs)

/-! ## Type sets and the weighted count -/

/-- Types present in `A`. -/
def types (A : Finset ℕ) : Finset ℕ := A.image typeOf

/-- Types of `C` present in `A`. -/
def cTypes (A : Finset ℕ) : Finset ℕ := (types A).filter (fun s => InC s)

/-- Types outside `C` present in `A`. -/
def ncTypes (A : Finset ℕ) : Finset ℕ := (types A).filter (fun s => ¬ InC s)

/-- Weight-1 types: in `C` and glued to every type present. -/
def wTypes (A : Finset ℕ) : Finset ℕ :=
  (cTypes A).filter (fun s => ∀ t ∈ types A, Glued s t)

/-- The other types of `C` present: some type present is not glued to them. -/
def mTypes (A : Finset ℕ) : Finset ℕ :=
  (cTypes A).filter (fun s => ¬ ∀ t ∈ types A, Glued s t)

theorem types_subset_range (A : Finset ℕ) : types A ⊆ Finset.range 900 := by
  intro s hs
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hs
  exact Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))

theorem types_card_le (A : Finset ℕ) : (types A).card ≤ 900 := by
  simpa using Finset.card_le_card (types_subset_range A)

/-- `|W| + |M| = |C-types|`, as reals. -/
theorem wTypes_card_add_mTypes_card (A : Finset ℕ) :
    ((wTypes A).card : ℝ) + ((mTypes A).card : ℝ) = ((cTypes A).card : ℝ) := by
  have h := Finset.sum_filter_add_sum_filter_not (cTypes A)
    (fun s => ∀ t ∈ types A, Glued s t) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-- `|C-types| + |non-C types| = |types|`, as reals. -/
theorem cTypes_card_add_ncTypes_card (A : Finset ℕ) :
    ((cTypes A).card : ℝ) + ((ncTypes A).card : ℝ) = ((types A).card : ℝ) := by
  have h := Finset.sum_filter_add_sum_filter_not (types A) (fun s => InC s) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-- A8.1: split `|A|` by types. -/
theorem card_eq_sum_fibers (A : Finset ℕ) :
    (A.card : ℝ) = ∑ s ∈ types A, ((fiber A s).card : ℝ) := by
  have h : A.card = ∑ s ∈ types A, (fiber A s).card :=
    Finset.card_eq_sum_card_fiberwise (f := typeOf) (s := A) (t := types A)
      (fun a ha => Finset.mem_coe.2 (Finset.mem_image_of_mem typeOf (Finset.mem_coe.1 ha)))
  rw [h, Nat.cast_sum]

/-- A8.2: the per-type bounds summed (paper Prop. 5.1 with explicit errors). -/
theorem card_le_weighted (A : Finset ℕ) (N : ℕ) (hA : A ⊆ Finset.range N)
    (hadm : IsAdmissible A) :
    (A.card : ℝ) ≤ (N : ℝ) / 900 * (((wTypes A).card : ℝ)
        + (Ks : ℝ) / 10 ^ 6 * ((mTypes A).card : ℝ)
        + (Js : ℝ) / 10 ^ 6 * ((ncTypes A).card : ℝ))
      + 900 * (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2 + 1) := by
  have hpi : (0 : ℝ) ≤ (Nat.primeCounting' N : ℝ) := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ 2 * ((Tpair : ℝ) + 1) ^ 2 := by positivity
  have hw0 : (0 : ℝ) ≤ ((wTypes A).card : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ ((mTypes A).card : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ ((ncTypes A).card : ℝ) := Nat.cast_nonneg _
  have h1 : ∑ s ∈ cTypes A, ((fiber A s).card : ℝ) + ∑ s ∈ ncTypes A, ((fiber A s).card : ℝ)
      = ∑ s ∈ types A, ((fiber A s).card : ℝ) :=
    Finset.sum_filter_add_sum_filter_not (types A) (fun s => InC s)
      (fun s => ((fiber A s).card : ℝ))
  have h2 : ∑ s ∈ wTypes A, ((fiber A s).card : ℝ) + ∑ s ∈ mTypes A, ((fiber A s).card : ℝ)
      = ∑ s ∈ cTypes A, ((fiber A s).card : ℝ) :=
    Finset.sum_filter_add_sum_filter_not (cTypes A) (fun s => ∀ t ∈ types A, Glued s t)
      (fun s => ((fiber A s).card : ℝ))
  have hW : ∑ s ∈ wTypes A, ((fiber A s).card : ℝ)
      ≤ ((wTypes A).card : ℝ) * ((N : ℝ) / 900 + 1) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun s _ => fiber_card_trivial A N s hA)
  have hM : ∑ s ∈ mTypes A, ((fiber A s).card : ℝ)
      ≤ ((mTypes A).card : ℝ)
        * ((N : ℝ) / 900 * ((Ks : ℝ) / 10 ^ 6) + (Nat.primeCounting' N : ℝ)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun s hs => ?_)
    have hnot := (Finset.mem_filter.1 hs).2
    push Not at hnot
    obtain ⟨t, ht, hng⟩ := hnot
    exact fiber_card_C A N s t hA hadm ht hng
  have hNC : ∑ s ∈ ncTypes A, ((fiber A s).card : ℝ)
      ≤ ((ncTypes A).card : ℝ) * ((N : ℝ) / 900 * ((Js : ℝ) / 10 ^ 6)
        + (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2)) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _
      (fun s hs => fiber_card_nonC A N s hA hadm (Finset.mem_filter.1 hs).2)
  have hcount : ((wTypes A).card : ℝ) + ((mTypes A).card : ℝ) + ((ncTypes A).card : ℝ) ≤ 900 := by
    have e1 := wTypes_card_add_mTypes_card A
    have e2 := cTypes_card_add_ncTypes_card A
    have e3 : ((types A).card : ℝ) ≤ 900 := by exact_mod_cast types_card_le A
    linarith
  have a1 : ((wTypes A).card : ℝ) * 1 ≤ ((wTypes A).card : ℝ)
      * (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hw0
  have a2 : ((mTypes A).card : ℝ) * (Nat.primeCounting' N : ℝ) ≤ ((mTypes A).card : ℝ)
      * (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  have a3 : ((ncTypes A).card : ℝ) * (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2)
      ≤ ((ncTypes A).card : ℝ)
      * (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0
  have a4 : (((wTypes A).card : ℝ) + ((mTypes A).card : ℝ) + ((ncTypes A).card : ℝ))
      * (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2 + 1)
      ≤ 900 * (3 * (Nat.primeCounting' N : ℝ) + 2 * ((Tpair : ℝ) + 1) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_right hcount (by linarith)
  rw [card_eq_sum_fibers]
  linarith

end Erdos848
