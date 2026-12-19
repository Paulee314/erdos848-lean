import Erdos848.FiniteChecks
import Erdos848.PerType

/-!
# From type sets to a valid pair of closed masks (blueprint Parts 6, 7 and A8.3 to A8.7)

The paper's closure reduction (Lemma 6.1), connected to the bitmask data of
`Generated.lean` / `Closure.lean`.

* Signatures: `sigIdx s` is the index of `(s mod 4, s mod 9)`; across mod-25 classes a
  type in `C` is glued to another type exactly when their signatures are `relB`-related
  (`glued_iff_relB`). This proves the paper's "verified exhaustively" signature facts.
* `Rs X` is the polar `R(X)` of a signature set, `bitsOf x` the set of low 36 bits of a
  mask. Every `Rs X` is the bit set of one of the 64 closed masks (`exists_mask`, by
  induction on `X` from `masks_inter`), and on closed masks `polar` computes `Rs`
  (`bitsOf_polar`, from a kernel check over the 64 masks).
* `weighted_le`: for `A` in neither extremal class, the weighted type count of
  `PerType.lean` is at most 18, by `max_le` at the pair `(R(R(W7)), R(R(W18)))`.
-/

set_option maxRecDepth 100000

namespace Erdos848

/-! ## Further kernel checks -/

/-- The low 36 bits of `FULL` are set. -/
theorem FULL_testBit_check : (List.range 36).all (fun j => FULL.testBit j) = true := by
  decide +kernel

/-- Every atom mask, by index, is one of the 64 closed masks. -/
theorem atomsR_getD_mem_check :
    (List.range 36).all (fun i => closedMasks.contains (atomsR.getD i 0)) = true := by
  decide +kernel

/-- Every closed mask is below `2^36`. -/
theorem closedMasks_lt_check : closedMasks.all (fun x => decide (x < 2 ^ 36)) = true := by
  decide +kernel

/-- On the 64 closed masks, `polar` is the polar of the bit set, bit by bit. -/
theorem polar_testBit_check :
    closedMasks.all (fun P => (List.range 36).all (fun j =>
      (polar P atomsR).testBit j
        == (List.range 36).all (fun i => !P.testBit i || relB i j))) = true := by
  decide +kernel

/-- Each signature has exactly 23 types outside `C` (count form). -/
theorem nonC_countP_check :
    (List.range 36).all (fun i =>
      (List.range 900).countP
        (fun t => t % 25 != 7 && t % 25 != 18 && sigIdx t == i) == 23) = true := by
  decide +kernel

/-! ## The checks as statements about members -/

theorem FULL_testBit (j : ℕ) (hj : j < 36) : FULL.testBit j = true :=
  List.all_eq_true.1 FULL_testBit_check j (List.mem_range.2 hj)

theorem FULL_mem : FULL ∈ closedMasks := List.contains_iff_mem.1 FULL_mem_check

theorem atom_mem (i : ℕ) (hi : i < 36) : atomsR.getD i 0 ∈ closedMasks :=
  List.contains_iff_mem.1 (List.all_eq_true.1 atomsR_getD_mem_check i (List.mem_range.2 hi))

theorem inter_mem {x y : ℕ} (hx : x ∈ closedMasks) (hy : y ∈ closedMasks) :
    x &&& y ∈ closedMasks :=
  List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 masks_inter x hx) y hy)

theorem closedMask_lt {x : ℕ} (hx : x ∈ closedMasks) : x < 2 ^ 36 :=
  of_decide_eq_true (List.all_eq_true.1 closedMasks_lt_check x hx)

theorem atom_testBit (i j : ℕ) (hi : i < 36) (hj : j < 36) :
    (atomsR.getD i 0).testBit j = relB i j :=
  eq_of_beq (List.all_eq_true.1
    (List.all_eq_true.1 atomsR_testBit_check i (List.mem_range.2 hi)) j (List.mem_range.2 hj))

/-! ## Polars of signature sets and bit sets of masks -/

/-- `R(X)` on signature sets. -/
def Rs (X : Finset ℕ) : Finset ℕ :=
  (Finset.range 36).filter (fun j => ∀ i ∈ X, relB i j = true)

/-- The set of low 36 bits of a mask. -/
def bitsOf (x : ℕ) : Finset ℕ := (Finset.range 36).filter (fun i => x.testBit i = true)

theorem mem_Rs {X : Finset ℕ} {j : ℕ} : j ∈ Rs X ↔ j < 36 ∧ ∀ i ∈ X, relB i j = true := by
  unfold Rs
  rw [Finset.mem_filter, Finset.mem_range]

theorem mem_bitsOf {x i : ℕ} : i ∈ bitsOf x ↔ i < 36 ∧ x.testBit i = true := by
  unfold bitsOf
  rw [Finset.mem_filter, Finset.mem_range]

theorem relB_symm (i j : ℕ) : relB i j = relB j i := by
  unfold relB
  rw [Nat.mul_comm (sigA i), Nat.mul_comm (sigB i)]

theorem Rs_subset_range (X : Finset ℕ) : Rs X ⊆ Finset.range 36 :=
  fun _ hj => Finset.mem_range.2 (mem_Rs.1 hj).1

theorem Rs_anti {X Y : Finset ℕ} (h : X ⊆ Y) : Rs Y ⊆ Rs X :=
  fun _ hj => mem_Rs.2 ⟨(mem_Rs.1 hj).1, fun i hi => (mem_Rs.1 hj).2 i (h hi)⟩

theorem subset_Rs_Rs {X : Finset ℕ} (hX : X ⊆ Finset.range 36) : X ⊆ Rs (Rs X) := by
  intro j hj
  refine mem_Rs.2 ⟨Finset.mem_range.1 (hX hj), fun i hi => ?_⟩
  rw [relB_symm]
  exact (mem_Rs.1 hi).2 j hj

theorem Rs_Rs_Rs (X : Finset ℕ) (hX : X ⊆ Finset.range 36) : Rs (Rs (Rs X)) = Rs X :=
  Finset.Subset.antisymm (Rs_anti (subset_Rs_Rs hX)) (subset_Rs_Rs (Rs_subset_range X))

/-- G7.3: every polar of a signature set is the bit set of one of the 64 closed masks. -/
theorem exists_mask (X : Finset ℕ) (hX : X ⊆ Finset.range 36) :
    ∃ r ∈ closedMasks, bitsOf r = Rs X := by
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨FULL, FULL_mem, ?_⟩
    ext j
    rw [mem_bitsOf, mem_Rs]
    constructor
    · intro h
      exact ⟨h.1, fun i hi => by simp at hi⟩
    · intro h
      exact ⟨h.1, FULL_testBit j h.1⟩
  | insert i X hi ih =>
    obtain ⟨r, hr, hbits⟩ := ih (fun k hk => hX (Finset.mem_insert_of_mem hk))
    have hi36 : i < 36 := Finset.mem_range.1 (hX (Finset.mem_insert_self i X))
    refine ⟨atomsR.getD i 0 &&& r, inter_mem (atom_mem i hi36) hr, ?_⟩
    ext j
    rw [mem_bitsOf, mem_Rs, Nat.testBit_and, Bool.and_eq_true, Finset.forall_mem_insert]
    constructor
    · rintro ⟨hj, h1, h2⟩
      have hjr : j ∈ Rs X := by
        rw [← hbits]
        exact mem_bitsOf.2 ⟨hj, h2⟩
      rw [atom_testBit i j hi36 hj] at h1
      exact ⟨hj, h1, (mem_Rs.1 hjr).2⟩
    · rintro ⟨hj, h1, h2⟩
      have hjb : j ∈ bitsOf r := by
        rw [hbits]
        exact mem_Rs.2 ⟨hj, h2⟩
      rw [atom_testBit i j hi36 hj]
      exact ⟨hj, h1, (mem_bitsOf.1 hjb).2⟩

/-- Counting over `List.range` agrees with the card of the filtered `Finset.range`. -/
theorem countP_range (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ((Finset.range n).filter (fun i => p i = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : n ∉ (Finset.range n).filter (fun i => p i = true) := by simp
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p n = true
    · rw [if_pos h, Finset.card_insert_of_notMem hn]
      simp [h]
    · rw [if_neg h]
      simp [h]

theorem pop36_eq (x : ℕ) : pop36 x = (bitsOf x).card := by
  unfold pop36 bitsOf
  exact countP_range 36 (fun i => x.testBit i)

/-- On a closed mask, `polar` is the polar of the bit set. -/
theorem bitsOf_polar {P : ℕ} (hP : P ∈ closedMasks) :
    bitsOf (polar P atomsR) = Rs (bitsOf P) := by
  ext j
  rw [mem_bitsOf, mem_Rs]
  constructor
  · rintro ⟨hj, h⟩
    refine ⟨hj, fun i hi => ?_⟩
    have hc := eq_of_beq (List.all_eq_true.1
      (List.all_eq_true.1 polar_testBit_check P hP) j (List.mem_range.2 hj))
    rw [hc] at h
    have hi' := mem_bitsOf.1 hi
    have hall := List.all_eq_true.1 h i (List.mem_range.2 hi'.1)
    simpa [hi'.2] using hall
  · rintro ⟨hj, h⟩
    refine ⟨hj, ?_⟩
    have hc := eq_of_beq (List.all_eq_true.1
      (List.all_eq_true.1 polar_testBit_check P hP) j (List.mem_range.2 hj))
    rw [hc]
    apply List.all_eq_true.2
    intro i hi
    have hi36 := List.mem_range.1 hi
    by_cases hb : P.testBit i = true
    · simp [hb, h i (mem_bitsOf.2 ⟨hi36, hb⟩)]
    · simp [hb]

theorem bitsOf_and (x y : ℕ) : bitsOf (x &&& y) = bitsOf x ∩ bitsOf y := by
  ext j
  rw [Finset.mem_inter, mem_bitsOf, mem_bitsOf, mem_bitsOf, Nat.testBit_and, Bool.and_eq_true]
  tauto

theorem and_eq_left_of_bitsOf_subset {x y : ℕ} (hx : x < 2 ^ 36)
    (h : bitsOf x ⊆ bitsOf y) : x &&& y = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : j < 36
  · cases hxb : x.testBit j with
    | false => simp
    | true =>
      have hy := (mem_bitsOf.1 (h (mem_bitsOf.2 ⟨hj, hxb⟩))).2
      simp [hy]
  · have hf : x.testBit j = false :=
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
    simp [hf]

theorem ne_zero_of_mem_bitsOf {x j : ℕ} (h : j ∈ bitsOf x) : x ≠ 0 := by
  rintro rfl
  have := (mem_bitsOf.1 h).2
  simp at this

/-! ## Signatures of types -/

theorem sigIdx_lt (n : ℕ) : sigIdx n < 36 := by
  unfold sigIdx
  omega

theorem sigA_sigIdx (n : ℕ) : sigA (sigIdx n) = n % 4 := by
  unfold sigA sigIdx
  omega

theorem sigB_sigIdx (n : ℕ) : sigB (sigIdx n) = n % 9 := by
  unfold sigB sigIdx
  omega

theorem image_sigIdx_subset (X : Finset ℕ) : X.image sigIdx ⊆ Finset.range 36 := by
  intro j hj
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hj
  exact Finset.mem_range.2 (sigIdx_lt s)

/-- S6.3: across mod-25 classes, gluing of a `C` type is decided by signatures. -/
theorem glued_iff_relB (s t : ℕ) (hs : InC s) (ht : t % 25 ≠ s % 25) :
    Glued s t ↔ relB (sigIdx s) (sigIdx t) = true := by
  have h25 : ¬ 25 ∣ s * t + 1 := by
    intro hd
    have h1 : (s * t + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [mul_add_one_mod] at h1
    have ht25 : t % 25 < 25 := Nat.mod_lt _ (by norm_num)
    rcases hs with h7 | h18
    · rw [h7] at h1 ht
      omega
    · rw [h18] at h1 ht
      omega
  have h4 : 4 ∣ s * t + 1 ↔ ((s % 4) * (t % 4) + 1) % 4 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, mul_add_one_mod]
  have h9 : 9 ∣ s * t + 1 ↔ ((s % 9) * (t % 9) + 1) % 9 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, mul_add_one_mod]
  unfold Glued relB
  rw [sigA_sigIdx, sigA_sigIdx, sigB_sigIdx, sigB_sigIdx, Bool.or_eq_true, beq_iff_eq,
    beq_iff_eq, h4, h9]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h h25
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- S6.4: a type below 900 is determined by its residue mod 25 and its signature. -/
theorem sigIdx_injOn_class (X : Finset ℕ) (r : ℕ) (hX : ∀ s ∈ X, s < 900 ∧ s % 25 = r) :
    Set.InjOn sigIdx (X : Set ℕ) := by
  intro s hs s' hs' h
  have h1 := hX s (Finset.mem_coe.1 hs)
  have h2 := hX s' (Finset.mem_coe.1 hs')
  have h4 : s % 4 = s' % 4 := by
    unfold sigIdx at h
    omega
  have h9 : s % 9 = s' % 9 := by
    unfold sigIdx at h
    omega
  have m4 : s ≡ s' [MOD 4] := h4
  have m9 : s ≡ s' [MOD 9] := h9
  have m25 : s ≡ s' [MOD 25] := h1.2.trans h2.2.symm
  have m36 : s ≡ s' [MOD 4 * 9] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨m4, m9⟩
  have m900 : s ≡ s' [MOD 4 * 9 * 25] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨m36, m25⟩
  have e : s % 900 = s' % 900 := m900
  rw [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at e
  exact e

/-! ## Signature sets of `A` -/

/-- Signatures of the 7-class types present. -/
def sig7 (A : Finset ℕ) : Finset ℕ := ((types A).filter (fun s => s % 25 = 7)).image sigIdx

/-- Signatures of the 18-class types present. -/
def sig18 (A : Finset ℕ) : Finset ℕ := ((types A).filter (fun s => s % 25 = 18)).image sigIdx

/-- Signatures of the types outside `C` present. -/
def sigY (A : Finset ℕ) : Finset ℕ := (ncTypes A).image sigIdx

/-- Signatures of the weight-1 types of the 7 class. -/
def w7 (A : Finset ℕ) : Finset ℕ := ((wTypes A).filter (fun s => s % 25 = 7)).image sigIdx

/-- Signatures of the weight-1 types of the 18 class. -/
def w18 (A : Finset ℕ) : Finset ℕ := ((wTypes A).filter (fun s => s % 25 = 18)).image sigIdx

theorem mem_wTypes {A : Finset ℕ} {s : ℕ} :
    s ∈ wTypes A ↔ s ∈ types A ∧ InC s ∧ ∀ t ∈ types A, Glued s t := by
  unfold wTypes cTypes
  rw [Finset.mem_filter, Finset.mem_filter]
  tauto

theorem types_lt {A : Finset ℕ} {s : ℕ} (hs : s ∈ types A) : s < 900 :=
  Finset.mem_range.1 (types_subset_range A hs)

theorem wTypes_subset_types (A : Finset ℕ) : wTypes A ⊆ types A :=
  fun _ hs => (mem_wTypes.1 hs).1

/-- A weight-1 type is `relB`-related to every type present in another mod-25 class. -/
theorem relB_of_wTypes (A : Finset ℕ) {s t : ℕ} (hs : s ∈ wTypes A) (ht : t ∈ types A)
    (hne : t % 25 ≠ s % 25) : relB (sigIdx s) (sigIdx t) = true :=
  (glued_iff_relB s t (mem_wTypes.1 hs).2.1 hne).1 ((mem_wTypes.1 hs).2.2 t ht)

theorem w7_subset (A : Finset ℕ) : w7 A ⊆ sig7 A :=
  Finset.image_subset_image (Finset.filter_subset_filter _ (wTypes_subset_types A))

theorem w18_subset (A : Finset ℕ) : w18 A ⊆ sig18 A :=
  Finset.image_subset_image (Finset.filter_subset_filter _ (wTypes_subset_types A))

/-- A8.4: `G18 ⊆ R(W7)`. -/
theorem sig18_subset_Rs (A : Finset ℕ) : sig18 A ⊆ Rs (w7 A) := by
  intro j hj
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨htT, ht18⟩ := Finset.mem_filter.1 ht
  refine mem_Rs.2 ⟨sigIdx_lt t, fun i hi => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨hsW, hs7⟩ := Finset.mem_filter.1 hs
  exact relB_of_wTypes A hsW htT (by omega)

/-- A8.4: `G7 ⊆ R(W18)`. -/
theorem sig7_subset_Rs (A : Finset ℕ) : sig7 A ⊆ Rs (w18 A) := by
  intro j hj
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨htT, ht7⟩ := Finset.mem_filter.1 ht
  refine mem_Rs.2 ⟨sigIdx_lt t, fun i hi => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨hsW, hs18⟩ := Finset.mem_filter.1 hs
  exact relB_of_wTypes A hsW htT (by omega)

/-- A8.4: `Y ⊆ R(W7) ∩ R(W18)`. -/
theorem sigY_subset_Rs (A : Finset ℕ) : sigY A ⊆ Rs (w7 A) ∩ Rs (w18 A) := by
  intro j hj
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨htT, hnc⟩ := Finset.mem_filter.1 ht
  have hnc' : ¬ (t % 25 = 7 ∨ t % 25 = 18) := hnc
  refine Finset.mem_inter.2 ⟨mem_Rs.2 ⟨sigIdx_lt t, fun i hi => ?_⟩,
    mem_Rs.2 ⟨sigIdx_lt t, fun i hi => ?_⟩⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨hsW, hs7⟩ := Finset.mem_filter.1 hs
    exact relB_of_wTypes A hsW htT (by omega)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨hsW, hs18⟩ := Finset.mem_filter.1 hs
    exact relB_of_wTypes A hsW htT (by omega)

/-! ## Type counts in signature terms -/

/-- A set of `C` types below 900 is no larger than its two signature images together. -/
theorem card_le_class_images (X : Finset ℕ) (hX : ∀ s ∈ X, s < 900 ∧ InC s) :
    X.card ≤ ((X.filter (fun s => s % 25 = 7)).image sigIdx).card
      + ((X.filter (fun s => s % 25 = 18)).image sigIdx).card := by
  have hcover : X ⊆ X.filter (fun s => s % 25 = 7) ∪ X.filter (fun s => s % 25 = 18) := by
    intro s hs
    rcases (hX s hs).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, h⟩)
  have e7 : ((X.filter (fun s => s % 25 = 7)).image sigIdx).card
      = (X.filter (fun s => s % 25 = 7)).card :=
    Finset.card_image_of_injOn (sigIdx_injOn_class _ 7 (fun s hs =>
      ⟨(hX s (Finset.mem_filter.1 hs).1).1, (Finset.mem_filter.1 hs).2⟩))
  have e18 : ((X.filter (fun s => s % 25 = 18)).image sigIdx).card
      = (X.filter (fun s => s % 25 = 18)).card :=
    Finset.card_image_of_injOn (sigIdx_injOn_class _ 18 (fun s hs =>
      ⟨(hX s (Finset.mem_filter.1 hs).1).1, (Finset.mem_filter.1 hs).2⟩))
  rw [e7, e18]
  exact (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)

/-- A8.3: `|W| ≤ |W7| + |W18|`. -/
theorem wTypes_card_le (A : Finset ℕ) : (wTypes A).card ≤ (w7 A).card + (w18 A).card :=
  card_le_class_images (wTypes A)
    (fun _ hs => ⟨types_lt (wTypes_subset_types A hs), (mem_wTypes.1 hs).2.1⟩)

/-- A8.3: `|C-types| ≤ |G7| + |G18|`. -/
theorem cTypes_card_le (A : Finset ℕ) : (cTypes A).card ≤ (sig7 A).card + (sig18 A).card := by
  have h := card_le_class_images (cTypes A)
    (fun s hs => ⟨types_lt (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩)
  have h7 : (((cTypes A).filter (fun s => s % 25 = 7)).image sigIdx).card ≤ (sig7 A).card :=
    Finset.card_le_card (Finset.image_subset_image
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
  have h18 : (((cTypes A).filter (fun s => s % 25 = 18)).image sigIdx).card ≤ (sig18 A).card :=
    Finset.card_le_card (Finset.image_subset_image
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
  omega

/-- A8.3: `|non-C types| ≤ 23 |Y|`. -/
theorem ncTypes_card_le (A : Finset ℕ) : (ncTypes A).card ≤ 23 * (sigY A).card := by
  unfold sigY
  apply Finset.card_le_mul_card_image
  intro i hi
  have hi36 : i < 36 := Finset.mem_range.1 (image_sigIdx_subset _ hi)
  have hsub : (ncTypes A).filter (fun t => sigIdx t = i)
      ⊆ (Finset.range 900).filter
        (fun t => (t % 25 != 7 && t % 25 != 18 && sigIdx t == i) = true) := by
    intro t ht
    obtain ⟨htn, hti⟩ := Finset.mem_filter.1 ht
    obtain ⟨htT, hnc⟩ := Finset.mem_filter.1 htn
    have hnc' : ¬ (t % 25 = 7 ∨ t % 25 = 18) := hnc
    refine Finset.mem_filter.2 ⟨types_subset_range A htT, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨fun h => hnc' (Or.inl h), fun h => hnc' (Or.inr h)⟩, hti⟩
  have hcount := eq_of_beq
    (List.all_eq_true.1 nonC_countP_check i (List.mem_range.2 hi36))
  rw [countP_range] at hcount
  exact (Finset.card_le_card hsub).trans hcount.le

/-! ## The valid pair and the maximization -/

/-- If some element of `A` is outside the 7 class, `R(W7)` is nonempty. -/
theorem Rs_w7_nonempty (A : Finset ℕ) (h7 : ∃ a ∈ A, a % 25 ≠ 7) : (Rs (w7 A)).Nonempty := by
  obtain ⟨a, ha, hne⟩ := h7
  have htT : typeOf a ∈ types A := Finset.mem_image_of_mem typeOf ha
  have hmod : typeOf a % 25 = a % 25 := typeOf_mod a 25 (by norm_num)
  by_cases h18 : typeOf a % 25 = 18
  · exact ⟨sigIdx (typeOf a), sig18_subset_Rs A
      (Finset.mem_image_of_mem sigIdx (Finset.mem_filter.2 ⟨htT, h18⟩))⟩
  · have hnc : typeOf a ∈ ncTypes A := by
      refine Finset.mem_filter.2 ⟨htT, ?_⟩
      intro hC
      rcases hC with h | h
      · omega
      · exact h18 h
    exact ⟨sigIdx (typeOf a), (Finset.mem_inter.1
      (sigY_subset_Rs A (Finset.mem_image_of_mem sigIdx hnc))).1⟩

/-- If some element of `A` is outside the 18 class, `R(W18)` is nonempty. -/
theorem Rs_w18_nonempty (A : Finset ℕ) (h18 : ∃ a ∈ A, a % 25 ≠ 18) :
    (Rs (w18 A)).Nonempty := by
  obtain ⟨a, ha, hne⟩ := h18
  have htT : typeOf a ∈ types A := Finset.mem_image_of_mem typeOf ha
  have hmod : typeOf a % 25 = a % 25 := typeOf_mod a 25 (by norm_num)
  by_cases h7 : typeOf a % 25 = 7
  · exact ⟨sigIdx (typeOf a), sig7_subset_Rs A
      (Finset.mem_image_of_mem sigIdx (Finset.mem_filter.2 ⟨htT, h7⟩))⟩
  · have hnc : typeOf a ∈ ncTypes A := by
      refine Finset.mem_filter.2 ⟨htT, ?_⟩
      intro hC
      rcases hC with h | h
      · exact h7 h
      · omega
    exact ⟨sigIdx (typeOf a), (Finset.mem_inter.1
      (sigY_subset_Rs A (Finset.mem_image_of_mem sigIdx hnc))).2⟩

/-- A8.6: the signature counts satisfy the maximization bound (in `ℕ`). -/
theorem sig_weighted_le (A : Finset ℕ) (h7 : ∃ a ∈ A, a % 25 ≠ 7)
    (h18 : ∃ a ∈ A, a % 25 ≠ 18) :
    948241 * ((w7 A).card + (w18 A).card) + 51759 * ((sig18 A).card + (sig7 A).card)
      + 351118 * (sigY A).card ≤ 18000000 := by
  have hw7r : w7 A ⊆ Finset.range 36 := image_sigIdx_subset _
  have hw18r : w18 A ⊆ Finset.range 36 := image_sigIdx_subset _
  obtain ⟨P, hP, hPb⟩ := exists_mask (Rs (w7 A)) (Rs_subset_range _)
  obtain ⟨Q, hQ, hQb⟩ := exists_mask (Rs (w18 A)) (Rs_subset_range _)
  have hpP : bitsOf (polar P atomsR) = Rs (w7 A) := by
    rw [bitsOf_polar hP, hPb, Rs_Rs_Rs _ hw7r]
  have hpQ : bitsOf (polar Q atomsR) = Rs (w18 A) := by
    rw [bitsOf_polar hQ, hQb, Rs_Rs_Rs _ hw18r]
  -- the pair is valid
  have hsubQ : bitsOf Q ⊆ bitsOf (polar P atomsR) := by
    rw [hQb, hpP]
    exact Rs_anti ((w7_subset A).trans (sig7_subset_Rs A))
  have hand : Q &&& polar P atomsR = Q := and_eq_left_of_bitsOf_subset (closedMask_lt hQ) hsubQ
  have hP0 : polar P atomsR ≠ 0 := by
    obtain ⟨j, hj⟩ := Rs_w7_nonempty A h7
    rw [← hpP] at hj
    exact ne_zero_of_mem_bitsOf hj
  have hQ0 : polar Q atomsR ≠ 0 := by
    obtain ⟨j, hj⟩ := Rs_w18_nonempty A h18
    rw [← hpQ] at hj
    exact ne_zero_of_mem_bitsOf hj
  have hv := List.all_eq_true.1 (List.all_eq_true.1 validPairs_complete P hP) Q hQ
  have hmem : (P, Q) ∈ validPairs := by
    simpa [hand, hP0, hQ0] using hv
  have hF : F9 P Q ≤ 18000000 := by
    have hmax := List.all_eq_true.1 max_le (P, Q) hmem
    simpa using hmax
  -- the cards
  have c1 : (w7 A).card ≤ pop36 P := by
    rw [pop36_eq, hPb]
    exact Finset.card_le_card (subset_Rs_Rs hw7r)
  have c2 : (w18 A).card ≤ pop36 Q := by
    rw [pop36_eq, hQb]
    exact Finset.card_le_card (subset_Rs_Rs hw18r)
  have c3 : (sig18 A).card ≤ pop36 (polar P atomsR) := by
    rw [pop36_eq, hpP]
    exact Finset.card_le_card (sig18_subset_Rs A)
  have c4 : (sig7 A).card ≤ pop36 (polar Q atomsR) := by
    rw [pop36_eq, hpQ]
    exact Finset.card_le_card (sig7_subset_Rs A)
  have c5 : (sigY A).card ≤ pop36 (polar P atomsR &&& polar Q atomsR) := by
    rw [pop36_eq, bitsOf_and, hpP, hpQ]
    exact Finset.card_le_card (sigY_subset_Rs A)
  unfold F9 Ks Js at hF
  omega

/-- A8.7: for `A` in neither extremal class, the weighted type count is at most 18. -/
theorem weighted_le (A : Finset ℕ) (h7 : ∃ a ∈ A, a % 25 ≠ 7) (h18 : ∃ a ∈ A, a % 25 ≠ 18) :
    ((wTypes A).card : ℝ) + (Ks : ℝ) / 10 ^ 6 * ((mTypes A).card : ℝ)
      + (Js : ℝ) / 10 ^ 6 * ((ncTypes A).card : ℝ) ≤ 18 := by
  have hnat := sig_weighted_le A h7 h18
  have hnatR : (948241 : ℝ) * (((w7 A).card : ℝ) + ((w18 A).card : ℝ))
      + 51759 * (((sig18 A).card : ℝ) + ((sig7 A).card : ℝ))
      + 351118 * ((sigY A).card : ℝ) ≤ 18000000 := by
    exact_mod_cast hnat
  have hW : ((wTypes A).card : ℝ) ≤ ((w7 A).card : ℝ) + ((w18 A).card : ℝ) := by
    exact_mod_cast wTypes_card_le A
  have hC : ((cTypes A).card : ℝ) ≤ ((sig7 A).card : ℝ) + ((sig18 A).card : ℝ) := by
    exact_mod_cast cTypes_card_le A
  have hNC : ((ncTypes A).card : ℝ) ≤ 23 * ((sigY A).card : ℝ) := by
    exact_mod_cast ncTypes_card_le A
  have hWM := wTypes_card_add_mTypes_card A
  have hK : (Ks : ℝ) = 51759 := by
    unfold Ks
    norm_num
  have hJ : (Js : ℝ) = 15266 := by
    unfold Js
    norm_num
  rw [hK, hJ]
  linarith

end Erdos848
