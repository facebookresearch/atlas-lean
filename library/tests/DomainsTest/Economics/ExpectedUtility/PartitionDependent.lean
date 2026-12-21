/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ExpectedUtility.PartitionDependent
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for partition-dependent expected utility on a filtration

The algebra of a description contains `∅` and `S`, constant acts are expressible under every
description, and the act that agrees with `f` on `S`, or with `h` off `∅`, is `f`, or `h`. On a
one-point state space, the one-description filtration with expected utility of a two-prize lottery
and constant support admits a PDEU representation, so the definition can be met. On a five-state
filtration, the family ranked by expected utility under each description admits a PDEU
representation but violates the sure-thing principle, so the necessity of Axiom 6 in the source's
Theorem 1 fails on a filtration.
-/

open Set Convexity
open MathlibExt.Economics.ExpectedUtility

namespace Domains.Economics.ExpectedUtility.PartitionDependent

example {S : Type*} (π : Finpartition (univ : Set S)) : (∅ : Set S) ∈ cellAlgebra π :=
  ⟨∅, Finset.empty_subset _, by simp⟩

example {S : Type*} (π : Finpartition (univ : Set S)) : (univ : Set S) ∈ cellAlgebra π :=
  ⟨π.parts, subset_rfl, by rw [Set.sUnion_eq_biUnion]; simpa using π.sup_parts.symm⟩

/-- A constant act is expressible under every description. -/
example {S X : Type*} (π : Finpartition (univ : Set S)) (p : StdSimplex ℝ X) :
    IsDescribable π (fun _ ↦ p) := by
  intro q
  by_cases h : p = q
  · subst h
    exact ⟨π.parts, subset_rfl, by rw [Set.sUnion_eq_biUnion]; simpa using π.sup_parts.symm⟩
  · refine ⟨∅, Finset.empty_subset _, ?_⟩
    ext s
    simp [h]

example {S X : Type*} (f h : S → StdSimplex ℝ X) : actOnEvent univ f h = f := by
  unfold actOnEvent
  convert Set.piecewise_univ f h

example {S X : Type*} (f h : S → StdSimplex ℝ X) : actOnEvent ∅ f h = h := by
  unfold actOnEvent
  convert Set.piecewise_empty f h

/-- The description of the one-point state space by its single cell. -/
private def unitDescription : Finpartition (univ : Set Unit) :=
  Finpartition.indiscrete (by simp)

/-- Expected utility of a lottery over two prizes, `1` for `true` and `0` for `false`. -/
private noncomputable def boolUtility : StdSimplex ℝ Bool → ℝ :=
  expectedUtility fun b ↦ if b then 1 else 0

/-- On a one-point state space, the filtration with the single description `{S}` and horizon `0`,
with preferences ranked by expected utility of a two-prize lottery, admits a PDEU
representation. -/
example : AdmitsPDEU
    (fun _ f g ↦ describedExpectedUtility boolUtility (fun _ ↦ 1) unitDescription g ≤
      describedExpectedUtility boolUtility (fun _ ↦ 1) unitDescription f)
    (fun _ ↦ unitDescription) 0 := by
  refine ⟨boolUtility, fun _ ↦ 1, fun α h0 h1 p q ↦ expectedUtility_mix _ α h0 h1 p q,
    ⟨StdSimplex.single true, StdSimplex.single false, ?_⟩, fun t _ ↦ ⟨fun _ _ ↦ zero_le_one, ?_⟩,
    fun t _ f g _ _ ↦ Iff.rfl⟩
  · simp [boolUtility, expectedUtility_single]
  · simp [unitDescription, Finpartition.indiscrete]

/-- The one-description sequence is a filtration with horizon `0`. -/
example : IsDescriptionFiltration (fun _ ↦ unitDescription) 0 := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  exact absurd ht (by norm_cast)

section Fibres

variable {S ι : Type*} [Fintype ι]

open Classical in
/-- The partition of `S` into the fibres of a surjection onto a finite type. -/
private noncomputable def fibrePartition (c : S → ι) (hc : Function.Surjective c) :
    Finpartition (univ : Set S) where
  parts := Finset.univ.image fun i ↦ c ⁻¹' {i}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    rintro _ hA _ hB hAB
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hA hB
    obtain ⟨i, rfl⟩ := hA
    obtain ⟨j, rfl⟩ := hB
    refine Set.disjoint_left.2 fun s hs ht ↦ hAB ?_
    have hs' : c s = i := hs
    have ht' : c s = j := ht
    rw [← hs', ← ht']
  sup_parts := by
    rw [Finset.sup_image, Finset.sup_set_eq_biUnion]
    ext s
    simp
  bot_notMem := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    obtain ⟨s, hs⟩ := hc i
    have : s ∈ c ⁻¹' {i} := hs
    rw [hi] at this
    exact this

private theorem mem_parts_fibrePartition (c : S → ι) (hc : Function.Surjective c) (E : Set S) :
    E ∈ (fibrePartition c hc).parts ↔ ∃ i, c ⁻¹' {i} = E := by
  classical
  simp [fibrePartition]

omit [Fintype ι] in
private theorem fibre_injective (c : S → ι) (hc : Function.Surjective c) :
    Function.Injective fun i ↦ c ⁻¹' {i} := by
  intro i j hij
  obtain ⟨s, rfl⟩ := hc i
  have : s ∈ c ⁻¹' {j} := by
    simp only at hij
    rw [← hij]
    rfl
  exact this

/-- The algebra of a fibre partition is the set of preimages. -/
private theorem mem_cellAlgebra_fibrePartition (c : S → ι) (hc : Function.Surjective c)
    (E : Set S) : E ∈ cellAlgebra (fibrePartition c hc) ↔ ∃ A : Set ι, E = c ⁻¹' A := by
  classical
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨{i | c ⁻¹' {i} ∈ B}, ?_⟩
    ext s
    simp only [mem_sUnion, Finset.mem_coe, mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨D, hD, hs⟩
      obtain ⟨i, rfl⟩ := (mem_parts_fibrePartition c hc D).1 (hB hD)
      simp only [mem_preimage, mem_singleton_iff] at hs
      rw [hs]
      exact hD
    · intro h
      exact ⟨_, h, rfl⟩
  · rintro ⟨A, rfl⟩
    refine ⟨(Finset.univ.filter (· ∈ A)).image fun i ↦ c ⁻¹' {i}, ?_, ?_⟩
    · intro D hD
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
      exact (mem_parts_fibrePartition c hc _).2 ⟨i, rfl⟩
    · ext s
      simp

private theorem isDescribable_fibrePartition_iff {X : Type*} (c : S → ι)
    (hc : Function.Surjective c) (f : S → StdSimplex ℝ X) :
    IsDescribable (fibrePartition c hc) f ↔ ∀ p, ∃ A : Set ι, f ⁻¹' {p} = c ⁻¹' A := by
  simp only [IsDescribable, mem_cellAlgebra_fibrePartition]

private theorem isDescribable_comp {X : Type*} (c : S → ι) (hc : Function.Surjective c)
    (F : ι → StdSimplex ℝ X) : IsDescribable (fibrePartition c hc) (F ∘ c) :=
  (isDescribable_fibrePartition_iff c hc _).2 fun p ↦ ⟨F ⁻¹' {p}, rfl⟩

/-- An act is not expressible under a fibre partition if it separates two points of one fibre. -/
private theorem not_isDescribable {X : Type*} (c : S → ι) (hc : Function.Surjective c)
    (f : S → StdSimplex ℝ X) {s s' : S} (hcs : c s = c s') (hfs : f s ≠ f s') :
    ¬ IsDescribable (fibrePartition c hc) f := by
  intro h
  obtain ⟨A, hA⟩ := (isDescribable_fibrePartition_iff c hc f).1 h (f s)
  have hs : s ∈ c ⁻¹' A := hA ▸ rfl
  have hs' : s' ∈ f ⁻¹' {f s} := by
    rw [hA]
    show c s' ∈ A
    rw [← hcs]
    exact hs
  exact hfs hs'.symm

/-- Expected utility under a fibre partition of an act that factors through the fibres. -/
private theorem describedExpectedUtility_comp {X : Type*} (u : StdSimplex ℝ X → ℝ)
    (ν : Set S → ℝ) (c : S → ι) (hc : Function.Surjective c) (F : ι → StdSimplex ℝ X) :
    describedExpectedUtility u ν (fibrePartition c hc) (F ∘ c) =
      ∑ i, ν (c ⁻¹' {i}) / (∑ j, ν (c ⁻¹' {j})) * u (F i) := by
  classical
  have hparts : (fibrePartition c hc).parts = Finset.univ.image fun i ↦ c ⁻¹' {i} := rfl
  have hden : ∑ E ∈ (fibrePartition c hc).parts, ν E = ∑ j, ν (c ⁻¹' {j}) := by
    rw [hparts, Finset.sum_image fun i _ j _ hij ↦ fibre_injective c hc hij]
  let K : Set S → ℝ := fun E ↦
    if h : E.Nonempty then ν E / (∑ j, ν (c ⁻¹' {j})) * u (F (c h.some)) else 0
  have hK : ∀ i, K (c ⁻¹' {i}) = ν (c ⁻¹' {i}) / (∑ j, ν (c ⁻¹' {j})) * u (F i) := by
    intro i
    obtain ⟨s, rfl⟩ := hc i
    have hne : (c ⁻¹' {c s}).Nonempty := ⟨s, rfl⟩
    simp only [K, hne, ↓reduceDIte]
    rw [show c hne.some = c s from hne.some_mem]
  unfold describedExpectedUtility
  rw [hden]
  calc ∑ E ∈ (fibrePartition c hc).parts.attach, ν E / (∑ j, ν (c ⁻¹' {j})) *
        u ((F ∘ c) (Set.nonempty_iff_ne_empty.mpr ((fibrePartition c hc).ne_bot E.2)).some)
      = ∑ E ∈ (fibrePartition c hc).parts.attach, K E := by
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        simp only [K, Set.nonempty_iff_ne_empty.mpr ((fibrePartition c hc).ne_bot E.2),
          ↓reduceDIte, Function.comp]
    _ = ∑ E ∈ (fibrePartition c hc).parts, K E := Finset.sum_attach _ K
    _ = ∑ i, K (c ⁻¹' {i}) := by
        rw [hparts, Finset.sum_image fun i _ j _ hij ↦ fibre_injective c hc hij]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ hK i

/-- A coarser fibre partition has a smaller algebra. -/
private theorem cellAlgebra_subset_of_factor {κ : Type*} [Fintype κ] (c : S → ι)
    (hc : Function.Surjective c) (c' : S → κ) (hc' : Function.Surjective c') (d : κ → ι)
    (hcd : c = d ∘ c') :
    cellAlgebra (fibrePartition c hc) ⊆ cellAlgebra (fibrePartition c' hc') := by
  intro E hE
  obtain ⟨A, rfl⟩ := (mem_cellAlgebra_fibrePartition c hc E).1 hE
  exact (mem_cellAlgebra_fibrePartition c' hc' _).2 ⟨d ⁻¹' A, by rw [hcd]; rfl⟩

/-- A fibre of `c'` that separates two points of one fibre of `c` is not in the algebra of `c`. -/
private theorem fibre_not_mem_cellAlgebra {κ : Type*} (c : S → ι) (hc : Function.Surjective c)
    (c' : S → κ) {s s' : S} (hcs : c s = c s') (hcs' : c' s ≠ c' s') :
    c' ⁻¹' {c' s} ∉ cellAlgebra (fibrePartition c hc) := by
  intro h
  obtain ⟨A, hA⟩ := (mem_cellAlgebra_fibrePartition c hc _).1 h
  have hs : s ∈ c ⁻¹' A := hA ▸ rfl
  have hs' : s' ∈ c' ⁻¹' {c' s} := by
    rw [hA]
    show c s' ∈ A
    rw [← hcs]
    exact hs
  exact hcs' hs'.symm

end Fibres

section Counterexample

/-- The lottery over `Bool` with weight `a` on `true`, for `a ∈ [0, 1]`. -/
private noncomputable def lot (a : ℝ) : StdSimplex ℝ Bool :=
  if h : 0 ≤ a ∧ a ≤ 1 then mix a h.1 h.2 (StdSimplex.single true) (StdSimplex.single false)
  else StdSimplex.single false

private theorem boolUtility_lot (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    boolUtility (lot a) = a := by
  simp [boolUtility, lot, h0, h1, expectedUtility_mix, expectedUtility_single]

private def c₀ : Fin 5 → Fin 1 := fun _ ↦ 0
private def c₁ : Fin 5 → Fin 3 := ![0, 0, 1, 2, 2]

private theorem c₀_surjective : Function.Surjective c₀ := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
private theorem c₁_surjective : Function.Surjective c₁ := by decide

/-- The filtration `{S} < {{0, 1}, {2}, {3, 4}} < {{0}, …, {4}}` of `Fin 5`. -/
private noncomputable def ceFiltration : ℕ → Finpartition (univ : Set (Fin 5))
  | 0 => fibrePartition c₀ c₀_surjective
  | 1 => fibrePartition c₁ c₁_surjective
  | _ => fibrePartition id Function.surjective_id

/-- Preferences ranked by expected utility under each description, with constant support. -/
private noncomputable def ceR (t : ℕ) (a b : Fin 5 → StdSimplex ℝ Bool) : Prop :=
  describedExpectedUtility boolUtility (fun _ ↦ 1) (ceFiltration t) b ≤
    describedExpectedUtility boolUtility (fun _ ↦ 1) (ceFiltration t) a

private noncomputable def ceF : Fin 5 → StdSimplex ℝ Bool :=
  fun s ↦ lot (![3/10, 3/10, 6/10, 6/10, 6/10] s)
private noncomputable def ceG : Fin 5 → StdSimplex ℝ Bool :=
  fun s ↦ lot (![5/10, 5/10, 3/10, 3/10, 3/10] s)
private noncomputable def ceH : Fin 5 → StdSimplex ℝ Bool := fun _ ↦ lot (9/10)
private noncomputable def ceH' : Fin 5 → StdSimplex ℝ Bool :=
  fun s ↦ lot (![9/10, 9/10, 9/10, 9/10, 1/10] s)
private def ceE : Set (Fin 5) := {0, 1, 2}

private theorem ce_fh : actOnEvent ceE ceF ceH = (fun i ↦ lot (![3/10, 6/10, 9/10] i)) ∘ c₁ := by
  funext s
  fin_cases s <;> simp [actOnEvent, Set.piecewise, ceE, ceF, ceH, c₁]

private theorem ce_gh : actOnEvent ceE ceG ceH = (fun i ↦ lot (![5/10, 3/10, 9/10] i)) ∘ c₁ := by
  funext s
  fin_cases s <;> simp [actOnEvent, Set.piecewise, ceE, ceG, ceH, c₁]

private theorem ce_fh' : actOnEvent ceE ceF ceH' =
    (fun i ↦ lot (![3/10, 3/10, 6/10, 9/10, 1/10] i)) ∘ id := by
  funext s
  fin_cases s <;> simp [actOnEvent, Set.piecewise, ceE, ceF, ceH']

private theorem ce_gh' : actOnEvent ceE ceG ceH' =
    (fun i ↦ lot (![5/10, 5/10, 3/10, 9/10, 1/10] i)) ∘ id := by
  funext s
  fin_cases s <;> simp [actOnEvent, Set.piecewise, ceE, ceG, ceH']

private theorem lot_ne {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a ≠ b) : lot a ≠ lot b := fun h ↦
  hab (by rw [← boolUtility_lot a ha0 ha1, ← boolUtility_lot b hb0 hb1, h])

private theorem ce_pref_h : filtrationPref ceR ceFiltration 2
    (actOnEvent ceE ceF ceH) (actOnEvent ceE ceG ceH) := by
  rw [ce_fh, ce_gh]
  refine ⟨1, ⟨by exact_mod_cast (show (1 : ℕ) ≤ 2 by norm_num),
    isDescribable_comp c₁ c₁_surjective _, isDescribable_comp c₁ c₁_surjective _,
    fun s hs ↦ ?_⟩, ?_⟩
  · obtain rfl : s = 0 := by omega
    rintro ⟨hf, -⟩
    refine not_isDescribable c₀ c₀_surjective _ (s := 0) (s' := 2) rfl ?_ hf
    simp only [Function.comp, c₁]
    exact lot_ne (a := 3/10) (b := 6/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · show describedExpectedUtility _ _ (fibrePartition c₁ c₁_surjective) _ ≤
      describedExpectedUtility _ _ (fibrePartition c₁ c₁_surjective) _
    rw [describedExpectedUtility_comp, describedExpectedUtility_comp]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp (disch := norm_num) only [boolUtility_lot]
    norm_num

private theorem ce_not_pref_h' : ¬ filtrationPref ceR ceFiltration 2
    (actOnEvent ceE ceF ceH') (actOnEvent ceE ceG ceH') := by
  rw [ce_fh', ce_gh']
  rintro ⟨t, ⟨ht, hf, -, -⟩, hR⟩
  have ht2 : t ≤ 2 := by exact_mod_cast ht
  have h34 : lot (![3/10, 3/10, 6/10, 9/10, 1/10] 3) ≠
      lot (![3/10, 3/10, 6/10, 9/10, 1/10] 4) := by
    simp only [Matrix.cons_val]
    exact lot_ne (a := 9/10) (b := 1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  interval_cases t
  · exact not_isDescribable c₀ c₀_surjective _ (s := 3) (s' := 4) rfl h34 hf
  · exact not_isDescribable c₁ c₁_surjective _ (s := 3) (s' := 4) rfl h34 hf
  · change describedExpectedUtility _ _ (fibrePartition id Function.surjective_id) _ ≤
      describedExpectedUtility _ _ (fibrePartition id Function.surjective_id) _ at hR
    rw [describedExpectedUtility_comp, describedExpectedUtility_comp] at hR
    simp only [Fin.sum_univ_five, Matrix.cons_val] at hR
    simp (disch := norm_num) only [boolUtility_lot] at hR
    norm_num at hR

/-- The sure-thing principle fails for the expected-utility family on the filtration. -/
private theorem ce_not_sureThing : ¬ SatisfiesSureThingPrinciple ceR ceFiltration 2 := by
  intro hS
  have hE : ceE ∈ cellAlgebra (ceFiltration 1) := by
    refine (mem_cellAlgebra_fibrePartition c₁ c₁_surjective _).2 ⟨{0, 1}, ?_⟩
    ext s
    fin_cases s <;> simp [ceE, c₁]
  have hk : ∀ k ∈ ({ceF, ceG, ceH, ceH'} : Set (Fin 5 → StdSimplex ℝ Bool)),
      ∃ t : ℕ, (t : ℕ∞) ≤ 2 ∧ IsDescribable (ceFiltration t) k := fun k _ ↦
    ⟨2, le_rfl, isDescribable_comp id Function.surjective_id k⟩
  exact ce_not_pref_h' ((hS ceE ⟨1, by exact_mod_cast (show (1 : ℕ) ≤ 2 by norm_num), hE⟩
    ceF ceG ceH ceH' hk).1 ce_pref_h)

/-- The expected-utility family on the filtration admits a PDEU representation. -/
private theorem ce_admitsPDEU : AdmitsPDEU ceR ceFiltration 2 := by
  refine ⟨boolUtility, fun _ ↦ 1, fun α h0 h1 p q ↦ expectedUtility_mix _ α h0 h1 p q,
    ⟨StdSimplex.single true, StdSimplex.single false, ?_⟩, fun t _ ↦ ⟨fun _ _ ↦ zero_le_one, ?_⟩,
    fun t _ f g _ _ ↦ Iff.rfl⟩
  · simp [boolUtility, expectedUtility_single]
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_pos, Finset.card_pos]
    exact (ceFiltration t).parts_nonempty (Set.univ_nonempty.ne_empty)

/-- The three descriptions form a filtration with horizon `2`. -/
private theorem ce_isDescriptionFiltration : IsDescriptionFiltration ceFiltration 2 := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · ext E
    rw [Finset.mem_singleton]
    change E ∈ (fibrePartition c₀ c₀_surjective).parts ↔ _
    rw [mem_parts_fibrePartition]
    constructor
    · rintro ⟨i, rfl⟩
      ext s
      simp [c₀, Subsingleton.elim i 0]
    · rintro rfl
      exact ⟨0, by ext s; simp [c₀]⟩
  · have ht1 : t ≤ 1 := by
      have : t + 1 ≤ 2 := by exact_mod_cast ht
      omega
    interval_cases t
    · refine ssubset_iff_subset_not_subset.2 ⟨cellAlgebra_subset_of_factor c₀ c₀_surjective c₁
        c₁_surjective (fun _ ↦ 0) rfl, fun h ↦ ?_⟩
      have hmem : c₁ ⁻¹' {c₁ 0} ∈ cellAlgebra (ceFiltration 1) :=
        (mem_cellAlgebra_fibrePartition c₁ c₁_surjective _).2 ⟨{c₁ 0}, rfl⟩
      exact fibre_not_mem_cellAlgebra c₀ c₀_surjective c₁ (s := 0) (s' := 2) rfl (by decide)
        (h hmem)
    · refine ssubset_iff_subset_not_subset.2 ⟨cellAlgebra_subset_of_factor c₁ c₁_surjective id
        Function.surjective_id c₁ rfl, fun h ↦ ?_⟩
      have hmem : id ⁻¹' {id (0 : Fin 5)} ∈ cellAlgebra (ceFiltration 2) :=
        (mem_cellAlgebra_fibrePartition id Function.surjective_id _).2 ⟨{0}, rfl⟩
      exact fibre_not_mem_cellAlgebra c₁ c₁_surjective id (s := 0) (s' := 1) rfl (by decide)
        (h hmem)

/-- On the filtration `{S} < {{0, 1}, {2}, {3, 4}} < {{0}, …, {4}}` of five states, with prizes
`Bool`, utility the weight on `true` and support `1` on every cell, the family ranked by expected
utility under each description admits a PDEU representation but violates the sure-thing principle:
`(f on E, h on Eᶜ) ≿ (g on E, h on Eᶜ)` under the middle description, while
`(f on E, h' on Eᶜ) ≺ (g on E, h' on Eᶜ)` under the finest, for `E = {0, 1, 2}`. So the necessity of
Axiom 6 in the source's Theorem 1 fails on a filtration. -/
example : IsDescriptionFiltration ceFiltration 2 ∧ AdmitsPDEU ceR ceFiltration 2 ∧
    ¬ SatisfiesSureThingPrinciple ceR ceFiltration 2 :=
  ⟨ce_isDescriptionFiltration, ce_admitsPDEU, ce_not_sureThing⟩

end Counterexample

end Domains.Economics.ExpectedUtility.PartitionDependent
