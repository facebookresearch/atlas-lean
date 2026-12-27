/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.RecursiveIndependence
public import Mathlib.Probability.Kernel.CondDistrib
import MathlibExt.Probability.Statistics.RecursiveIndependenceMarginal

/-!
# Conditional laws of PCWT laws

The conditional clause of Theorem 5 of Peña, Nilsson, Björkegren and Tegnér, for positive finite
tables. Let `μ` be a probability law on the product of finitely many finite nonempty standard Borel
spaces that is PCWT with respect to counting measure on each coordinate: every joint cell has
positive mass, and `μ` satisfies composition and weak transitivity. Let `T` be a block of
coordinates. Every assignment of `T` then has positive mass, so at every assignment, not only at
almost every one, the conditional law of the coordinates off `T` given those on `T` is the
law of the coordinates off `T` under the normalized restriction of `μ` to that assignment. If
these conditional laws have the same block independencies of pairwise disjoint blocks at all
assignments of `T`, each of them is PCWT with respect to counting measure.

## Main results

* `forall_blockCI_condDistrib_iff`: for a probability law on such a product in which every cell
  has positive mass, and pairwise disjoint blocks `A`, `B` and `C` off `T`, the blocks `A` and `B`
  are block-independent given `C` under the conditional law at every assignment of `T` exactly
  when their images among all coordinates are block-independent given the image of `C` together
  with `T` under the joint law.
* `isPCWT_conditional_of_invariant`: the conditional clause above, for a law that is PCWT with
  respect to counting measure on each coordinate.

## Implementation notes

On finitely many finite nonempty standard Borel coordinate spaces, block independence of pairwise
disjoint blocks is the cross-multiplied product rule on cylinder sets. It is derived from
Mathlib's description of conditional independence by conditional distributions
(`condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib`) and from the value of a
conditional distribution at a point of positive mass (`condDistrib_apply_of_ne_zero`). Positivity
with respect to counting measure is read through `isPCWT_count_iff`.

Reference: J. M. Peña, R. Nilsson, J. Björkegren and J. Tegnér, *Identifying the relevant nodes
without learning the model*, Proceedings of the Twenty-Second Conference on Uncertainty in
Artificial Intelligence (UAI 2006), numbering of arXiv:1206.6847v1 (the version read): Section 4,
p. 5, Theorem 5, second claim, and its proof. The positivity of the conditional laws is derived
here.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

open MeasureTheory ProbabilityTheory

section Cells

-- For a finite measure and finitely valued measurable maps with measurable singletons,
-- independence is the product rule on cells.
private lemma indepFun_iff_cells {Ω α β : Type*} {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
    [MeasurableSingletonClass α] [Finite α] {mβ : MeasurableSpace β} [MeasurableSingletonClass β]
    [Finite β] {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) :
    X ⟂ᵢ[ν] Y ↔ ∀ x y, ν (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = ν (X ⁻¹' {x}) * ν (Y ⁻¹' {y}) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.ext_iff_singleton, Prod.forall]
  refine forall₂_congr fun x y => ?_
  rw [← Set.singleton_prod_singleton, Measure.map_apply (hX.prodMk hY)
      ((measurableSet_singleton x).prod (measurableSet_singleton y)), Set.mk_preimage_prod,
    Measure.prod_prod, Measure.map_apply hX (measurableSet_singleton x),
    Measure.map_apply hY (measurableSet_singleton y)]

-- For a finite measure on a standard Borel space, measurable maps `X` and `Y` into finite
-- nonempty standard Borel spaces, and a measurable map `Z` into a finite space with measurable
-- singletons, conditional independence of `X` and `Y` given `Z` is the cross-multiplied product
-- rule on cells.
private lemma condIndepFun_iff_cells {Ω α β γ : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {mα : MeasurableSpace α} [StandardBorelSpace α] [Nonempty α] [Finite α]
    {mβ : MeasurableSpace β} [StandardBorelSpace β] [Nonempty β] [Finite β]
    {mγ : MeasurableSpace γ} [MeasurableSingletonClass γ] [Finite γ] {ν : Measure Ω}
    [IsFiniteMeasure ν] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z) :
    X ⟂ᵢ[Z, hZ; ν] Y ↔ ∀ z x y, ν (Z ⁻¹' {z} ∩ X ⁻¹' {x} ∩ Y ⁻¹' {y}) * ν (Z ⁻¹' {z}) =
      ν (Z ⁻¹' {z} ∩ X ⁻¹' {x}) * ν (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) := by
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hY hZ,
    Measure.ext_iff_singleton, Prod.forall]
  refine forall_congr' fun z => ?_
  rw [Prod.forall]
  refine forall₂_congr fun x y => ?_
  have hzxy : ({(z, x, y)} : Set (γ × α × β)) = {z} ×ˢ ({x} ×ˢ {y}) := by
    simp [Set.singleton_prod_singleton]
  have hm : ν.map Z {z} = ν (Z ⁻¹' {z}) := Measure.map_apply hZ (measurableSet_singleton z)
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single z, Measure.map_apply (hZ.prodMk (hX.prodMk hY)) (measurableSet_singleton _),
    hzxy, Set.mk_preimage_prod, Set.mk_preimage_prod, ← Set.inter_assoc]
  rotate_left
  · intro w hw
    rw [hzxy, smul_apply, Kernel.prod_apply_prod, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton z),
      Set.indicator_of_notMem (by simpa using hw), zero_mul, smul_zero]
  simp only [smul_apply, smul_eq_mul, Kernel.prod_apply_prod, Kernel.id_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton z), one_mul, hm]
  by_cases h0 : ν (Z ⁻¹' {z}) = 0
  · have hx : ν (Z ⁻¹' {z} ∩ X ⁻¹' {x}) = 0 := measure_mono_null Set.inter_subset_left h0
    have hxy : ν (Z ⁻¹' {z} ∩ X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
      measure_mono_null Set.inter_subset_left hx
    simp [h0, hx, hxy]
  · rw [condDistrib_apply_of_ne_zero hZ hX z (hm ▸ h0), condDistrib_apply_of_ne_zero hZ hY z
      (hm ▸ h0), hm, Measure.map_apply (hZ.prodMk hX)
        ((measurableSet_singleton z).prod (measurableSet_singleton x)),
      Measure.map_apply (hZ.prodMk hY)
        ((measurableSet_singleton z).prod (measurableSet_singleton y)),
      Set.mk_preimage_prod, Set.mk_preimage_prod]
    have htop : ν (Z ⁻¹' {z}) ≠ ⊤ := measure_ne_top _ _
    set m := ν (Z ⁻¹' {z})
    set a := ν (Z ⁻¹' {z} ∩ X ⁻¹' {x})
    set b := ν (Z ⁻¹' {z} ∩ Y ⁻¹' {y})
    have e : m * (m⁻¹ * a * (m⁻¹ * b)) = a * b * m⁻¹ := by
      calc m * (m⁻¹ * a * (m⁻¹ * b)) = (m * m⁻¹) * (a * b * m⁻¹) := by ring
        _ = a * b * m⁻¹ := by rw [ENNReal.mul_inv_cancel h0 htop, one_mul]
    rw [e, ← div_eq_mul_inv, ENNReal.eq_div_iff h0 htop, mul_comm m]

end Cells

section Cylinders

variable {W : Type*} {F : W → Type*}

-- The points that agree with `x` on the block `S`.
private def cyl (S : Finset W) (x : ∀ i, F i) : Set (∀ i, F i) := {y | ∀ i ∈ S, y i = x i}

private lemma restrict_preimage_singleton (S : Finset W) (x : ∀ i, F i) :
    S.restrict ⁻¹' {S.restrict x} = cyl S x := by
  ext y
  simp [cyl, funext_iff, Finset.restrict]

private lemma cyl_empty (x : ∀ i, F i) : cyl (∅ : Finset W) x = Set.univ := by
  ext y
  simp [cyl]

private lemma cyl_union [DecidableEq W] (S T : Finset W) (x : ∀ i, F i) :
    cyl (S ∪ T) x = cyl S x ∩ cyl T x := by
  ext y
  simp only [cyl, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

-- A point with prescribed values on three pairwise disjoint blocks, and `x₀` elsewhere.
private def merge3 [DecidableEq W] (S A B : Finset W) (s : ∀ i : S, F i) (a : ∀ i : A, F i)
    (b : ∀ i : B, F i) (x₀ : ∀ i, F i) : ∀ i, F i :=
  fun i => if hs : i ∈ S then s ⟨i, hs⟩ else if ha : i ∈ A then a ⟨i, ha⟩ else
    if hb : i ∈ B then b ⟨i, hb⟩ else x₀ i

-- Over pairwise disjoint blocks, a statement about every triple of block values is a statement
-- about every point, when every coordinate space is nonempty.
private lemma forall_triple_iff {S A B : Finset W} [∀ i, Nonempty (F i)] (hSA : Disjoint S A)
    (hSB : Disjoint S B) (hAB : Disjoint A B)
    (P : (∀ i : S, F i) → (∀ i : A, F i) → (∀ i : B, F i) → Prop) :
    (∀ s a b, P s a b) ↔ ∀ x, P (S.restrict x) (A.restrict x) (B.restrict x) := by
  classical
  refine ⟨fun h x => h _ _ _, fun h s a b => ?_⟩
  obtain ⟨x₀⟩ : Nonempty (∀ i, F i) := inferInstance
  have hs : S.restrict (merge3 S A B s a b x₀) = s := by
    funext i
    simp [merge3, Finset.restrict, i.2]
  have ha : A.restrict (merge3 S A B s a b x₀) = a := by
    funext i
    simp [merge3, Finset.restrict, i.2, Finset.disjoint_left.1 hSA.symm i.2]
  have hb : B.restrict (merge3 S A B s a b x₀) = b := by
    funext i
    simp [merge3, Finset.restrict, i.2, Finset.disjoint_left.1 hSB.symm i.2,
      Finset.disjoint_left.1 hAB.symm i.2]
  simpa [hs, ha, hb] using h (merge3 S A B s a b x₀)

end Cylinders

section BlockCells

variable {W : Type*} [Fintype W] [DecidableEq W] {F : W → Type*} [∀ i, MeasurableSpace (F i)]
  [∀ i, StandardBorelSpace (F i)] [∀ i, Finite (F i)] [∀ i, Nonempty (F i)]

-- On finitely many finite nonempty standard Borel coordinate spaces, block independence of
-- pairwise disjoint blocks `A` and `B` given `S` is the cross-multiplied product rule on the
-- cylinders of every point.
private lemma blockCI_iff_cyl (ν : Measure (∀ i, F i)) [IsProbabilityMeasure ν] {A B S : Finset W}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S) :
    BlockCI ν A B S ↔ ∀ x, ν (cyl S x ∩ cyl A x ∩ cyl B x) * ν (cyl S x) =
      ν (cyl S x ∩ cyl A x) * ν (cyl S x ∩ cyl B x) := by
  unfold BlockCI
  by_cases hS : S = ∅
  · subst hS
    rw [ite_eq_left rfl, indepFun_iff_cells A.measurable_restrict B.measurable_restrict]
    simp only [cyl_empty, Set.univ_inter, measure_univ, mul_one]
    have key := forall_triple_iff (S := (∅ : Finset W)) (F := F) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) hAB
      (fun _ a b => ν (A.restrict ⁻¹' {a} ∩ B.restrict ⁻¹' {b}) =
        ν (A.restrict ⁻¹' {a}) * ν (B.restrict ⁻¹' {b}))
    simp only [restrict_preimage_singleton] at key
    rw [← key]
    exact ⟨fun h _ a b => h a b,
      fun h a b => h (fun i => absurd i.2 (Finset.notMem_empty _)) a b⟩
  · rw [ite_eq_right hS, condIndepFun_iff_cells A.measurable_restrict B.measurable_restrict
      S.measurable_restrict]
    have key := forall_triple_iff hAS.symm hBS.symm hAB
      (fun s a b => ν (S.restrict ⁻¹' {s} ∩ A.restrict ⁻¹' {a} ∩ B.restrict ⁻¹' {b}) *
        ν (S.restrict ⁻¹' {s}) = ν (S.restrict ⁻¹' {s} ∩ A.restrict ⁻¹' {a}) *
          ν (S.restrict ⁻¹' {s} ∩ B.restrict ⁻¹' {b}))
    simp only [restrict_preimage_singleton] at key
    exact key

end BlockCells

section Glue

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}

-- The point with values `t` on `T` and `z` off `T`.
private def glue (T : Finset V) (t : ∀ i : T, E i) (z : ∀ i : (Tᶜ : Finset V), E i) :
    ∀ i, E i :=
  fun i => if h : i ∈ T then t ⟨i, h⟩ else z ⟨i, Finset.mem_compl.2 h⟩

private lemma restrict_glue (T : Finset V) (t : ∀ i : T, E i) (z : ∀ i : (Tᶜ : Finset V), E i) :
    T.restrict (glue T t z) = t := by
  funext i
  simp [glue, Finset.restrict, i.2]

private lemma restrict_compl_glue (T : Finset V) (t : ∀ i : T, E i)
    (z : ∀ i : (Tᶜ : Finset V), E i) : Tᶜ.restrict (glue T t z) = z := by
  funext i
  simp [glue, Finset.restrict, Finset.mem_compl.1 i.2]

private lemma glue_restrict (T : Finset V) (x : ∀ i, E i) :
    glue T (T.restrict x) (Tᶜ.restrict x) = x := by
  funext i
  by_cases h : i ∈ T <;> simp [glue, Finset.restrict, h]

private lemma preimage_restrict_singleton (T : Finset V) (t : ∀ i : T, E i)
    (z : ∀ i : (Tᶜ : Finset V), E i) : T.restrict ⁻¹' {t} = cyl T (glue T t z) := by
  have h := restrict_preimage_singleton T (glue T t z)
  rwa [restrict_glue] at h

private lemma preimage_cyl (T : Finset V) (A : Finset (Tᶜ : Finset V)) (t : ∀ i : T, E i)
    (z : ∀ i : (Tᶜ : Finset V), E i) :
    Tᶜ.restrict ⁻¹' cyl A z = cyl (A.map (.subtype (· ∈ Tᶜ))) (glue T t z) := by
  ext y
  simp only [cyl, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_map,
    Function.Embedding.coe_subtype, forall_exists_index, and_imp]
  constructor
  · rintro h _ j hj rfl
    have hj' : j.1 ∉ T := Finset.mem_compl.1 j.2
    simpa [glue, Finset.restrict, hj'] using h j hj
  · intro h j hj
    have hj' : j.1 ∉ T := Finset.mem_compl.1 j.2
    simpa [glue, Finset.restrict, hj'] using h j.1 j hj rfl

end Glue

-- Every assignment of a block `T` has positive mass when every cell does.
private lemma measure_restrict_preimage_ne_zero {V : Type*} {E : V → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, Nonempty (E i)] (μ : Measure (∀ i, E i))
    (hpos : ∀ x, μ {x} ≠ 0) (T : Finset V) (t : ∀ i : T, E i) : μ (T.restrict ⁻¹' {t}) ≠ 0 := by
  classical
  obtain ⟨x₀⟩ : Nonempty (∀ i, E i) := inferInstance
  let x : ∀ i, E i := fun i => if h : i ∈ T then t ⟨i, h⟩ else x₀ i
  refine fun h0 => hpos x (measure_mono_null (fun y hy => ?_) h0)
  rw [Set.mem_singleton_iff.1 hy]
  funext i
  simp [x, Finset.restrict, i.2]

section ConditionalLaws

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, Nonempty (E i)]
  [∀ i, StandardBorelSpace (E i)] [∀ i, Finite (E i)]

-- On finitely many finite nonempty standard Borel coordinate spaces, when every cell has positive
-- mass, the conditional law of the coordinates off `T` given those on `T` is, at every assignment
-- `t` and not only at almost every one, the law of the coordinates off `T` under the normalized
-- restriction of `μ` to `{T = t}`.
private lemma condDistrib_apply_eq (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (hpos : ∀ x, μ {x} ≠ 0) (T : Finset V) (t : ∀ i : T, E i)
    (s : Set (∀ i : (Tᶜ : Finset V), E i)) :
    condDistrib (Tᶜ.restrict (π := E)) T.restrict μ t s =
      (μ (T.restrict ⁻¹' {t}))⁻¹ * μ (T.restrict ⁻¹' {t} ∩ Tᶜ.restrict ⁻¹' s) := by
  have hT : Measurable (T.restrict (π := E)) := T.measurable_restrict
  have hK : Measurable ((Tᶜ : Finset V).restrict (π := E)) := Tᶜ.measurable_restrict
  have ht := measure_restrict_preimage_ne_zero μ hpos T t
  rw [condDistrib_apply_of_ne_zero hT hK t
      (by rwa [Measure.map_apply hT (measurableSet_singleton t)]) s,
    Measure.map_apply hT (measurableSet_singleton t), Measure.map_apply (hT.prodMk hK)
      ((measurableSet_singleton t).prod (Set.toFinite s).measurableSet), Set.mk_preimage_prod]

-- The images among all coordinates of blocks off `T` are disjoint from `T`.
private lemma disjoint_map_compl (T : Finset V) (A : Finset (Tᶜ : Finset V)) :
    Disjoint (A.map (.subtype (· ∈ Tᶜ))) T := by
  refine Finset.disjoint_left.2 fun i hi => ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
  exact Finset.mem_compl.1 j.2

/-- **Block independence in the conditional laws given a block of coordinates.** Let `μ` be a
probability law on the product of finitely many finite nonempty standard Borel spaces `E i` in which
every cell has positive mass, and `T` a block of coordinates. For pairwise disjoint blocks `A`, `B`
and `C` of the complement of `T`, the conditional law of the coordinates off `T` given those on `T`
makes `A` and `B` independent given `C` (block independence `BlockCI`, which is independence
outright when `C` is empty) at every assignment of `T` exactly when `μ` makes the images of `A`
and `B` among all coordinates independent given the image of `C` together with `T`. Peña et al.
state, for a law whose conditional laws given the values `w` of a set `W` of variables all have the
same independencies, that for every `w` and all mutually disjoint sets `X`, `Y` and `Z` of the
other variables, `X` and `Y` are independent given `Z` in the conditional law given `W = w` iff
they are independent given `Z ∪ W` in the law. This form, for all assignments at once, needs no
such assumption.

Source: J. M. Peña, R. Nilsson, J. Björkegren and J. Tegnér, *Identifying the relevant nodes
without learning the model*, Proceedings of the Twenty-Second Conference on Uncertainty in
Artificial Intelligence (UAI 2006), numbering of arXiv:1206.6847v1 (the version read): Section 4,
p. 5, proof of Theorem 5, its second part. -/
theorem forall_blockCI_condDistrib_iff (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (hpos : ∀ x, μ {x} ≠ 0) (T : Finset V) {A B C : Finset (Tᶜ : Finset V)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (∀ t, BlockCI (condDistrib (Tᶜ.restrict (π := E)) T.restrict μ t) A B C) ↔
      BlockCI μ (A.map (.subtype (· ∈ Tᶜ))) (B.map (.subtype (· ∈ Tᶜ)))
        (C.map (.subtype (· ∈ Tᶜ)) ∪ T) := by
  rw [blockCI_iff_cyl μ (Finset.disjoint_map _ |>.2 hAB)
    (Finset.disjoint_union_right.2 ⟨Finset.disjoint_map _ |>.2 hAC, disjoint_map_compl T A⟩)
    (Finset.disjoint_union_right.2 ⟨Finset.disjoint_map _ |>.2 hBC, disjoint_map_compl T B⟩)]
  simp only [blockCI_iff_cyl _ hAB hAC hBC]
  have key : ∀ t z,
      (condDistrib (Tᶜ.restrict (π := E)) T.restrict μ t (cyl C z ∩ cyl A z ∩ cyl B z) *
          condDistrib (Tᶜ.restrict (π := E)) T.restrict μ t (cyl C z) =
        condDistrib (Tᶜ.restrict (π := E)) T.restrict μ t (cyl C z ∩ cyl A z) *
          condDistrib (Tᶜ.restrict (π := E)) T.restrict μ t (cyl C z ∩ cyl B z)) ↔
      (μ (cyl (C.map (.subtype (· ∈ Tᶜ)) ∪ T) (glue T t z) ∩
          cyl (A.map (.subtype (· ∈ Tᶜ))) (glue T t z) ∩
            cyl (B.map (.subtype (· ∈ Tᶜ))) (glue T t z)) *
          μ (cyl (C.map (.subtype (· ∈ Tᶜ)) ∪ T) (glue T t z)) =
        μ (cyl (C.map (.subtype (· ∈ Tᶜ)) ∪ T) (glue T t z) ∩
          cyl (A.map (.subtype (· ∈ Tᶜ))) (glue T t z)) *
          μ (cyl (C.map (.subtype (· ∈ Tᶜ)) ∪ T) (glue T t z) ∩
            cyl (B.map (.subtype (· ∈ Tᶜ))) (glue T t z))) := by
    intro t z
    have hm0 := measure_restrict_preimage_ne_zero μ hpos T t
    rw [preimage_restrict_singleton T t z] at hm0
    have hmt : μ (cyl T (glue T t z)) ≠ ⊤ := measure_ne_top _ _
    simp only [condDistrib_apply_eq μ hpos T t, Set.preimage_inter, preimage_cyl T _ t z,
      preimage_restrict_singleton T t z, cyl_union]
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (μ _), ENNReal.mul_right_inj
      (mul_ne_zero (ENNReal.inv_ne_zero.2 hmt) (ENNReal.inv_ne_zero.2 hmt))
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm0) (ENNReal.inv_ne_top.2 hm0))]
    simp only [Set.inter_comm, Set.inter_left_comm]
  refine ⟨fun h x => ?_, fun h t z => (key t z).2 (h _)⟩
  have hx := (key (T.restrict x) (Tᶜ.restrict x)).1 (h _ _)
  rwa [glue_restrict] at hx

-- On finitely many finite nonempty standard Borel coordinate spaces, when every cell has positive
-- mass and block independence of pairwise disjoint blocks in the conditional laws given `T` does
-- not depend on the assignment of `T`, composition and weak transitivity pass from `μ` to each of
-- these conditional laws.
private lemma isCWT_condDistrib (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (hpos : ∀ x, μ {x} ≠ 0) (h : IsCWT μ) (T : Finset V)
    (hinv : ∀ t u : (∀ i : T, E i), ∀ A B C : Finset (Tᶜ : Finset V), Disjoint A B →
      Disjoint A C → Disjoint B C →
      (BlockCI (condDistrib (Tᶜ.restrict (π := E)) T.restrict μ t) A B C ↔
        BlockCI (condDistrib (Tᶜ.restrict (π := E)) T.restrict μ u) A B C))
    (t : ∀ i : T, E i) : IsCWT (condDistrib (Tᶜ.restrict (π := E)) T.restrict μ t) where
  composition A B D C hAB hAD hAC hBD hBC hDC h₁ h₂ := by
    have h₁' := (forall_blockCI_condDistrib_iff μ hpos T hAB hAC hBC).1
      fun u => (hinv t u A B C hAB hAC hBC).1 h₁
    have h₂' := (forall_blockCI_condDistrib_iff μ hpos T hAD hAC hDC).1
      fun u => (hinv t u A D C hAD hAC hDC).1 h₂
    have h₃ := h.composition _ _ _ _ (Finset.disjoint_map _ |>.2 hAB)
      (Finset.disjoint_map _ |>.2 hAD)
      (Finset.disjoint_union_right.2 ⟨Finset.disjoint_map _ |>.2 hAC, disjoint_map_compl T A⟩)
      (Finset.disjoint_map _ |>.2 hBD)
      (Finset.disjoint_union_right.2 ⟨Finset.disjoint_map _ |>.2 hBC, disjoint_map_compl T B⟩)
      (Finset.disjoint_union_right.2 ⟨Finset.disjoint_map _ |>.2 hDC, disjoint_map_compl T D⟩)
      h₁' h₂'
    rw [← Finset.map_union] at h₃
    exact (forall_blockCI_condDistrib_iff μ hpos T (Finset.disjoint_union_right.2 ⟨hAB, hAD⟩)
      hAC (Finset.disjoint_union_left.2 ⟨hBC, hDC⟩)).2 h₃ t
  weakTransitivity A B C k hAB hAC hBC hkA hkB hkC h₁ h₂ := by
    have hAk : Disjoint A (insert k C) := Finset.disjoint_insert_right.2 ⟨hkA, hAC⟩
    have hBk : Disjoint B (insert k C) := Finset.disjoint_insert_right.2 ⟨hkB, hBC⟩
    have h₁' := (forall_blockCI_condDistrib_iff μ hpos T hAB hAC hBC).1
      fun u => (hinv t u A B C hAB hAC hBC).1 h₁
    have h₂' := (forall_blockCI_condDistrib_iff μ hpos T hAB hAk hBk).1
      fun u => (hinv t u A B (insert k C) hAB hAk hBk).1 h₂
    rw [Finset.map_insert, Finset.insert_union] at h₂'
    have hk : k.1 ∉ T := Finset.mem_compl.1 k.2
    have hsingle : ({k} : Finset (Tᶜ : Finset V)).map (.subtype (· ∈ Tᶜ)) = {k.1} := by simp
    rcases h.weakTransitivity _ _ _ k.1 (Finset.disjoint_map _ |>.2 hAB)
      (Finset.disjoint_union_right.2 ⟨Finset.disjoint_map _ |>.2 hAC, disjoint_map_compl T A⟩)
      (Finset.disjoint_union_right.2 ⟨Finset.disjoint_map _ |>.2 hBC, disjoint_map_compl T B⟩)
      (by simpa using hkA) (by simpa using hkB) (by simp [hk, hkC]) h₁' h₂' with h₃ | h₃
    · rw [← hsingle] at h₃
      exact Or.inl ((forall_blockCI_condDistrib_iff μ hpos T (Finset.disjoint_singleton_right.2 hkA)
        hAC (Finset.disjoint_singleton_left.2 hkC)).2 h₃ t)
    · rw [← hsingle] at h₃
      exact Or.inr ((forall_blockCI_condDistrib_iff μ hpos T (Finset.disjoint_singleton_left.2 hkB)
        (Finset.disjoint_singleton_left.2 hkC) hBC).2 h₃ t)

-- On finitely many finite nonempty standard Borel coordinate spaces, when every cell has positive
-- mass, so does every cell of every conditional law given `T`.
private lemma condDistrib_singleton_ne_zero (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (hpos : ∀ x, μ {x} ≠ 0) (T : Finset V) (t : ∀ i : T, E i) (z : ∀ i : (Tᶜ : Finset V), E i) :
    condDistrib (Tᶜ.restrict (π := E)) T.restrict μ t {z} ≠ 0 := by
  rw [condDistrib_apply_eq μ hpos T t]
  refine mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) fun h0 =>
    hpos (glue T t z) (measure_mono_null (fun y hy => ?_) h0)
  rw [Set.mem_singleton_iff.1 hy]
  exact ⟨restrict_glue T t z, restrict_compl_glue T t z⟩

end ConditionalLaws

section FiniteTables

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

-- The statement and `Fintype` binder are those of the wanted statement this theorem proves. The
-- statement uses the `Fintype` binder only through `Finite`, for the σ-finiteness of counting
-- measure; the binder is kept because it is the wanted statement's.
set_option linter.unusedFintypeInType false in
/-- **Conditional laws of a PCWT law are PCWT.** Let $V$ be a finite set and let $E_i$, $i\in V$, be
finite nonempty sets, each with all subsets measurable. Let $\mu$ be a probability measure on
$\prod_{i\in V}E_i$ that is PCWT with respect to counting measure on each $E_i$: every cell has
positive mass, and $\mu$ satisfies composition and weak transitivity. Let $T\subseteq V$ and
$K=V\setminus T$. Every assignment $t$ of the coordinates in $T$ has positive mass; let $\kappa_t$
be the conditional law of the coordinates in $K$ given that those in $T$ equal $t$. Suppose that the
laws $\kappa_t$ have the same conditional independencies: for all assignments $t,u$ of $T$ and all
pairwise disjoint $A,B,C\subseteq K$, the blocks $A$ and $B$ are conditionally independent given $C$
under $\kappa_t$ if and only if they are under $\kappa_u$. Then, for every assignment $t$ of $T$,
$\kappa_t$ is PCWT with respect to counting measure on the coordinates in $K$.

Here, writing $X \perp Y \mid Z$ when the blocks $X$ and $Y$ are conditionally independent given
$Z$, composition means that, for pairwise disjoint blocks of coordinates $A$, $B$, $C$, $S$, if
$A \perp B \mid S$ and $A \perp C \mid S$ then $A \perp B \cup C \mid S$; and weak transitivity
means that, for pairwise disjoint $A$, $B$, $S$ and a single coordinate $k$ outside them, if
$A \perp B \mid S$ and $A \perp B \mid S \cup \{k\}$ then $A \perp \{k\} \mid S$ or
$\{k\} \perp B \mid S$.

Peña, Nilsson, Björkegren and Tegnér's Theorem 5 (second claim) assumes only composition and weak
transitivity of the joint law and concludes them for the conditional laws; the positivity of the
joint law is assumed here and that of the conditional laws is derived here.

Source claims: Peña, Nilsson, Björkegren and Tegnér note that the assumption that the conditional
laws share their conditional independencies cannot be dropped, since context-specific
independencies may violate composition or weak transitivity. Their example is the law of four
binary variables $X$, $Y$, $W$, $Z$ in which $X$, $Y$ and $W$ are independent fair bits and $Z$ is
the exclusive or of $X$ and $Y$ when $W = 0$ and their inclusive or when $W = 1$: the joint law
satisfies composition, but its conditional law given $W = 0$ does not (Section 4, p. 5).

Source: J. M. Peña, R. Nilsson, J. Björkegren and J. Tegnér, *Identifying the relevant nodes
without learning the model*, Proceedings of the Twenty-Second Conference on Uncertainty in
Artificial Intelligence (UAI 2006), Theorem 5, second claim (arXiv:1206.6847v1, Section 4,
p. 5). -/
theorem isPCWT_conditional_of_invariant (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (h : IsPCWT μ (fun _ => Measure.count)) (T : Finset V) :
    let K := Tᶜ
    let κ := condDistrib (K.restrict (π := E)) T.restrict μ
    (∀ t u : (∀ i : T, E i), ∀ A B C : Finset K, Disjoint A B → Disjoint A C → Disjoint B C →
      (BlockCI (κ t) A B C ↔ BlockCI (κ u) A B C)) →
    ∀ t : (∀ i : T, E i), IsPCWT (κ t) (fun _ => Measure.count) := by
  intro K κ hinv t
  rw [isPCWT_count_iff] at h
  rw [isPCWT_count_iff]
  exact ⟨condDistrib_singleton_ne_zero μ h.1 T t, isCWT_condDistrib μ h.1 h.2 T hinv t⟩

end FiniteTables

end MathlibExt.Probability.RecursiveIndependence
