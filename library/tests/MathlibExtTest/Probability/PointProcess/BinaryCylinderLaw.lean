/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Probability.PointProcess.BinaryCylinderLaw

/-! # Tests for binary cylinder laws -/

open BinaryCylinderLaw MeasureTheory
open scoped BigOperators ComplexOrder

private noncomputable def pointLaw {I : Type*} (x : I → Bool) : BinaryCylinderLaw I :=
  (Measure.dirac x).toProbabilityMeasure

open scoped Classical in
private theorem pointLaw_singleton {F : Type*} [Fintype F] (x y : F → Bool) :
    (pointLaw x : Measure (F → Bool)) {y} = if x = y then 1 else 0 := by
  rw [pointLaw, Measure.coe_toProbabilityMeasure,
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases h : x = y <;> simp [h]

private theorem map_pointLaw {I J : Type*} {f : (I → Bool) → (J → Bool)}
    (hf : Measurable f) (x : I → Bool) :
    Measure.map f (pointLaw x : Measure (I → Bool)) =
      (pointLaw (f x) : Measure (J → Bool)) := by
  classical
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs]
  by_cases hx : f x ∈ s <;>
    simp [pointLaw, Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs, hx]

private def mixed (i : Fin 2) : Bool := decide (i = 0)

private theorem mixed_generatingPolynomial :
    (pointLaw mixed).generatingPolynomial = MvPolynomial.X (0 : Fin 2) := by
  classical
  rw [generatingPolynomial, Finset.sum_eq_single mixed]
  · simp [pointLaw_singleton, mixed]
  · intro x _ hx
    simp [pointLaw_singleton, Ne.symm hx]
  · simp

-- The vacant site contributes neither a variable nor a zero factor.
example (z : Fin 2 → ℂ) : MvPolynomial.eval z (pointLaw mixed).generatingPolynomial = z 0 := by
  rw [mixed_generatingPolynomial, MvPolynomial.eval_X]

-- This sum uses the decidable equality on `Fin 2`, with no classical instance in scope.
example (μ : BinaryCylinderLaw (Fin 2)) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z μ.generatingPolynomial =
      ∑ x : Fin 2 → Bool, (((μ : Measure (Fin 2 → Bool)) {x}).toReal : ℂ) *
        ∏ i : Fin 2, if x i = true then z i else 1 :=
  eval_generatingPolynomial μ z

example : (pointLaw mixed).StronglyRayleighFinite := by
  change (pointLaw mixed).generatingPolynomial.IsRealStable
  refine ⟨map_star_generatingPolynomial _, ?_⟩
  intro z hz
  rw [mixed_generatingPolynomial, MvPolynomial.eval_X]
  intro h
  have hi := hz 0
  simp [h] at hi

private def twoSites : Finset (Fin 2) := Finset.univ

private def mixedOnTwo (i : twoSites) : Bool := mixed i.1

example :
    (ProbabilityMeasure.map (pointLaw mixed)
      (twoSites.restrict : (Fin 2 → Bool) → twoSites → Bool) :
        Measure (twoSites → Bool)) {mixedOnTwo} = 1 := by
  rw [marginal_apply_singleton]
  change Measure.dirac mixed (MeasureTheory.cylinder twoSites {mixedOnTwo}) = 1
  apply Measure.dirac_apply_of_mem
  rw [MeasureTheory.mem_cylinder, Set.mem_singleton_iff]
  rfl

-- A true value at the vacant site must be excluded by an exact cylinder.
example : (fun _ : Fin 2 ↦ true) ∉
    MeasureTheory.cylinder (α := fun _ : Fin 2 ↦ Bool) twoSites {mixedOnTwo} := by
  intro h
  rw [MeasureTheory.mem_cylinder, Set.mem_singleton_iff] at h
  have hi := congrFun h (⟨1, Finset.mem_univ _⟩ : twoSites)
  change true = mixed 1 at hi
  simp [mixed] at hi

private theorem empty_occupied_cylinder {I : Type*} :
    MeasureTheory.cylinder (α := fun _ : I ↦ Bool) (∅ : Finset I) {fun _ ↦ true} =
      Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, MeasureTheory.mem_cylinder, Set.mem_singleton_iff]
  exact funext fun i ↦ (Finset.notMem_empty i.val i.property).elim

-- The empty cylinder and the empty principal determinant both give one.
example (μ : BinaryCylinderLaw (Fin 2)) (K : Matrix (Fin 2) (Fin 2) ℂ) :
    (((μ : Measure (Fin 2 → Bool)) (MeasureTheory.cylinder ∅ {fun _ ↦ true})).toReal : ℂ) =
      (K.submatrix (Subtype.val : (∅ : Finset (Fin 2)) → Fin 2) Subtype.val).det := by
  let : IsEmpty (∅ : Finset (Fin 2)) := ⟨fun i ↦ Finset.notMem_empty i.val i.property⟩
  simp [empty_occupied_cylinder, Matrix.det_isEmpty]

private def twoSitesEquiv : Fin 2 ≃ twoSites where
  toFun i := ⟨i, Finset.mem_univ i⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := rfl

private def offDiagonal : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

-- Ignoring either off-diagonal entry changes this determinant from −1 to 0.
example : (offDiagonal.submatrix (Subtype.val : twoSites → Fin 2) Subtype.val).det = -1 := by
  rw [← Matrix.det_submatrix_equiv_self twoSitesEquiv, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [twoSitesEquiv, offDiagonal, h01, Ne.symm h01]

-- Positivity of the kernel alone does not suffice: the complement has a negative diagonal.
example : ¬ PositiveContractionMatrix ((1 : Matrix (Fin 1) (Fin 1) ℂ) + 1) := by
  intro h
  have hm := h.2.diag_nonneg (i := (0 : Fin 1))
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq] at hm
  have hr := (Complex.nonneg_iff.mp hm).1
  norm_num [Complex.sub_re, Complex.add_re] at hr

-- The all-vacant law is determinantal for the zero kernel, including at the empty cylinder.
example {I : Type*} : IsDeterminantalLaw (pointLaw (fun _ : I ↦ false)) (0 : Matrix I I ℂ) := by
  classical
  intro s
  by_cases hs : s = ∅
  · subst s
    let : IsEmpty (∅ : Finset I) := ⟨fun i ↦ Finset.notMem_empty i.val i.property⟩
    simp [empty_occupied_cylinder, Matrix.det_isEmpty]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let : Nonempty s := ⟨⟨i, hi⟩⟩
    have hmeas : MeasurableSet
        (MeasureTheory.cylinder (α := fun _ : I ↦ Bool) s {fun _ ↦ true}) :=
      MeasurableSet.cylinder s (measurableSet_singleton (fun _ : s ↦ true))
    have hnot : (fun _ : I ↦ false) ∉
        MeasureTheory.cylinder (α := fun _ : I ↦ Bool) s {fun _ ↦ true} := by
      intro h
      rw [MeasureTheory.mem_cylinder, Set.mem_singleton_iff] at h
      have h' : false = true := congrFun h (⟨i, hi⟩ : s)
      cases h'
    have hdet :
        ((0 : Matrix I I ℂ).submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det = 0 := by
      change (0 : Matrix s s ℂ).det = 0
      exact Matrix.det_zero
    rw [hdet]
    simp [pointLaw, Measure.dirac_apply' _ hmeas, hnot]

example {I : Type*} [DecidableEq I] : PositiveContractionMatrix (0 : Matrix I I ℂ) := by
  refine ⟨Matrix.PosSemidef.zero, ?_⟩
  rw [sub_zero]
  exact Matrix.PosSemidef.one

private theorem allFalse_generatingPolynomial {F : Type*} [Fintype F] :
    (pointLaw (fun _ : F ↦ false)).generatingPolynomial = 1 := by
  classical
  rw [generatingPolynomial, Finset.sum_eq_single (fun _ : F ↦ false)]
  · simp [pointLaw_singleton]
  · intro x _ hx
    simp [pointLaw_singleton, Ne.symm hx]
  · simp

-- Every finite marginal of the all-vacant law has the constant generating polynomial `1`.
example {I : Type*} : StronglyRayleigh (pointLaw (fun _ : I ↦ false)) := by
  intro s
  have hm :
      ProbabilityMeasure.map (pointLaw (fun _ : I ↦ false))
        (s.restrict : (I → Bool) → s → Bool) = pointLaw (fun _ : s ↦ false) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact map_pointLaw (Finset.measurable_restrict s) (fun _ ↦ false)
  rw [hm]
  refine ⟨map_star_generatingPolynomial _, ?_⟩
  intro z _
  simp [allFalse_generatingPolynomial]

example (s : Finset (Fin 2)) :
    (iidUnitLabels (Fin 2) : Measure (Fin 2 → unitInterval)).map s.restrict =
      Measure.pi (fun _ : s ↦ (volume : Measure unitInterval)) := by
  exact Measure.infinitePi_map_restrict (fun _ : Fin 2 ↦ (volume : Measure unitInterval)) (I := s)

private theorem map_constant {I : Type*} (x : I → Bool) :
    Measure.map (fun _ : I → unitInterval ↦ x) (iidUnitLabels I : Measure (I → unitInterval)) =
      (pointLaw x : Measure (I → Bool)) := by
  classical
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_const hs, pointLaw, Measure.coe_toProbabilityMeasure,
    Measure.dirac_apply' _ hs]
  have hp : (fun _ : I → unitInterval ↦ x) ⁻¹' s = if x ∈ s then Set.univ else ∅ := by
    ext u
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hp]
  by_cases hx : x ∈ s <;> simp [hx]

section Group

variable {Γ : Type*} [Group Γ]

example : InvariantBinaryLaw (pointLaw (fun _ : Γ ↦ false)) := by
  intro g
  exact map_pointLaw (measurable_leftShift g) (fun _ ↦ false)

example : TranslationInvariantKernel (0 : Matrix Γ Γ ℂ) := by
  intro g h k
  rfl

example : HasEquivariantIIDFactor (pointLaw (fun _ : Γ ↦ false)) :=
  ⟨fun _ _ ↦ false, ⟨measurable_const, fun _ _ ↦ rfl, map_constant _⟩⟩

private noncomputable def markIdentity (h : Γ) : Bool := by
  classical
  exact decide (h = 1)

-- This map has the stated pushforward but does not commute with a nonidentity shift.
example (g : Γ) (hg : g ≠ 1) :
    let x : Γ → Bool := markIdentity
    let φ : (Γ → unitInterval) → (Γ → Bool) := fun _ ↦ x
    Measure.map φ (iidUnitLabels Γ : Measure (Γ → unitInterval)) =
      (pointLaw x : Measure (Γ → Bool)) ∧ ¬ IsEquivariantIIDFactor (pointLaw x) φ := by
  refine ⟨map_constant _, fun h ↦ ?_⟩
  have hi := congrFun (h.equivariant g (fun _ ↦ ⟨0, unitInterval.zero_mem⟩)) g
  change markIdentity g = markIdentity (g⁻¹ * g) at hi
  simp [markIdentity, hg] at hi

end Group

section SubsetExamples

open MvPolynomial
open scoped ENNReal

-- Sample one of two listed subsets with equal probability, allowing repeated outcomes.
private noncomputable def twoSubsets {F : Type*} [Fintype F] [DecidableEq F] (U V : Finset F) :
    PMF (Finset F) := PMF.ofFintype (fun S ↦
      (if S = U then (2 : ℝ≥0∞)⁻¹ else 0) + (if S = V then (2 : ℝ≥0∞)⁻¹ else 0)) (by
    simp [Finset.sum_add_distrib, ENNReal.inv_two_add_inv_two])

private theorem twoSubsets_eval {F : Type*} [Fintype F] [DecidableEq F] (U V : Finset F)
    (z : F → ℂ) : eval z (ofSubsetPMF (twoSubsets U V)).generatingPolynomial =
      (∏ i ∈ U, z i) / 2 + (∏ i ∈ V, z i) / 2 := by
  rw [generatingPolynomial_ofSubsetPMF, map_sum]
  simp only [map_mul, eval_C, map_prod, eval_X]
  calc
    _ = ∑ S : Finset F, ((if S = U then (∏ i ∈ S, z i) / 2 else 0) +
        (if S = V then (∏ i ∈ S, z i) / 2 else 0)) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [twoSubsets, PMF.ofFintype_apply]
      split_ifs <;> norm_num [ENNReal.inv_two_add_inv_two, ENNReal.toReal_inv] <;> ring
    _ = _ := by simp [Finset.sum_add_distrib]

-- Exactly one of two sites is chosen. The average of two upper-half-plane inputs cannot vanish.
private theorem singleton_law_SR :
    (ofSubsetPMF (twoSubsets {false} {true})).StronglyRayleighFinite := by
  refine ⟨map_star_generatingPolynomial _, fun z hz eq ↦ ?_⟩
  rw [twoSubsets_eval] at eq
  have hi := congrArg Complex.im eq
  simp at hi
  linarith [hz false, hz true]

example : (ofSubsetPMF (twoSubsets {false} {true})).generatingPolynomial.IsHomogeneous 1 := by
  apply (homogeneous_ofSubsetPMF_iff _ _).2
  intro S h
  by_cases ha : S = {false}
  · simp [ha]
  by_cases hb : S = {true}
  · simp [hb]
  exact False.elim (h (by simp [twoSubsets, ha, hb]))

-- Perfect positive correlation destroys real stability: for the empty/full mixture, the
-- two imaginary-unit arguments give (1 + i²)/2 = 0.
example : ¬ (ofSubsetPMF (twoSubsets ∅ (Finset.univ : Finset Bool))).StronglyRayleighFinite := by
  intro h
  apply h.2 (fun _ ↦ Complex.I) (by simp)
  rw [twoSubsets_eval]; simp; norm_num

-- One block containing both sites gives the deterministic count one, not two independent draws.
example (z : ℂ) : eval (fun _ : Unit ↦ z)
    (rename (fun _ : Bool ↦ ())
      (ofSubsetPMF (twoSubsets {false} {true})).generatingPolynomial) = z := by
  rw [eval_rename, twoSubsets_eval]; simp

example : (rename (fun _ : Bool ↦ ())
    (ofSubsetPMF (twoSubsets {false} {true})).generatingPolynomial).IsRealStable :=
  (stronglyRayleigh_blockPolynomial _ singleton_law_SR (fun _ ↦ ())).1

-- Repeating {false} as both blocks yields counts (1,1) or (0,0) with equal probabilities.
-- Their generating function vanishes at (i,i), though the original law is strongly Rayleigh.
example :
    (∑ S : Finset Bool, ((twoSubsets {false} {true} S).toReal : ℂ) *
      ∏ _j : Bool, Complex.I ^ (S ∩ {false}).card) = 0 := by
  rw [← eval_blockCounts (twoSubsets {false} {true}) (fun _ : Bool ↦ {false}) (fun _ ↦ Complex.I),
    twoSubsets_eval]
  simp; norm_num

-- Collapsing two surely occupied sites to one variable produces a square, not a multilinear term.
example (z : ℂ) : eval (fun _ : Unit ↦ z) (rename (fun _ : Bool ↦ ())
    (ofSubsetPMF (PMF.pure (Finset.univ : Finset Bool))).generatingPolynomial) = z ^ 2 := by
  rw [eval_rename, generatingPolynomial_ofSubsetPMF, map_sum, Finset.sum_eq_single Finset.univ]
  · simp [PMF.pure_apply, sq]
  · intro S _ hS; rw [PMF.pure_apply, ite_eq_right hS]; simp
  · simp

-- On the empty ground set, degree zero and the strongly Rayleigh test both hold.
example : (ofSubsetPMF (PMF.pure (∅ : Finset Empty))).generatingPolynomial.IsHomogeneous 0 := by
  apply (homogeneous_ofSubsetPMF_iff _ _).2
  simp

example : (ofSubsetPMF (PMF.pure (∅ : Finset Empty))).StronglyRayleighFinite := by
  rw [(stronglyRayleigh_subset_spec _ 0).1]
  intro z _
  simp [PMF.pure_apply, Subsingleton.elim (default : Finset Empty) ∅]

end SubsetExamples
