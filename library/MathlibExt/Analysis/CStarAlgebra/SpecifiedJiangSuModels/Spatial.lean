/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.SpecifiedJiangSuModels.Defs
import MathlibExt.Analysis.CStarAlgebra.GNS.OneVector
import MathlibExt.Analysis.InnerProductSpace.TensorProduct.OperatorAlgebra
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.RCLike.Extend

/-! # Faithful state representations and their spatial tensor product -/

noncomputable section

namespace SpecifiedJiangSuModelsWanted.ActualSpatial

open scoped ComplexOrder TensorProduct InnerProductSpace
open TensorProduct

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

-- Symmetrize the complex extension so that its values on the positive cone are real.
private def extend (f : A →ₗ[ℝ] ℝ) : A →ₗ[ℂ] ℂ :=
  let g : A →ₗ[ℂ] ℂ := Module.Dual.extendRCLike f
  { toFun x := g x + star (g (star x))
    map_add' x y := by simp only [star_add, map_add]; abel
    map_smul' z x := by simp [star_smul, mul_add] }

private lemma extend_pos (f : A →ₗ[ℝ] ℝ) {x : A} (hx : 0 ≤ x) :
    extend f x = 2 * (f x : ℂ) := by
  let g : A →ₗ[ℂ] ℂ := Module.Dual.extendRCLike f
  have hg : (g x).re = f x := Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) f x
  change g x + star (g (star x)) = _
  rw [(IsSelfAdjoint.of_nonneg hx).star_eq, Complex.star_def, Complex.add_conj, hg]
  push_cast
  rfl

private lemma separate {b : A} (hb : 0 ≤ b) (h : b ≠ 0) :
    ∃ f : StateIndex A, f.val b ≠ 0 := by
  have hn : -b ∉ ProperCone.positive ℝ A := by
    rw [ProperCone.mem_positive, neg_nonneg]
    exact fun hl => h (le_antisymm hl hb)
  obtain ⟨f, hf, hfb⟩ := (ProperCone.positive ℝ A).hyperplane_separation_point hn
  rw [map_neg, neg_lt_zero] at hfb
  have h1 : 0 < f 1 := by
    have hle := (CStarAlgebra.norm_le_iff_le_algebraMap b (norm_nonneg b) hb).mp le_rfl
    have h' := hf _ (show algebraMap ℝ A ‖b‖ - b ∈ ProperCone.positive ℝ A from
      sub_nonneg.mpr hle)
    rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, smul_eq_mul] at h'
    exact pos_of_mul_pos_right (hfb.trans_le (sub_nonneg.mp h')) (norm_nonneg b)
  let g := (2 * (f 1 : ℂ))⁻¹ • extend f.toLinearMap
  have hg (a : A) (ha : 0 ≤ a) : g a = (↑(f a / f 1) : ℂ) := by
    simp only [g, LinearMap.smul_apply, smul_eq_mul, extend_pos _ ha,
      ContinuousLinearMap.coe_coe, Complex.ofReal_div]
    have hn' : (f 1 : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    field_simp
  have hg' (a : A) (ha : 0 ≤ a) : 0 ≤ g a := by
    rw [hg a ha]
    exact_mod_cast div_nonneg (hf a ha) h1.le
  refine ⟨⟨PositiveLinearMap.mk₀ g hg', ?_⟩, ?_⟩
  · change g 1 = 1
    rw [hg 1 zero_le_one, div_self h1.ne', Complex.ofReal_one]
  · change g b ≠ 0
    rw [hg b hb]
    exact_mod_cast (div_pos hfb h1).ne'

private lemma eval_zero (f : StateIndex A) (x : A) (hx : representation A x = 0) :
    f.val x = 0 := by
  classical
  let ξ : StateHilbertSpace A := lp.single 2 f f.val.gnsOneVector
  have hξ : ξ f = f.val.gnsOneVector := lp.single_apply_self _ _ _
  have hz : f.val.gnsStarAlgHom x (ξ f) = 0 :=
    congrArg (fun T : StateHilbertSpace A →L[ℂ] StateHilbertSpace A => T ξ f) hx
  rw [hξ] at hz
  change f.val.gnsNonUnitalStarAlgHom x f.val.gnsOneVector = 0 at hz
  rw [← f.val.gnsOneVector_state, hz, inner_zero_right]

private lemma faithful : Function.Injective (representation A) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra h
  have hne : star x * x ≠ 0 := by
    intro he
    have hx' := norm_pos_iff.mpr h
    have hn : 0 < ‖star x * x‖ := by rw [CStarRing.norm_star_mul_self]; exact mul_pos hx' hx'
    exact (norm_pos_iff.mp hn) he
  obtain ⟨f, hf⟩ := separate (star_mul_self_nonneg x) hne
  exact hf (eval_zero f _ (by rw [map_mul, hx, mul_zero]))

section Unital

variable (A) (D : Type v) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

private lemma pure_action (a : A) (d : D) :
    tensorAction A D (a ⊗ₜ[ℂ] d) = mapLCompletion (representation A a) (representation D d) := rfl

private lemma action_one : tensorAction A D 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, pure_action, map_one, map_one]
  apply ContinuousLinearMap.ext
  intro x
  exact DFunLike.congr_fun (mapLCompletion_id_id ℂ (StateHilbertSpace A) (StateHilbertSpace D)) x

private lemma action_mul (x y : A ⊗[ℂ] D) :
    tensorAction A D (x * y) = tensorAction A D x * tensorAction A D y := by
  induction x using TensorProduct.inductionOn with
  | tmul a d =>
    induction y using TensorProduct.inductionOn with
    | tmul b e =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, pure_action, map_mul, map_mul,
        pure_action, pure_action]
      exact mapLCompletion_mul _ _ _ _
    | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
  | add x z hx hz => rw [add_mul, map_add, map_add, add_mul, hx, hz]

private lemma action_star (x : A ⊗[ℂ] D) :
    tensorAction A D (star x) = star (tensorAction A D x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a d =>
    rw [star_tmul, pure_action, map_star, map_star, pure_action]
    exact (star_mapLCompletion _ _).symm
  | add x y hx hy => rw [star_add, map_add, map_add, star_add, hx, hy]

private def action : A ⊗[ℂ] D →⋆ₐ[ℂ] Op A D where
  toFun := tensorAction A D
  map_zero' := map_zero _
  map_one' := action_one A D
  map_add' := map_add _
  map_mul' := action_mul A D
  map_star' := action_star A D
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, action_one, Algebra.algebraMap_eq_smul_one]

private def includeA : A →⋆ₐ[ℂ] A ⊗[ℂ] D where
  toAlgHom := Algebra.TensorProduct.includeLeft
  map_star' a := by simp [star_tmul]

private def includeD : D →⋆ₐ[ℂ] A ⊗[ℂ] D where
  toAlgHom := Algebra.TensorProduct.includeRight
  map_star' d := by simp [star_tmul]

private def corestrict : A ⊗[ℂ] D →⋆ₐ[ℂ] (action A D).range.topologicalClosure :=
  (action A D).codRestrict _ fun x => subset_closure (show action A D x ∈ (action A D).range from
    ⟨x, rfl⟩)

/-- The norm closure of the spatial action of the two faithful sums of state representations,
with their commuting factor homomorphisms. -/
public def unitalModel : UnitalModel A D where
  tensor := (action A D).range.topologicalClosure
  tensor_carrier := rfl
  faithful_A := faithful
  faithful_D := faithful
  left := (corestrict A D).comp (includeA A D)
  right := (corestrict A D).comp (includeD A D)
  left_apply _ := rfl
  right_apply _ := rfl
  commute a d := by
    change Commute (corestrict A D (a ⊗ₜ[ℂ] (1 : D))) (corestrict A D ((1 : A) ⊗ₜ[ℂ] d))
    apply Commute.map
    change _ * _ = _ * _
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Unital

section Coefficients

variable {B : Type u} [NonUnitalCStarAlgebra B] {D : Type v} [CStarAlgebra D]
  [PartialOrder D] [StarOrderedRing D] (t : UnitalModel (Unitization ℂ B) D)

private def coefficients : Submodule ℂ (Tensor t) :=
  Submodule.span ℂ (Set.range (fun z : B × D =>
    t.left (Unitization.inr z.1) * t.right z.2))

private lemma coefficient_mem (b : B) (d : D) :
    t.left (Unitization.inr b) * t.right d ∈ coefficients t :=
  Submodule.subset_span ⟨(b, d), rfl⟩

private lemma coeff_star {y : Tensor t} (hy : y ∈ coefficients t) : star y ∈ coefficients t := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b, d⟩, rfl⟩ := hx
    change star (t.left (Unitization.inr b) * t.right d) ∈ _
    rw [star_mul, ← map_star, ← map_star, ← Unitization.inr_star, (t.commute _ _).symm.eq]
    exact coefficient_mem _ _ _
  | zero => rw [star_zero]; exact (coefficients t).zero_mem
  | add _ _ _ _ hx hy => rw [star_add]; exact (coefficients t).add_mem hx hy
  | smul z _ _ hx => rw [star_smul]; exact (coefficients t).smul_mem _ hx

private lemma coeff_mul (u : Unitization ℂ B) (d : D) {y : Tensor t} (hy : y ∈ coefficients t) :
    t.left u * t.right d * y ∈ coefficients t := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b, e⟩, rfl⟩ := hx
    change t.left u * t.right d * (t.left (Unitization.inr b) * t.right e) ∈ _
    rw [(t.commute _ d).symm.mul_mul_mul_comm, ← map_mul, ← map_mul]
    induction u with
    | inl_add_inr r a =>
      rw [add_mul, Unitization.inl_mul_inr, ← Unitization.inr_mul, ← Unitization.inr_add]
      exact coefficient_mem _ _ _
  | zero => rw [mul_zero]; exact (coefficients t).zero_mem
  | add _ _ _ _ hx hy => rw [mul_add]; exact (coefficients t).add_mem hx hy
  | smul z _ _ hx => rw [mul_smul_comm]; exact (coefficients t).smul_mem _ hx

private lemma pure_coeff (u : Unitization ℂ B) (d : D) :
    ((t.left u * t.right d : Tensor t) : Op (Unitization ℂ B) D) =
      tensorAction (Unitization ℂ B) D (u ⊗ₜ[ℂ] d) := by
  change (t.left u).val * (t.right d).val = _
  rw [t.left_apply, t.right_apply, ← action_mul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

private lemma algebraic_mul (z : (Unitization ℂ B) ⊗[ℂ] D) {y : Tensor t}
    (hy : y ∈ coefficients t) :
    ∃ x : Tensor t, x * y ∈ coefficients t ∧ x.val = tensorAction (Unitization ℂ B) D z := by
  induction z using TensorProduct.inductionOn with
  | tmul u d => exact ⟨_, coeff_mul t u d hy, pure_coeff t u d⟩
  | add a b ha hb =>
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨w, hw, hw'⟩ := hb
    exact ⟨x + w, by rw [add_mul]; exact (coefficients t).add_mem hx hw,
      by change x.val + w.val = _; rw [map_add, hx', hw']⟩

-- For fixed algebraic y the closed set of left multipliers carrying y into the closed span
-- contains the tensor action range. Take its image in the ambient operators to use density.
private lemma tensor_mul_coeff (x : Tensor t) {y : Tensor t} (hy : y ∈ coefficients t) :
    x * y ∈ (coefficients t).topologicalClosure := by
  let s : Set (Tensor t) := {z | z * y ∈ (coefficients t).topologicalClosure}
  have hs : IsClosed s :=
    (coefficients t).isClosed_topologicalClosure.preimage (continuous_id.mul continuous_const)
  have ht : IsClosed (t.tensor : Set (Op (Unitization ℂ B) D)) := by
    rw [t.tensor_carrier]
    exact isClosed_closure
  have hsub : Set.range (tensorAction (Unitization ℂ B) D) ⊆ Subtype.val '' s := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, ha, ha'⟩ := algebraic_mul t z hy
    exact ⟨a, (coefficients t).le_topologicalClosure ha, ha'⟩
  have hx := x.property
  rw [← SetLike.mem_coe, t.tensor_carrier] at hx
  obtain ⟨a, ha, hax⟩ := closure_minimal hsub (ht.isClosedMap_subtype_val _ hs) hx
  exact (Subtype.ext hax : a = x) ▸ (show a * y ∈ (coefficients t).topologicalClosure from ha)

private lemma tensor_mul_closed (x : Tensor t) {y : Tensor t}
    (hy : y ∈ (coefficients t).topologicalClosure) :
    x * y ∈ (coefficients t).topologicalClosure :=
  closure_minimal (s := (coefficients t : Set (Tensor t)))
    (t := (fun z => x * z) ⁻¹' ((coefficients t).topologicalClosure : Set (Tensor t)))
    (fun _ hz => tensor_mul_coeff t x hz)
    ((coefficients t).isClosed_topologicalClosure.preimage (continuous_const.mul continuous_id)) hy

private def closedIdeal : NonUnitalStarSubalgebra ℂ (Tensor t) where
  carrier := (coefficients t).topologicalClosure
  zero_mem' := (coefficients t).topologicalClosure.zero_mem
  add_mem' := (coefficients t).topologicalClosure.add_mem
  smul_mem' := fun z {_} hx => (coefficients t).topologicalClosure.smul_mem z hx
  mul_mem' := fun {x _} _ hy => tensor_mul_closed t x hy
  star_mem' := fun hy => map_mem_closure continuous_star hy fun _ hz => coeff_star t hz

/-- For any unital model of the unitization and `D`, the closed span of products of
coefficients from `B` and `D`, as a two-sided star ideal of that model. -/
public def nonunitalModel : NonunitalModel B D t where
  ideal := closedIdeal t
  ideal_carrier := rfl
  mul_left x y := tensor_mul_closed t x y.property
  mul_right x y := by
    have h : star x * star y.val ∈ closedIdeal t :=
      tensor_mul_closed t _ (show star y.val ∈ closedIdeal t from star_mem y.property)
    simpa only [star_mul, star_star] using (star_mem h)

end Coefficients

end SpecifiedJiangSuModelsWanted.ActualSpatial
