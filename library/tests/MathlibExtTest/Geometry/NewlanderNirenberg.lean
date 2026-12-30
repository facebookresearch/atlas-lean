/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.NewlanderNirenberg

/-!
# Tests for the Newlander–Nirenberg theorem

* Every smooth almost complex structure on an open subset of the plane is integrable; the theorem
  is applied to one with nonconstant coefficients.
* On `ℝ⁴` the structures `shear i` have nonconstant coefficients. For `i = 0` the Nijenhuis tensor
  vanishes and there are holomorphic coordinates; for `i = 2` it does not vanish.
* Transition maps between two charts given by the theorem are complex differentiable.
-/

set_option linter.privateModule false

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Geometry.NewlanderNirenbergWanted.Geometry.NewlanderNirenberg

namespace MathlibExtTest.Geometry.NewlanderNirenberg

/-- The Nijenhuis tensor in terms of the derivative of the almost complex structure. -/
private theorem nijenhuis_eq {n : ℕ} {J : E n → E n →L[ℝ] E n} {V W : E n → E n} {x : E n}
    (hJ : DifferentiableAt ℝ J x) (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hsq : ∀ v, J x (J x v) = -v) :
    nijenhuis J V W x = fderiv ℝ J x (J x (V x)) (W x) - fderiv ℝ J x (J x (W x)) (V x) -
      J x (fderiv ℝ J x (V x) (W x)) + J x (fderiv ℝ J x (W x) (V x)) := by
  simp only [nijenhuis, VectorField.lieBracket,
    (hJ.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv,
    (hJ.hasFDerivAt.clm_apply hW.hasFDerivAt).fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add, map_sub, hsq]
  abel

/-- In real dimension two the Nijenhuis tensor of an almost complex structure vanishes. -/
private theorem nijenhuisVanishesOn_plane {U : Set (E 1)} (hU : IsOpen U)
    {J : E 1 → E 1 →L[ℝ] E 1} (hJ : IsAlmostComplexOn J U) : NijenhuisVanishesOn J U := by
  intro V W hV hW x hx
  have hd : DifferentiableAt ℝ J x :=
    (hJ.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [nijenhuis_eq hd (hV.differentiable (by simp) x) (hW.differentiable (by simp) x) (hJ.2 x hx)]
  generalize V x = v
  generalize W x = w
  have hsq := hJ.2 x hx
  have hanti (u z : E 1) : fderiv ℝ J x u (J x z) = -J x (fderiv ℝ J x u z) := by
    have h1 := hd.hasFDerivAt.clm_apply (hd.hasFDerivAt.clm_apply (hasFDerivAt_const z x))
    have h2 : HasFDerivAt (fun y => J y (J y z)) (0 : E 1 →L[ℝ] E 1) x :=
      (hasFDerivAt_const (-z) x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hJ.2 y hy z)
    have h3 := DFunLike.congr_fun (h1.unique h2) u
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] at h3
    exact eq_neg_of_add_eq_zero_right h3
  by_cases hv : v = 0
  · simp [hv]
  have hli : LinearIndependent ℝ ![v, J x v] := by
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    have h' : s • J x v - t • v = 0 := by
      simpa [hsq, sub_eq_add_neg] using congrArg (J x) h
    have h2 : (s ^ 2 + t ^ 2) • v = 0 := by
      calc (s ^ 2 + t ^ 2) • v = s • (s • v + t • J x v) - t • (s • J x v - t • v) := by module
        _ = 0 := by rw [h, h', smul_zero, smul_zero, sub_zero]
    have h3 : s ^ 2 + t ^ 2 = 0 := (smul_eq_zero.mp h2).resolve_right hv
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp)
  have hw : w ∈ Submodule.span ℝ {v, J x v} := by
    have h : w ∈ Submodule.span ℝ (range ![v, J x v]) := hspan ▸ Submodule.mem_top
    rwa [Matrix.range_cons_cons_empty] at h
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
  simp only [map_add, map_smul, add_apply, smul_apply, hanti, hsq, map_neg, neg_apply]
  module

/-- Every smooth almost complex structure on an open subset of the plane is integrable. -/
private theorem exists_chart_plane {U : Set (E 1)} (hU : IsOpen U) {J : E 1 → E 1 →L[ℝ] E 1}
    (hJ : IsAlmostComplexOn J U) {x : E 1} (hx : x ∈ U) :
    ∃ φ : OpenPartialHomeomorph (E 1) (EuclideanSpace ℂ (Fin 1)),
      x ∈ φ.source ∧ φ.source ⊆ U ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.source, ∀ v, fderiv ℝ φ y (J y v) = Complex.I • fderiv ℝ φ y v :=
  newlander_nirenberg hU J hJ (nijenhuisVanishesOn_plane hU hJ) hx

/-- A linear map of the plane given by the entries of its matrix. -/
private noncomputable def planeMap (a b c d : ℝ) : E 1 →L[ℝ] E 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun v w => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun r v => by ext j; fin_cases j <;> simp <;> ring }

/-- The almost complex structure on the plane with matrix `!![x₀, -(1 + x₀ ^ 2); 1, -x₀]`. -/
private noncomputable def planeJ (x : E 1) : E 1 →L[ℝ] E 1 :=
  planeMap 0 (-1) 1 0 + x 0 • planeMap 1 0 0 (-1) + (x 0) ^ 2 • planeMap 0 (-1) 0 0

private theorem planeJ_isAlmostComplexOn : IsAlmostComplexOn planeJ univ := by
  refine ⟨ContDiff.contDiffOn (by unfold planeJ; fun_prop), fun x _ v => ?_⟩
  ext j
  fin_cases j <;> simp [planeJ, planeMap] <;> ring

example (x : E 1) : ∃ φ : OpenPartialHomeomorph (E 1) (EuclideanSpace ℂ (Fin 1)),
    x ∈ φ.source ∧ ∀ y ∈ φ.source, ∀ v,
      fderiv ℝ φ y (planeJ y v) = Complex.I • fderiv ℝ φ y v := by
  obtain ⟨φ, hx, -, -, -, h⟩ := exists_chart_plane isOpen_univ planeJ_isAlmostComplexOn (mem_univ x)
  exact ⟨φ, hx, h⟩

/-- The standard almost complex structure of `ℝ⁴`. -/
private noncomputable def std : E 2 →L[ℝ] E 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2]
      map_add' := fun v w => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun r v => by ext j; fin_cases j <;> simp }

/-- A nilpotent map that anticommutes with `std`. -/
private noncomputable def nil : E 2 →L[ℝ] E 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![0, 0, v 1, v 0]
      map_add' := fun v w => by ext j; fin_cases j <;> simp
      map_smul' := fun r v => by ext j; fin_cases j <;> simp }

/-- The almost complex structure `std + xᵢ • nil` on `ℝ⁴`. -/
private noncomputable def shear (i : Fin (2 * 2)) (x : E 2) : E 2 →L[ℝ] E 2 :=
  std + x i • nil

private theorem shear_isAlmostComplexOn (i : Fin (2 * 2)) :
    IsAlmostComplexOn (shear i) univ := by
  refine ⟨ContDiff.contDiffOn (by unfold shear; fun_prop), fun x _ v => ?_⟩
  ext j
  fin_cases j <;> simp [shear, std, nil]

private theorem hasFDerivAt_shear (i : Fin (2 * 2)) (x : E 2) :
    HasFDerivAt (shear i) ((EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).smulRight nil) x :=
  ((EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).smulRight nil).hasFDerivAt.const_add std

private theorem nijenhuis_shear (i : Fin (2 * 2)) {V W : E 2 → E 2} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (x : E 2) :
    nijenhuis (shear i) V W x = (shear i x (V x) i) • nil (W x) - (shear i x (W x) i) • nil (V x) -
      shear i x (V x i • nil (W x)) + shear i x (W x i • nil (V x)) := by
  rw [nijenhuis_eq (hasFDerivAt_shear i x).differentiableAt (hV.differentiable (by simp) x)
    (hW.differentiable (by simp) x) ((shear_isAlmostComplexOn i).2 x (mem_univ x)),
    (hasFDerivAt_shear i x).fderiv]
  rfl

private theorem nijenhuisVanishesOn_shear_zero : NijenhuisVanishesOn (shear 0) univ := by
  intro V W hV hW x _
  rw [nijenhuis_shear 0 hV hW]
  ext j
  fin_cases j <;> simp [shear, std, nil] <;> ring

-- Holomorphic coordinates in complex dimension two for a structure with nonconstant coefficients.
example (x : E 2) : ∃ φ : OpenPartialHomeomorph (E 2) (EuclideanSpace ℂ (Fin 2)),
    x ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.source, ∀ v, fderiv ℝ φ y (shear 0 y v) = Complex.I • fderiv ℝ φ y v := by
  obtain ⟨φ, hx, -, h1, h2, h3⟩ := newlander_nirenberg isOpen_univ (shear 0)
    (shear_isAlmostComplexOn 0) nijenhuisVanishesOn_shear_zero (mem_univ x)
  exact ⟨φ, hx, h1, h2, h3⟩

-- The hypothesis on the Nijenhuis tensor does not follow from the others in real dimension four.
example : IsAlmostComplexOn (shear 2) univ ∧ ¬ NijenhuisVanishesOn (shear 2) univ := by
  refine ⟨shear_isAlmostComplexOn 2, fun h => ?_⟩
  have h1 := h (fun _ => EuclideanSpace.single 0 1) (fun _ => EuclideanSpace.single 2 1)
    contDiff_const contDiff_const 0 (mem_univ 0)
  rw [nijenhuis_shear 2 contDiff_const contDiff_const] at h1
  have h2 := congrArg (fun v : E 2 => v 2) h1
  simp [shear, std, nil] at h2

/-- Transition maps between holomorphic coordinates are complex differentiable. -/
private theorem transition_differentiableAt {n : ℕ} {J : E n → E n →L[ℝ] E n}
    {φ ψ : OpenPartialHomeomorph (E n) (EuclideanSpace ℂ (Fin n))}
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hψ : ContDiffOn ℝ ∞ ψ ψ.source)
    (h1 : ∀ y ∈ φ.source, ∀ v, fderiv ℝ φ y (J y v) = Complex.I • fderiv ℝ φ y v)
    (h2 : ∀ y ∈ ψ.source, ∀ v, fderiv ℝ ψ y (J y v) = Complex.I • fderiv ℝ ψ y v)
    {y : E n} (hy : y ∈ φ.source) (hy' : y ∈ ψ.source) :
    DifferentiableAt ℂ (fun z => ψ (φ.symm z)) (φ y) := by
  have hz : φ y ∈ φ.target := φ.map_source hy
  have d1 : HasFDerivAt φ (fderiv ℝ φ y) y :=
    ((hφ.contDiffAt (φ.open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ y)) (φ y) :=
    ((hφ'.contDiffAt (φ.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have d3 : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
    ((hψ.contDiffAt (ψ.open_source.mem_nhds hy')).differentiableAt (by simp)).hasFDerivAt
  have e1 (v) : fderiv ℝ φ.symm (φ y) (fderiv ℝ φ y v) = v := by
    have h := (d2.comp y d1).unique ((hasFDerivAt_id y).congr_of_eventuallyEq
      (Filter.eventually_of_mem (φ.open_source.mem_nhds hy) fun u hu => φ.left_inv hu))
    exact DFunLike.congr_fun h v
  have e2 (w) : fderiv ℝ φ y (fderiv ℝ φ.symm (φ y) w) = w := by
    have d1' : HasFDerivAt φ (fderiv ℝ φ y) (φ.symm (φ y)) := by rwa [φ.left_inv hy]
    have h := (d1'.comp (φ y) d2).unique ((hasFDerivAt_id (φ y)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (φ.open_target.mem_nhds hz) fun u hu => φ.right_inv hu))
    exact DFunLike.congr_fun h w
  have e3 (w) : fderiv ℝ φ.symm (φ y) (Complex.I • w) = J y (fderiv ℝ φ.symm (φ y) w) := by
    rw [← e1 (J y _), h1 y hy, e2]
  have d3' : HasFDerivAt ψ (fderiv ℝ ψ y) (φ.symm (φ y)) := by rwa [φ.left_inv hy]
  have d4 := d3'.comp (φ y) d2
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun w => fderiv ℝ ψ y (fderiv ℝ φ.symm (φ y) w)
      map_add' := fun v w => by simp only [map_add]
      map_smul' := fun c w => by
        have hc : c • w = c.re • w + c.im • (Complex.I • w) := by
          rw [← Complex.coe_smul c.re, ← Complex.coe_smul c.im, smul_smul, ← add_smul,
            Complex.re_add_im]
        rw [hc, map_add, map_smul, map_smul, e3, map_add, map_smul, map_smul, h2 y hy',
          ← Complex.coe_smul c.re, ← Complex.coe_smul c.im, smul_smul, ← add_smul,
          Complex.re_add_im, RingHom.id_apply]
      cont := ((fderiv ℝ ψ y).comp (fderiv ℝ φ.symm (φ y))).continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) d4
    (ContinuousLinearMap.ext fun _ => rfl)).differentiableAt

-- The structure `shear 0` makes `ℝ⁴` a complex manifold: around every point there are coordinates
-- whose transition maps to any other holomorphic coordinates are complex differentiable.
example (x : E 2) : ∃ φ : OpenPartialHomeomorph (E 2) (EuclideanSpace ℂ (Fin 2)), x ∈ φ.source ∧
    ∀ ψ : OpenPartialHomeomorph (E 2) (EuclideanSpace ℂ (Fin 2)), ContDiffOn ℝ ∞ ψ ψ.source →
      (∀ y ∈ ψ.source, ∀ v, fderiv ℝ ψ y (shear 0 y v) = Complex.I • fderiv ℝ ψ y v) →
      ∀ y ∈ φ.source ∩ ψ.source, DifferentiableAt ℂ (fun z => ψ (φ.symm z)) (φ y) := by
  obtain ⟨φ, hx, -, h1, h2, h3⟩ := newlander_nirenberg isOpen_univ (shear 0)
    (shear_isAlmostComplexOn 0) nijenhuisVanishesOn_shear_zero (mem_univ x)
  exact ⟨φ, hx, fun ψ hψ h y hy => transition_differentiableAt h1 h2 hψ h3 h hy.1 hy.2⟩

end MathlibExtTest.Geometry.NewlanderNirenberg
