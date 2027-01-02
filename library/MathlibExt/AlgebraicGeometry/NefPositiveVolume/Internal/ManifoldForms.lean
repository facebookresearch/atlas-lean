/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.DdcEuclidean
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.WedgeLeibniz
public import MathlibExt.AlgebraicGeometry.CoordinateFormIntegrals
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth forms on a complex manifold in charts

The value `formAt α x` of a global form at a point, its chart expressions, and their behaviour under
changes of charts. The chart expression is the pullback of the value by the complex derivative
`chartTransition` of the change of coordinates (`chartForm_eq`), and the exterior derivative at a
point is computed in the chart at this point (`formAt_d`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]

-- The chart at a point `a` of a manifold modelled on `ℂⁿ`, as an extended chart of the underlying
-- real manifold.
abbrev realChart (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M] (a : M) :
    PartialEquiv M (En n) := extChartAt 𝓘(ℝ, En n) a

theorem realChart_domain (a : M) : chartDomain ℝ (En n) M ⊤ a = (realChart n a).target := by
  simp [chartDomain]

-- The complex derivative at `z` of the change of coordinates from the chart at `a` to the chart at
-- the point whose coordinate in the chart at `a` is `z`.
def chartTransition (a : M) (z : En n) : En n →L[ℂ] En n :=
  fderiv ℂ (fun y ↦ realChart n ((realChart n a).symm z) ((realChart n a).symm y)) z

theorem transition_contDiffAt [IsManifold 𝓘(ℂ, En n) ∞ M] {a b : M} {z : En n}
    (hz : z ∈ (realChart n a).target) (hb : (realChart n a).symm z ∈ (realChart n b).source) :
    ContDiffAt ℂ ∞ (fun y ↦ realChart n b ((realChart n a).symm y)) z := by
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, En n)) (n := ∞) b a (y := z)
    (by simpa [mfld_simps] using And.intro hz hb)
  simpa [mfld_simps, contDiffWithinAt_univ, Function.comp_def] using h

theorem transition_contDiffAt_real [IsManifold 𝓘(ℝ, En n) ∞ M] {a b : M} {z : En n}
    (hz : z ∈ (realChart n a).target) (hb : (realChart n a).symm z ∈ (realChart n b).source) :
    ContDiffAt ℝ ∞ (fun y ↦ realChart n b ((realChart n a).symm y)) z := by
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℝ, En n)) (n := ∞) b a (y := z)
    (by simpa [mfld_simps] using And.intro hz hb)
  simpa [mfld_simps, contDiffWithinAt_univ, Function.comp_def] using h

private theorem mfderiv_symm_eq [IsManifold 𝓘(ℝ, En n) ∞ M] {a : M} {z : En n}
    (hz : z ∈ (realChart n a).target) :
    mfderiv 𝓘(ℝ, En n) 𝓘(ℝ, En n) (realChart n a).symm z =
      fderiv ℝ (fun y ↦ realChart n ((realChart n a).symm z) ((realChart n a).symm y)) z := by
  have h := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, En n)) (n := ∞) a).contMDiffAt
    (extChartAt_target_mem_nhds' hz)
  rw [(h.mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, id_eq]
  rfl

private theorem mfderiv_symm_chartTransition [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M]
    {a : M} {z : En n} (hz : z ∈ (realChart n a).target) :
    mfderiv 𝓘(ℝ, En n) 𝓘(ℝ, En n) (realChart n a).symm z =
      (chartTransition a z).restrictScalars ℝ := by
  rw [mfderiv_symm_eq hz]
  exact ((transition_contDiffAt hz (mem_extChartAt_source _)).differentiableAt
    (by simp)).fderiv_restrictScalars ℝ

private theorem chartTransition_self (a : M) :
    chartTransition (n := n) a (realChart n a a) = ContinuousLinearMap.id ℂ (En n) := by
  have h : (fun y ↦ realChart n ((realChart n a).symm (realChart n a a)) ((realChart n a).symm y))
    =ᶠ[𝓝 (realChart n a a)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, En n)) a] with y hy
    rw [extChartAt_to_inv]
    exact (realChart n a).right_inv hy
  rw [chartTransition, h.fderiv_eq]
  exact fderiv_id

-- The value at a point `x` of a form of degree `p`, not necessarily smooth, on a manifold modelled
-- on `ℂⁿ`, as an alternating map on `ℂⁿ`.
def formAt {p : ℕ} (α : RoughForm ℝ (En n) M ⊤ p) (x : M) : En n [⋀^Fin p]→L[ℝ] ℝ :=
  α ⟨x, by trivial⟩

theorem chartForm_eq [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] {p : ℕ}
    (α : RoughForm ℝ (En n) M ⊤ p) {a : M} {z : En n} (hz : z ∈ (realChart n a).target) :
    chartForm ℝ (En n) M α a z = (formAt α ((realChart n a).symm z)).compContinuousLinearMap
        ((chartTransition a z).restrictScalars ℝ) := by
  have hz' : z ∈ chartDomain ℝ (En n) M ⊤ a := by rw [realChart_domain]; exact hz
  simp only [chartForm, dite_eq_left hz']
  rw [← mfderiv_symm_chartTransition hz]
  rfl

theorem chartForm_self [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] {p : ℕ}
    (α : RoughForm ℝ (En n) M ⊤ p) (x : M) :
    chartForm ℝ (En n) M α x (realChart n x x) = formAt α x := by
  rw [chartForm_eq α (mem_extChartAt_target x), chartTransition_self, extChartAt_to_inv]
  ext v
  rfl

theorem forms_ext {p : ℕ} {α β : Forms n M p} (h : ∀ x v, formAt α.val x v = formAt β.val x v) :
    α = β := by
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  exact h x.1

theorem chartForm_contDiffAt {p : ℕ} (α : Forms n M p) {a : M} {z : En n}
    (hz : z ∈ (realChart n a).target) : ContDiffAt ℝ ∞ (chartForm ℝ (En n) M α.val a) z :=
  ((α.property a) z (by rw [realChart_domain]; exact hz)).contDiffAt
    (by rw [realChart_domain]; exact extChartAt_target_mem_nhds' hz)

section Exterior

variable [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]

omit [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem formAt_d {p : ℕ} (α : Forms n M p) (x : M) :
    formAt (d ℝ (En n) M p α).val x =
      extDeriv (chartForm ℝ (En n) M α.val x) (realChart n x x) := by
  have h1 : extDerivWithin (chartForm ℝ (En n) M α.val x) (chartDomain ℝ (En n) M ⊤ x)
      (extChartAt 𝓘(ℝ, En n) x x) = extDeriv (chartForm ℝ (En n) M α.val x) (realChart n x x) := by
    rw [realChart_domain]
    exact congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin_of_isOpen (isOpen_extChartAt_target x) (mem_extChartAt_target x))
  have h2 : (mfderiv 𝓘(ℝ, En n) 𝓘(ℝ, En n) (extChartAt 𝓘(ℝ, En n) x) x : En n →L[ℝ] En n) =
      ContinuousLinearMap.id ℝ (En n) := mfderiv_extChartAt_self (I := 𝓘(ℝ, En n)) (x := x)
  have h3 : formAt (d ℝ (En n) M p α).val x =
      (extDerivWithin (chartForm ℝ (En n) M α.val x) (chartDomain ℝ (En n) M ⊤ x)
        (extChartAt 𝓘(ℝ, En n) x x)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, En n) 𝓘(ℝ, En n) (extChartAt 𝓘(ℝ, En n) x) x : En n →L[ℝ] En n) := rfl
  rw [h3, h1, h2]
  ext v
  rfl

omit [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem formAt_d_altSum {p : ℕ} (α : Forms n M p) (x : M) (v : Fin (p + 1) → En n) :
    formAt (d ℝ (En n) M p α).val x v =
      altSum p (fun u w ↦ fderiv ℝ (chartForm ℝ (En n) M α.val x) (realChart n x x) u w) v := by
  rw [formAt_d]
  change (ContinuousAlternatingMap.alternatizeUncurryFin _) _ = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, altSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

end Exterior

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
