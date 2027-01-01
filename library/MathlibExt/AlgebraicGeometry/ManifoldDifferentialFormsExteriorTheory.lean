/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The exterior derivative of smooth forms on a manifold

On a smooth manifold over `ℝ` or `ℂ`, the exterior derivative of a smooth form, defined at each
point through the chart at that point, is smooth, is linear in the form and squares to zero.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*
  (2nd ed., Ch. 14, Thm. 14.24)][lee2012] (not read; unverified).
* TauCetiProject/TauCeti, revision `62bbc0596dc3539d488232e4e924a338548ea0a9`,
  `TauCeti/Geometry/Manifold/DifferentialForm/` (not read; unverified).
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms.Internal

open TopologicalSpace Set
open scoped Manifold ContDiff Topology

variable {k E : Type} [NontriviallyNormedField k] [NormedAddCommGroup E] [NormedSpace k E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {U V : Opens M} {p : ℕ}

local notation "φ" => extChartAt (M := M) 𝓘(k, E)
local notation "ω" => chartForm k E M

private lemma isOpen_domain (a : M) : IsOpen (chartDomain k E M U a) :=
  (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) U.isOpen

private lemma self_mem_domain (x : U) : φ x.1 x.1 ∈ chartDomain k E M U x.1 :=
  ⟨mem_extChartAt_target x.1, by simp⟩

private lemma contDiffAt_chartForm {α : RoughForm k E M U p} (hα : IsSmooth k E M α) {a : M} {z : E}
    (hz : z ∈ chartDomain k E M U a) : ContDiffAt k ∞ (ω α a) z :=
  (hα a z hz).contDiffAt ((isOpen_domain a).mem_nhds hz)

-- The derivatives of the chart at `a` and of its inverse, as maps of the model space.
variable (k) in
private def chartDeriv (a x : M) : E →L[k] E := mfderiv 𝓘(k, E) 𝓘(k, E) (φ a) x

variable (k) in
private def symmDeriv (a : M) (z : E) : E →L[k] E := mfderiv 𝓘(k, E) 𝓘(k, E) (φ a).symm z

-- The transition map from the chart at `a` to the chart at `b`.
variable (k E) in
private def transition (a b : M) : E → E := φ b ∘ (φ a).symm

private lemma chartForm_apply (α : RoughForm k E M U p) {a : M} {z : E} {x : U}
    (hz : z ∈ (φ a).target) (hx : (φ a).symm z = x) (v : Fin p → E) :
    ω α a z v = α x (symmDeriv k a z ∘ v) := by
  obtain ⟨_, hU⟩ := x
  subst hx
  rw [chartForm, dite_eq_left ⟨hz, hU⟩]
  rfl

private lemma exteriorDerivative_apply (α : RoughForm k E M U p) (x : U) :
    exteriorDerivative k E M α x = (extDeriv (ω α x.1) (φ x.1 x.1)).compContinuousLinearMap
      (chartDeriv k x.1 x.1) := by
  rw [exteriorDerivative, extDerivWithin,
    fderivWithin_of_isOpen (isOpen_domain x.1) (self_mem_domain x)]
  rfl

public theorem exteriorDerivative_add {α β : RoughForm k E M U p} (hα : IsSmooth k E M α)
    (hβ : IsSmooth k E M β) : exteriorDerivative k E M (α + β) =
      exteriorDerivative k E M α + exteriorDerivative k E M β := by
  funext x
  have hx := self_mem_domain (k := k) (E := E) x
  rw [Pi.add_apply, exteriorDerivative_apply, exteriorDerivative_apply, exteriorDerivative_apply,
    chartForm_add, extDeriv_add ((contDiffAt_chartForm hα hx).differentiableAt (by simp))
      ((contDiffAt_chartForm hβ hx).differentiableAt (by simp))]
  rfl

public theorem exteriorDerivative_smul (c : k) (α : RoughForm k E M U p) :
    exteriorDerivative k E M (c • α) = c • exteriorDerivative k E M α := by
  funext x
  rw [Pi.smul_apply, exteriorDerivative_apply, exteriorDerivative_apply, chartForm_smul,
    extDeriv_smul]
  rfl

public theorem exteriorDerivative_restrict (h : V ≤ U) (α : RoughForm k E M U p) :
    (fun x : V ↦ exteriorDerivative k E M α ⟨x.1, h x.2⟩) =
      exteriorDerivative k E M fun x : V ↦ α ⟨x.1, h x.2⟩ := by
  funext x
  have hx : ω α x.1 =ᶠ[𝓝 (φ x.1 x.1)] ω (fun x : V ↦ α ⟨x.1, h x.2⟩) x.1 := by
    filter_upwards [(isOpen_domain x.1).mem_nhds (self_mem_domain x)] with z hz
    ext v
    rw [chartForm_apply α (x := ⟨_, h hz.2⟩) hz.1 rfl, chartForm_apply _ (x := ⟨_, hz.2⟩) hz.1 rfl]
  rw [exteriorDerivative_apply, exteriorDerivative_apply, hx.extDeriv_eq]

variable [IsManifold 𝓘(k, E) ∞ M]

private lemma fderiv_transition {a b : M} {z : E} (hz : z ∈ (φ a).target)
    (hb : (φ a).symm z ∈ (φ b).source) :
    fderiv k (transition k E a b) z = chartDeriv k b ((φ a).symm z) ∘L symmDeriv k a z := by
  have hs := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(k, E)) hz
  rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at hs
  have h := mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝓘(k, E)) (by simpa using hb)) hs
  rw [mfderiv_eq_fderiv] at h
  exact h

private lemma chartForm_transition (α : RoughForm k E M U p) {a b : M} {z : E}
    (hz : z ∈ chartDomain k E M U a) (hb : (φ a).symm z ∈ (φ b).source) :
    ω α a z = (ω α b (transition k E a b z)).compContinuousLinearMap
      (fderiv k (transition k E a b) z) := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(k, E)) hb
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_transition hz.1 hb,
    chartForm_apply α (x := ⟨_, hz.2⟩) hz.1 rfl,
    chartForm_apply α (z := transition k E a b z) (x := ⟨_, hz.2⟩) ((φ b).map_source hb)
      ((φ b).left_inv hb)]
  congr 1
  funext j
  exact (DFunLike.congr_fun h (symmDeriv k a z (v j))).symm

variable [IsRCLikeNormedField k]

-- Every chart reads the exterior derivative of a smooth form as that of its chart form.
private lemma chartForm_exteriorDerivative {α : RoughForm k E M U p} (hα : IsSmooth k E M α)
    {a : M} {z : E} (hz : z ∈ chartDomain k E M U a) :
    ω (exteriorDerivative k E M α) a z = extDeriv (ω α a) z := by
  let x : U := ⟨(φ a).symm z, hz.2⟩
  have hx : (φ a).symm z ∈ (φ x.1).source := mem_extChartAt_source x.1
  have he : ω α a =ᶠ[𝓝 z] fun w ↦ (ω α x.1 (transition k E a x.1 w)).compContinuousLinearMap
      (fderiv k (transition k E a x.1) w) := by
    filter_upwards [(isOpen_domain a).mem_nhds hz,
      (continuousAt_extChartAt_symm'' hz.1).preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓘(k, E)) x.1)] with w hw hw'
      using chartForm_transition α hw hw'
  have hc : ContDiffAt k ∞ (transition k E a x.1) z :=
    (contDiffWithinAt_ext_coord_change (I := 𝓘(k, E)) x.1 a ⟨hz.1, hx⟩).contDiffAt (by simp)
  rw [he.extDeriv_eq, extDeriv_pullback (f := transition k E a x.1) (x := z)
    ((contDiffAt_chartForm hα (self_mem_domain x)).differentiableAt (by simp)) hc (by simp),
    fderiv_transition hz.1 hx]
  ext v
  rw [chartForm_apply _ (x := x) hz.1 rfl, exteriorDerivative_apply]
  rfl

public theorem isSmooth_exteriorDerivative {α : RoughForm k E M U p} (hα : IsSmooth k E M α) :
    IsSmooth k E M (exteriorDerivative k E M α) := fun a ↦ by
  refine ContDiffOn.congr ?_ fun _ hz ↦ chartForm_exteriorDerivative hα hz
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM k E k).contDiff.comp_contDiffOn
    ((hα a).fderiv_of_isOpen (m := ∞) (isOpen_domain a) (by simp))

public theorem exteriorDerivative_exteriorDerivative {α : RoughForm k E M U p}
    (hα : IsSmooth k E M α) : exteriorDerivative k E M (exteriorDerivative k E M α) = 0 := by
  funext x
  have hx := self_mem_domain (k := k) (E := E) x
  have he : ω (exteriorDerivative k E M α) x.1 =ᶠ[𝓝 (φ x.1 x.1)] extDeriv (ω α x.1) := by
    filter_upwards [(isOpen_domain x.1).mem_nhds hx] with z hz
      using chartForm_exteriorDerivative hα hz
  rw [exteriorDerivative_apply, he.extDeriv_eq,
    extDeriv_extDeriv_apply (contDiffAt_chartForm hα hx) (by simp)]
  rfl

end MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms.Internal

namespace WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted

open MathlibExt.AlgebraicGeometry ManifoldDifferentialForms
open scoped Manifold ContDiff

/-- The exterior derivative of smooth global forms on a smooth manifold over
`ℝ` or `ℂ` is smooth, linear and squares to zero. -/
public instance exteriorTheory (k : Type) [RCLike k] (E : Type)
    [NormedAddCommGroup E] [NormedSpace k E] (M : Type) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(k, E) ∞ M] :
    ExteriorTheory k E M where
  smooth _ α := Internal.isSmooth_exteriorDerivative α.2
  add _ α β := Internal.exteriorDerivative_add α.2 β.2
  smul _ c α := Internal.exteriorDerivative_smul c α.1
  square_zero _ α := Internal.exteriorDerivative_exteriorDerivative α.2

end WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted
