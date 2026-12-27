/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.FirstJetBundle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import all Mathlib.Geometry.Manifold.Submersion

/-!
# Tests for the first jet bundle

The trivial fibered manifold `Prod.fst : ℝ × ℝ → ℝ`, with the sections `y ↦ (y, f y)` over the
whole line:

* it is a fibered manifold, so `IsFiberedManifold` is satisfiable;
* the sections for `f y = 0` and `f y = y²` are `1`-equivalent at `0`, and so have the same
  `1`-jet there, while the sections for `f y = 0` and `f y = y` have the same value at `0` and are
  not `1`-equivalent there;
* the `1`-jet at `0` of the section for `f y = y²` has source `0` and target `(0, 0)`;
* the tangent maps of a section and of `Prod.fst` compose to the identity.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.Manifold.FirstJetBundle

open _root_.Manifold
open scoped _root_.Manifold ContDiff

/-- The section `y ↦ (y, f y)` of `Prod.fst : ℝ × ℝ → ℝ` over the whole line, as a local section
at `x`. -/
noncomputable def graphSection (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    LocalSection 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) x where
  toFun y := (y, f y)
  domain := Set.univ
  isOpen_domain := isOpen_univ
  mem_domain := trivial
  contMDiffOn := (contDiff_id.prodMk hf).contMDiff.contMDiffOn
  proj_toFun _ _ := rfl

/-- `Prod.fst : ℝ × ℝ → ℝ` is a fibered manifold, with base and fibers of dimension `1`. -/
theorem isFiberedManifold_fst :
    IsFiberedManifold 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) where
  t2Space_base := inferInstance
  t2Space_total := inferInstance
  separableSpace_base := inferInstance
  separableSpace_total := inferInstance
  isManifold_base := inferInstance
  isManifold_total := inferInstance
  boundaryless_base := inferInstance
  boundaryless_total := inferInstance
  finiteDimensional_base := inferInstance
  finiteDimensional_total := inferInstance
  one_le_finrank_base := by simp
  finrank_base_lt_finrank_total := by simp [Module.finrank_prod]
  isSubmersion := IsSubmersionOfComplement.isSubmersion (F := ℝ) fun x =>
    IsSubmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
      (OpenPartialHomeomorph.refl (ℝ × ℝ)) (OpenPartialHomeomorph.refl ℝ) trivial trivial
      (by simpa using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) x)
      (by simpa using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ)) (n := ∞) x.1)
      (by simp) (by intro p _; simp)
  surjective y := ⟨(y, 0), rfl⟩

-- The derivative at `0` of `y ↦ (y, f y)` is `v ↦ v • (1, c)` when `c` is the derivative of `f`.
private theorem fderiv_graphSection (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {c : ℝ}
    (hc : HasDerivAt f c 0) :
    fderiv ℝ (graphSection f hf 0).toFun 0 =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((1 : ℝ), c) :=
  ((hasDerivAt_id (0 : ℝ)).prodMk hc).hasFDerivAt.fderiv

/-- The sections for `f y = 0` and `f y = y²` are `1`-equivalent at `0`. -/
theorem oneEquivalent_zero_sq :
    (graphSection (fun _ => 0) contDiff_const 0).OneEquivalent
      (graphSection (fun y => y ^ 2) (contDiff_id.pow 2) 0) := by
  refine ⟨show ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ) ^ 2) by simp, ?_⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv,
    fderiv_graphSection _ _ (c := 0) (by simpa using hasDerivAt_pow 2 (0 : ℝ)),
    fderiv_graphSection _ _ (hasDerivAt_const (0 : ℝ) (0 : ℝ))]
  exact ContinuousLinearMap.ext fun _ => rfl

/-- So they have the same `1`-jet at `0`. -/
example :
    (graphSection (fun _ => 0) contDiff_const 0).jet =
      (graphSection (fun y => y ^ 2) (contDiff_id.pow 2) 0).jet :=
  LocalSection.jet_eq_jet_iff.2 oneEquivalent_zero_sq

/-- The sections for `f y = 0` and `f y = y` have the same value `(0, 0)` at `0`, and are not
`1`-equivalent there: their tangent maps send `1` to `(1, 0)` and to `(1, 1)`. -/
theorem not_oneEquivalent_zero_id :
    (graphSection (fun _ => 0) contDiff_const 0).toFun 0 =
        (graphSection (fun y => y) contDiff_id 0).toFun 0 ∧
      ¬ (graphSection (fun _ => 0) contDiff_const 0).OneEquivalent
        (graphSection (fun y => y) contDiff_id 0) := by
  refine ⟨rfl, fun h => ?_⟩
  have h1 := DFunLike.congr_fun h.2 (1 : ℝ)
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h1
  have h2 : fderiv ℝ (graphSection (fun y => y) contDiff_id 0).toFun 0 1 =
      fderiv ℝ (graphSection (fun _ => 0) contDiff_const 0).toFun 0 1 := h1
  rw [fderiv_graphSection (fun y => y) contDiff_id (hasDerivAt_id' (0 : ℝ)),
    fderiv_graphSection _ _ (hasDerivAt_const (0 : ℝ) (0 : ℝ))] at h2
  simp at h2

/-- The `1`-jet at `0` of the section for `f y = y²` has source `0` and target `(0, 0)`. -/
example :
    (graphSection (fun y => y ^ 2) (contDiff_id.pow 2) 0).jet.sourceProj = 0 ∧
      (graphSection (fun y => y ^ 2) (contDiff_id.pow 2) 0).jet.targetProj = (0, 0) :=
  ⟨rfl, show ((0 : ℝ), (0 : ℝ) ^ 2) = (0, 0) by simp⟩

/-- The tangent map of `Prod.fst` undoes the tangent map of a section. -/
example (v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst ((graphSection (fun y => y) contDiff_id 0).toFun 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (graphSection (fun y => y) contDiff_id 0).toFun 0 v) = v :=
  LocalSection.mfderiv_proj_mfderiv isFiberedManifold_fst _ v

/-- The first prolongation of the section for `f y = y` over the whole line lies over `x` and
over `(x, x)`. -/
example (x : Set.univ) :
    (FirstJetBundle.prolongation (IE := 𝓘(ℝ, ℝ × ℝ)) (IM := 𝓘(ℝ, ℝ)) (π := Prod.fst)
        (fun y : ℝ => (y, y)) isOpen_univ (contDiff_id.prodMk contDiff_id).contMDiff.contMDiffOn
        (fun _ _ => rfl) x).sourceProj = x ∧
      (FirstJetBundle.prolongation (IE := 𝓘(ℝ, ℝ × ℝ)) (IM := 𝓘(ℝ, ℝ)) (π := Prod.fst)
        (fun y : ℝ => (y, y)) isOpen_univ (contDiff_id.prodMk contDiff_id).contMDiff.contMDiffOn
        (fun _ _ => rfl) x).targetProj = ((x : ℝ), (x : ℝ)) :=
  ⟨rfl, rfl⟩

end MathlibExtTest.Geometry.Manifold.FirstJetBundle
