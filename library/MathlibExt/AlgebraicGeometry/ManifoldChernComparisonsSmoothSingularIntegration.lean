/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
import MathlibExt.AlgebraicGeometry.AnalyticCurrentsCurrentDifferentialTheory
import MathlibExt.AlgebraicGeometry.AnalyticCyclePairingsPullbackTheory
import MathlibExt.AlgebraicTopology.SingularHomology.SingularSubdivision.QuasiIso
import MathlibExt.Analysis.Calculus.DifferentialForm.PoincareLemma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.BigOperators
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The de Rham theorem for integration over smooth singular simplices

On a second-countable Hausdorff smooth manifold, the cochain map that integrates global smooth
forms over smooth singular simplices, from the native de Rham complex to the real smooth singular
cochains, is a quasi-isomorphism.

Every source operation uses the actual smooth simplex, native chain/dual
cochain map and fixed parameter integral. The proof is independent of metric existence and
nonabelian Hodge correspondence.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Set MeasureTheory Limits MonoidalCategory
open AlgebraicTopology
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open scoped Manifold ContDiff Simplicial Topology

namespace MathlibExt.AlgebraicGeometry.SmoothSingularDeRham

section Forms

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {p : ℕ}

/-- The value of a global form at a point, as an alternating form on the model space. -/
private def valAt (η : GlobalForms ℝ (Coordinates n) M p) (x : M) :
    Coordinates n [⋀^Fin p]→L[ℝ] ℝ :=
  η.val ⟨x, Opens.mem_top x⟩

private lemma form_ext {η η' : GlobalForms ℝ (Coordinates n) M p}
    (h : ∀ x, valAt η x = valAt η' x) : η = η' :=
  Subtype.ext (funext fun x => h x)

private lemma valAt_eq (η : GlobalForms ℝ (Coordinates n) M p) :
    valAt η = fun x => η.val ⟨x, Opens.mem_top x⟩ := rfl

private lemma valAt_add (η η' : GlobalForms ℝ (Coordinates n) M p) (x : M) :
    valAt (η + η') x = valAt η x + valAt η' x := rfl

private lemma valAt_sub (η η' : GlobalForms ℝ (Coordinates n) M p) (x : M) :
    valAt (η - η') x = valAt η x - valAt η' x := rfl

/-- The expression of a family of alternating forms on `M` in the chart at `a`. -/
private def inChart (β : M → Coordinates n [⋀^Fin p]→L[ℝ] ℝ) (a : M) (z : Coordinates n) :
    Coordinates n [⋀^Fin p]→L[ℝ] ℝ :=
  (β ((chartAt (Coordinates n) a).symm z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) (chartAt (Coordinates n) a).symm z)

private lemma chartDomain_top (a : M) :
    chartDomain ℝ (Coordinates n) M ⊤ a = (chartAt (Coordinates n) a).target := by
  simp [chartDomain, mfld_simps]

private lemma chartForm_eq (α : RoughForm ℝ (Coordinates n) M ⊤ p) {a : M} {z : Coordinates n}
    (hz : z ∈ (chartAt (Coordinates n) a).target) :
    chartForm ℝ (Coordinates n) M α a z = inChart (fun x => α ⟨x, Opens.mem_top x⟩) a z := by
  rw [chartForm, dite_eq_left (chartDomain_top (n := n) a ▸ hz)]
  rfl

private lemma contDiffAt_inChart (η : GlobalForms ℝ (Coordinates n) M p) {a : M} {z : Coordinates n}
    (hz : z ∈ (chartAt (Coordinates n) a).target) : ContDiffAt ℝ ∞ (inChart (valAt η) a) z := by
  have hn := (chartAt (Coordinates n) a).open_target.mem_nhds hz
  have h := η.property a
  rw [chartDomain_top] at h
  exact (h.contDiffAt hn).congr_of_eventuallyEq
    (Filter.eventually_of_mem hn fun w hw => (chartForm_eq η.val hw).symm)

/-- A global form from its values. -/
private def mkForm (β : M → Coordinates n [⋀^Fin p]→L[ℝ] ℝ)
    (h : ∀ a, ∀ z ∈ (chartAt (Coordinates n) a).target, ContDiffAt ℝ ∞ (inChart β a) z) :
    GlobalForms ℝ (Coordinates n) M p :=
  ⟨fun x => β x, fun a => by
    rw [chartDomain_top]
    exact fun z hz => (h a z hz).contDiffWithinAt.congr (fun w hw => chartForm_eq _ hw)
      (chartForm_eq _ hz)⟩

private lemma valAt_mkForm (β : M → Coordinates n [⋀^Fin p]→L[ℝ] ℝ) (h) (x : M) :
    valAt (mkForm β h) x = β x := rfl

/-- Families that agree near a point have the same chart expression near its coordinates. -/
private lemma inChart_eventuallyEq {β γ : M → Coordinates n [⋀^Fin p]→L[ℝ] ℝ} {a : M}
    {z : Coordinates n} (hz : z ∈ (chartAt (Coordinates n) a).target)
    (h : β =ᶠ[𝓝 ((chartAt (Coordinates n) a).symm z)] γ) :
    inChart β a =ᶠ[𝓝 z] inChart γ a := by
  filter_upwards [((chartAt (Coordinates n) a).continuousAt_symm hz).eventually h] with w hw
  rw [inChart, inChart, hw]

/-- Smoothness is local: it suffices to agree with a global form near each point. -/
private lemma contDiffAt_inChart_of_local {β : M → Coordinates n [⋀^Fin p]→L[ℝ] ℝ}
    (h : ∀ x, ∃ η : GlobalForms ℝ (Coordinates n) M p, β =ᶠ[𝓝 x] valAt η) (a : M)
    (z : Coordinates n) (hz : z ∈ (chartAt (Coordinates n) a).target) :
    ContDiffAt ℝ ∞ (inChart β a) z := by
  obtain ⟨η, hη⟩ := h ((chartAt (Coordinates n) a).symm z)
  exact (contDiffAt_inChart η hz).congr_of_eventuallyEq (inChart_eventuallyEq hz hη)

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

/-- A form is determined at `x` by its expression in a chart around `x`. -/
private lemma eq_of_inChart_eq {β γ : M → Coordinates n [⋀^Fin p]→L[ℝ] ℝ} {a x : M}
    (hx : x ∈ (chartAt (Coordinates n) a).source)
    (h : inChart β a (chartAt (Coordinates n) a x) = inChart γ a (chartAt (Coordinates n) a x)) :
    β x = γ x := by
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, Coordinates n))
    (x := a) (y := x) (by simpa only [extChartAt_source] using hx)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  have key (δ : M → Coordinates n [⋀^Fin p]→L[ℝ] ℝ) (v : Fin p → Coordinates n) :
      δ x v = inChart δ a (chartAt (Coordinates n) a x) (fun i =>
        mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) (chartAt (Coordinates n) a) x (v i)) := by
    rw [inChart, (chartAt (Coordinates n) a).left_inv hx]
    exact congrArg (δ x) (funext fun i => (DFunLike.congr_fun hinv (v i)).symm)
  ext v
  rw [key β, key γ, h]

/-- The product of a smooth function and a smooth form. -/
private def smulForm (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ f)
    (η : GlobalForms ℝ (Coordinates n) M p) : GlobalForms ℝ (Coordinates n) M p :=
  mkForm (fun x => f x • valAt η x) fun a _ hz =>
    ((hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, Coordinates n)) (n := ∞)
      (x := a))).contDiffOn.contDiffAt
        ((chartAt (Coordinates n) a).open_target.mem_nhds hz)).smul (contDiffAt_inChart η hz)

variable [ExteriorTheory ℝ (Coordinates n) M]

/-- In every chart the exterior derivative is that of the model space. -/
private lemma inChart_d (η : GlobalForms ℝ (Coordinates n) M p) {a : M} {z : Coordinates n}
    (hz : z ∈ (chartAt (Coordinates n) a).target) :
    inChart (valAt (d ℝ (Coordinates n) M p η)) a z = extDeriv (inChart (valAt η) a) z := by
  rw [valAt_eq, ← chartForm_eq _ hz,
    WantedExt.AlgebraicGeometry.AnalyticCurrentsWanted.chart_derivative n p M η a z
      (chartDomain_top (n := n) a ▸ hz)]
  exact Filter.EventuallyEq.extDeriv_eq (Filter.eventually_of_mem
    ((chartAt (Coordinates n) a).open_target.mem_nhds hz) fun w hw => chartForm_eq η.val hw)

/-- The exterior derivative is local. -/
private lemma d_congr {η η' : GlobalForms ℝ (Coordinates n) M p} {x : M}
    (h : valAt η =ᶠ[𝓝 x] valAt η') :
    valAt (d ℝ (Coordinates n) M p η) x = valAt (d ℝ (Coordinates n) M p η') x := by
  have hs := mem_chart_source (Coordinates n) x
  have ht := (chartAt (Coordinates n) x).map_source hs
  refine eq_of_inChart_eq hs ?_
  rw [inChart_d _ ht, inChart_d _ ht]
  refine (inChart_eventuallyEq ht ?_).extDeriv_eq
  rwa [(chartAt (Coordinates n) x).left_inv hs]

/-- A constant function as a closed `0`-form. -/
private lemma exists_const_form (r : ℝ) : ∃ κ : GlobalForms ℝ (Coordinates n) M 0,
    (∀ x, valAt κ x 0 = r) ∧ d ℝ (Coordinates n) M 0 κ = 0 := by
  have hc (a : M) : inChart (fun _ : M => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (Coordinates n) (Fin 0) r) a = fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (Coordinates n) (Fin 0) r := rfl
  refine ⟨mkForm (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (Coordinates n) (Fin 0) r)
    fun a z _ => hc a ▸ contDiffAt_const, fun _ => rfl, form_ext fun x => ?_⟩
  have hs := mem_chart_source (Coordinates n) x
  refine eq_of_inChart_eq hs ?_
  rw [inChart_d _ ((chartAt (Coordinates n) x).map_source hs)]
  refine (congrArg (extDeriv · _) (hc x)).trans
    ((extDeriv_constOfIsEmpty (fun _ : Coordinates n => r) _).trans ?_)
  ext v
  simp
  rfl

omit [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M] in
private lemma valAt_sum {ι : Type*} (s : Finset ι) (η : ι → GlobalForms ℝ (Coordinates n) M p)
    (x : M) : valAt (∑ i ∈ s, η i) x = ∑ i ∈ s, valAt (η i) x :=
  map_sum (AddMonoidHom.mk' (fun η : GlobalForms ℝ (Coordinates n) M p => valAt η x)
    fun η η' => valAt_add η η' x) η s

omit [ExteriorTheory ℝ (Coordinates n) M] in
/-- The pullback of a form along a smooth map to the model space is smooth. -/
private lemma contDiffAt_inChart_pullback {f : M → Coordinates n}
    (hf : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) ∞ f) {C : Set (Coordinates n)}
    (hC : IsOpen C) (hfC : ∀ x, f x ∈ C)
    {β : Coordinates n → Coordinates n [⋀^Fin p]→L[ℝ] ℝ} (hβ : ContDiffOn ℝ ∞ β C) (a : M)
    (z : Coordinates n) (hz : z ∈ (chartAt (Coordinates n) a).target) :
    ContDiffAt ℝ ∞ (inChart (fun x => (β (f x)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) f x)) a) z := by
  have hs {w : Coordinates n} (hw : w ∈ (chartAt (Coordinates n) a).target) :
      ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) ∞ (chartAt (Coordinates n) a).symm w :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt (Coordinates n) a).open_target.mem_nhds hw)
  have hF : ContDiffAt ℝ ∞ (f ∘ (chartAt (Coordinates n) a).symm) z :=
    ((hf _).comp z (hs hz)).contDiffAt
  refine (MathlibExt.AlgebraicGeometry.AnalyticCyclePairings.smoothPrecomp n n p _ _ z
    (((hβ.contDiffAt (hC.mem_nhds (hfC _))).comp z hF)) (hF.fderiv_right (by simp))
      ).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Coordinates n) a).open_target.mem_nhds hz] with w hw
  have hd := mfderiv_comp w ((hf _).mdifferentiableAt (by simp))
    ((hs hw).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  exact (congrArg (fun L : Coordinates n →L[ℝ] Coordinates n =>
    (β (f ((chartAt (Coordinates n) a).symm w))).compContinuousLinearMap L) hd).symm

variable [T2Space M] [SecondCountableTopology M]

omit [ExteriorTheory ℝ (Coordinates n) M] in
/-- A smooth function that is `1` near one closed set and `0` near a disjoint one. -/
private lemma exists_cutoff {A B : Set M} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ (f : M → ℝ) (V W : Set M), ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ f ∧ IsOpen V ∧
      IsOpen W ∧ A ⊆ V ∧ B ⊆ W ∧ (∀ x ∈ V, f x = 1) ∧ (∀ x ∈ W, f x = 0) ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Coordinates n) M
  obtain ⟨f, h0, h1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    𝓘(ℝ, Coordinates n) hB hA hAB.symm
  obtain ⟨W, hW, hBW, h0⟩ := eventually_nhdsSet_iff_exists.1 h0
  obtain ⟨V, hV, hAV, h1⟩ := eventually_nhdsSet_iff_exists.1 h1
  exact ⟨f, V, W, f.contMDiff, hV, hW, hAV, hBW, h1, h0, hf⟩

omit [ExteriorTheory ℝ (Coordinates n) M] in
/-- Two forms glue along disjoint closed sets, without change where they agree. -/
private lemma exists_glue (η₁ η₂ : GlobalForms ℝ (Coordinates n) M p) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ (η : GlobalForms ℝ (Coordinates n) M p) (V W : Set M), IsOpen V ∧ IsOpen W ∧
      A ⊆ V ∧ B ⊆ W ∧ Disjoint V W ∧ (∀ x ∈ V, valAt η x = valAt η₁ x) ∧
      (∀ x ∈ W, valAt η x = valAt η₂ x) ∧
      ∀ x, valAt η₁ x = valAt η₂ x → valAt η x = valAt η₁ x := by
  obtain ⟨f, V, W, hf, hV, hW, hAV, hBW, h1, h0, -⟩ :=
    exists_cutoff (n := n) hA hB hAB
  have key (x : M) : valAt (η₂ + smulForm f hf (η₁ - η₂)) x =
      valAt η₂ x + f x • (valAt η₁ x - valAt η₂ x) := rfl
  refine ⟨η₂ + smulForm f hf (η₁ - η₂), V, W, hV, hW, hAV, hBW,
    Set.disjoint_left.2 fun x hx hx' => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact one_ne_zero ((h1 x hx).symm.trans (h0 x hx'))
  · rw [key, h1 x hx, one_smul, add_sub_cancel]
  · rw [key, h0 x hx, zero_smul, add_zero]
  · rw [key, hx, sub_self, smul_zero, add_zero]

omit [ExteriorTheory ℝ (Coordinates n) M] in
/-- A locally finite family of forms on disjoint open sets glues near closed subsets. -/
private lemma exists_glue_family (η : ℕ → GlobalForms ℝ (Coordinates n) M p) {K U : ℕ → Set M}
    (hK : ∀ i, IsClosed (K i)) (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, K i ⊆ U i)
    (hd : Pairwise (Function.onFun Disjoint U)) (hlf : LocallyFinite U) :
    ∃ (θ : GlobalForms ℝ (Coordinates n) M p) (V : ℕ → Set M), (∀ i, IsOpen (V i)) ∧
      (∀ i, K i ⊆ V i) ∧ (∀ i, V i ⊆ U i) ∧ ∀ i, ∀ x ∈ V i, valAt θ x = valAt (η i) x := by
  choose f V W hf hV hW hKV hUW h1 h0 h01 using fun i => exists_cutoff (n := n) (hK i)
    (hU i).isClosed_compl (disjoint_compl_right_iff_subset.2 (hKU i))
  have hz {i : ℕ} {x : M} (hx : x ∉ U i) : f i x • valAt (η i) x = 0 := by
    rw [h0 i x (hUW i hx), zero_smul]
  refine ⟨mkForm (fun x => ∑ᶠ i, f i x • valAt (η i) x) (contDiffAt_inChart_of_local fun x => ?_),
    fun i => V i ∩ U i, fun i => (hV i).inter (hU i), fun i => subset_inter (hKV i) (hKU i),
    fun i => inter_subset_right, fun i x hx => ?_⟩
  · obtain ⟨t, ht, hfin⟩ := hlf x
    refine ⟨∑ i ∈ hfin.toFinset, smulForm (f i) (hf i) (η i), ?_⟩
    filter_upwards [ht] with y hy
    rw [valAt_sum]
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finite.coe_toFinset]
    exact ⟨y, not_not.1 fun h => hi (hz h), hy⟩
  · rw [valAt_mkForm, finsum_eq_single _ i fun j hj => hz fun hj' =>
      Set.disjoint_left.1 (hd hj) hj' hx.2, h1 i x hx.1, one_smul]

/-- **The Poincaré lemma near a convex compact set of a chart.** -/
private lemma exists_primitive (a : M) {Q C : Set (Coordinates n)} (hQ : IsCompact Q)
    (hQc : Convex ℝ Q) (hC : IsOpen C) (hQC : Q ⊆ C) (hCt : C ⊆ (chartAt (Coordinates n) a).target)
    (α : GlobalForms ℝ (Coordinates n) M (p + 1))
    (hα : ∀ z ∈ C, valAt (d ℝ (Coordinates n) M (p + 1) α)
      ((chartAt (Coordinates n) a).symm z) = 0) :
    ∃ (η : GlobalForms ℝ (Coordinates n) M p) (C' : Set (Coordinates n)), IsOpen C' ∧
      Convex ℝ C' ∧ Q ⊆ C' ∧ C' ⊆ C ∧ ∀ z ∈ C', valAt (d ℝ (Coordinates n) M p η)
        ((chartAt (Coordinates n) a).symm z) = valAt α ((chartAt (Coordinates n) a).symm z) := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, ∅, isOpen_empty, convex_empty, subset_rfl, empty_subset _, fun _ h => h.elim⟩
  obtain ⟨δ, hδ, hδC⟩ := hQ.exists_thickening_subset_open hC hQC
  have hC₁ : Convex ℝ (Metric.thickening δ Q) := hQc.thickening δ
  have hcC : c ∈ Metric.thickening δ Q := Metric.self_subset_thickening hδ Q hc
  have hst : Metric.cthickening (δ / 2) Q ⊆ Metric.thickening δ Q :=
    Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) Q
  -- a primitive in the chart
  have hαs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (inChart (valAt α) a) (Metric.thickening δ Q) :=
    fun z hz => (contDiffAt_inChart α (hCt (hδC hz))).contDiffWithinAt
  obtain ⟨β, hβ, hdβ⟩ := (hC₁.starConvex hcC).exists_contDiffOn_extDeriv_eq_of_extDeriv_eq_zero
    Metric.isOpen_thickening le_top hαs fun z hz => by
      rw [← inChart_d α (hCt (hδC hz)), inChart, hα z (hδC hz)]
      rfl
  -- a map to the model space that is the chart near the smaller neighbourhood
  have hK : IsCompact ((chartAt (Coordinates n) a).symm '' Metric.cthickening (δ / 2) Q) :=
    (hQ.cthickening).image_of_continuousOn
      ((chartAt (Coordinates n) a).continuousOn_symm.mono ((hst.trans hδC).trans hCt))
  have hV : IsOpen ((chartAt (Coordinates n) a).symm '' Metric.thickening δ Q) :=
    (chartAt (Coordinates n) a).isOpen_image_symm_of_subset_target Metric.isOpen_thickening
      (hδC.trans hCt)
  obtain ⟨ρ, V, W, hρ, hVo, hWo, hKV, hVW, h1, h0, h01⟩ := exists_cutoff (n := n) hK.isClosed
    hV.isClosed_compl (disjoint_compl_right_iff_subset.2 (image_mono hst))
  let f : M → Coordinates n := fun x => c + ρ x • (chartAt (Coordinates n) a x - c)
  have hf : ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) ∞ f := by
    intro x
    by_cases hx : x ∈ W
    · refine contMDiffAt_const (c := c) |>.congr_of_eventuallyEq ?_
      filter_upwards [hWo.mem_nhds hx] with y hy
      simp only [f, h0 y hy, zero_smul, add_zero]
    · have hx' : x ∈ (chartAt (Coordinates n) a).source := by
        obtain ⟨z, hz, rfl⟩ := not_not.1 fun h => hx (hVW h)
        exact (chartAt (Coordinates n) a).map_target (hCt (hδC hz))
      have hch := (contMDiffOn_chart (I := 𝓘(ℝ, Coordinates n)) (n := ∞) (x := a)).contMDiffAt
        ((chartAt (Coordinates n) a).open_source.mem_nhds hx')
      exact contMDiffAt_const.add ((hρ x).smul (hch.sub contMDiffAt_const))
  have hfC (x : M) : f x ∈ Metric.thickening δ Q := by
    by_cases hx : x ∈ W
    · simpa only [f, h0 x hx, zero_smul, add_zero] using hcC
    · obtain ⟨z, hz, rfl⟩ := not_not.1 fun h => hx (hVW h)
      simp only [f]
      rw [(chartAt (Coordinates n) a).right_inv (hCt (hδC hz))]
      exact hC₁.add_smul_sub_mem hcC hz (h01 _)
  refine ⟨mkForm _ (contDiffAt_inChart_pullback hf Metric.isOpen_thickening hfC hβ),
    Metric.thickening (δ / 2) Q, Metric.isOpen_thickening, hQc.thickening _,
    Metric.self_subset_thickening (half_pos hδ) Q,
    (Metric.thickening_subset_cthickening _ _).trans (hst.trans hδC), fun z hz => ?_⟩
  have hsub : Metric.thickening (δ / 2) Q ⊆ Metric.thickening δ Q :=
    (Metric.thickening_subset_cthickening _ _).trans hst
  have hzt := hCt (hδC (hsub hz))
  refine eq_of_inChart_eq (a := a) ((chartAt (Coordinates n) a).map_target hzt) ?_
  rw [(chartAt (Coordinates n) a).right_inv hzt, inChart_d _ hzt, ← hdβ z (hsub hz)]
  refine Filter.EventuallyEq.extDeriv_eq ?_
  filter_upwards [Metric.isOpen_thickening.mem_nhds hz] with w hw
  have hwt := hCt (hδC (hsub hw))
  have hfw : f =ᶠ[𝓝 ((chartAt (Coordinates n) a).symm w)] chartAt (Coordinates n) a := by
    filter_upwards [hVo.mem_nhds (hKV (mem_image_of_mem _
      (Metric.thickening_subset_cthickening _ _ hw)))] with x hx
    simp only [f, h1 x hx, one_smul, add_sub_cancel]
  have hinv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Coordinates n))
    (x := a) (y := w) (by simpa only [mfld_simps] using hwt)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  have hfv : f ((chartAt (Coordinates n) a).symm w) = w :=
    hfw.self_of_nhds.trans ((chartAt (Coordinates n) a).right_inv hwt)
  have hdf := hfw.mfderiv_eq (I := 𝓘(ℝ, Coordinates n)) (I' := 𝓘(ℝ, Coordinates n))
  ext v
  change β (f ((chartAt (Coordinates n) a).symm w)) (fun i =>
    mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) f ((chartAt (Coordinates n) a).symm w)
      (mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) (chartAt (Coordinates n) a).symm w (v i))) =
    β w v
  rw [hfv]
  refine congrArg (β w) (funext fun i => ?_)
  rw [hdf]
  exact DFunLike.congr_fun hinv (v i)

end Forms

section Simplicial

variable {X Y : SSet.{0}} {p : ℕ}

/-- The coboundary of a real function on the simplices of a simplicial set. -/
private def coboundary (c : X _⦋p⦌ → ℝ) (σ : X _⦋p + 1⦌) : ℝ :=
  ∑ i : Fin (p + 2), (-1) ^ (i : ℕ) * c (X.δ i σ)

/-- The linear functional on real chains with prescribed values on the simplices. -/
private def dual (c : X _⦋p⦌ → ℝ) : (X.chainComplex (ModuleCat.of ℝ ℝ)).X p ⟶ ModuleCat.of ℝ ℝ :=
  Sigma.desc fun σ : X _⦋p⦌ => c σ • 𝟙 (ModuleCat.of ℝ ℝ)

private lemma ι_dual (c : X _⦋p⦌ → ℝ) (σ : X _⦋p⦌) :
    X.ιChainComplex σ ≫ dual c = c σ • 𝟙 (ModuleCat.of ℝ ℝ) :=
  Sigma.ι_comp_desc _ _

private lemma dual_apply (c : X _⦋p⦌ → ℝ) (σ : X _⦋p⦌) :
    (X.ιChainComplex σ ≫ dual c).hom (1 : ℝ) = c σ := by
  rw [ι_dual]
  exact mul_one (c σ)

private lemma eq_dual_iff {c : X _⦋p⦌ → ℝ}
    {ψ : (X.chainComplex (ModuleCat.of ℝ ℝ)).X p ⟶ ModuleCat.of ℝ ℝ} :
    ψ = dual c ↔ ∀ σ, (X.ιChainComplex σ ≫ ψ).hom (1 : ℝ) = c σ := by
  refine ⟨fun h σ => h ▸ dual_apply c σ, fun h => SSet.chainComplex_hom_ext fun σ => ?_⟩
  exact ModuleCat.hom_ext (LinearMap.ext_ring ((h σ).trans (dual_apply c σ).symm))

private lemma dual_injective {c c' : X _⦋p⦌ → ℝ} (h : dual c = dual c') : c = c' :=
  funext fun σ => (dual_apply c σ).symm.trans (h ▸ dual_apply c' σ)

private lemma d_dual (c : X _⦋p⦌ → ℝ) :
    (X.chainComplex (ModuleCat.of ℝ ℝ)).d (p + 1) p ≫ dual c = dual (coboundary c) := by
  rw [eq_dual_iff]
  intro σ
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul, LinearMap.smul_apply, dual_apply, zsmul_eq_mul]
  push_cast
  rfl

private lemma map_dual (f : X ⟶ Y) (c : Y _⦋p⦌ → ℝ) :
    (SSet.chainComplexMap f (ModuleCat.of ℝ ℝ)).f p ≫ dual c = dual fun σ => c (f.app _ σ) := by
  rw [eq_dual_iff]
  intro σ
  rw [SSet.ι_chainComplexMap_f_assoc, dual_apply]

private lemma dual_add (c c' : X _⦋p⦌ → ℝ) : dual c + dual c' = dual fun σ => c σ + c' σ := by
  rw [eq_dual_iff]
  intro σ
  rw [Preadditive.comp_add, ModuleCat.hom_add, LinearMap.add_apply, dual_apply, dual_apply]

private lemma dual_zero : dual (0 : X _⦋p⦌ → ℝ) = 0 := by
  rw [eq_comm, eq_dual_iff]
  intro σ
  rw [comp_zero]
  rfl

private lemma coboundary_coboundary (c : X _⦋p⦌ → ℝ) : coboundary (coboundary c) = 0 :=
  dual_injective <| by
    rw [← d_dual, ← d_dual, HomologicalComplex.d_comp_d_assoc, zero_comp, dual_zero]

/-- Homotopic simplicial maps pull a cocycle back to cochains that differ by a coboundary. -/
private lemma exists_cochain_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) {z : Y _⦋p + 1⦌ → ℝ}
    (hz : coboundary z = 0) :
    ∃ b : X _⦋p⦌ → ℝ, ∀ σ, z (f.app _ σ) = coboundary b σ + z (g.app _ σ) := by
  let h := H.chainComplexMap (ModuleCat.of ℝ ℝ)
  have hcomm := h.comm (p + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm
  have hb := eq_dual_iff.2 fun τ => rfl (a := (X.ιChainComplex τ ≫ h.hom p (p + 1) ≫ dual z).hom 1)
  have key := congrArg (· ≫ dual z) hcomm
  simp only [Preadditive.add_comp, Category.assoc, d_dual, hz, dual_zero, comp_zero, add_zero,
    map_dual] at key
  rw [hb, d_dual, dual_add] at key
  exact ⟨_, congrFun (dual_injective key)⟩

/-- Homotopic simplicial maps agree on closed `0`-cochains. -/
private lemma eq_of_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) {z : Y _⦋0⦌ → ℝ}
    (hz : coboundary z = 0) (σ : X _⦋0⦌) : z (f.app _ σ) = z (g.app _ σ) := by
  have hcomm := (H.chainComplexMap (ModuleCat.of ℝ ℝ)).comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at hcomm
  have key := congrArg (· ≫ dual z) hcomm
  simp only [Preadditive.add_comp, Category.assoc, d_dual, hz, dual_zero, comp_zero, zero_add,
    map_dual] at key
  exact congrFun (dual_injective key) σ

end Simplicial

section Basics

/-! ### Parameter simplices -/

private lemma isClosed_parameterDomain (p : ℕ) : IsClosed (standardParameterDomain p) := by
  have h (i : Fin p) : Continuous fun t : SimplexCoordinates p => t i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  rw [standardParameterDomain, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (h i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => h i) continuous_const)

/-- Each point of the parameter simplex comes from the topological simplex. -/
private lemma exists_coordinates {p : ℕ} {t : SimplexCoordinates p}
    (ht : t ∈ standardParameterDomain p) :
    ∃ x : SimplexCategory.toTop.{0}.obj ⦋p⦌, simplexCoordinates p x = t := by
  refine ⟨ULift.up
    { weights := Finsupp.equivFunOnFinite.symm (Fin.cons (1 - ∑ i, t i) t)
      nonneg := ?_
      total := ?_ }, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ht.2
    · simpa using ht.1 j
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
    simp
  · ext i
    simp [simplexCoordinates]

private lemma weights_zero {p : ℕ} (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) :
    x.down.weights 0 = 1 - ∑ i, simplexCoordinates p x i := by
  have h := x.down.total_of_fintype
  rw [Fin.sum_univ_succ] at h
  exact eq_sub_of_add_eq h

private lemma coordinates_mem {p : ℕ} (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) :
    simplexCoordinates p x ∈ standardParameterDomain p :=
  ⟨fun i => x.down.weights_nonneg i.succ,
    sub_nonneg.1 ((weights_zero x).symm ▸ x.down.weights_nonneg 0)⟩

private lemma continuous_coordinates (p : ℕ) : Continuous (simplexCoordinates p) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i =>
    (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) i.succ).comp continuous_uliftDown

/-! ### Smooth simplices and their cochains -/

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [SmoothSingularSource (n := n) (M := M)]

variable (n M) in
/-- The smooth singular `p`-simplices of `M`. -/
private abbrev Simplex (p : ℕ) : Type := (smoothSingularSet (n := n) (M := M)) _⦋p⦌

/-- The value of a smooth simplex at a point. -/
private def point {p : ℕ} (σ : Simplex n M p) (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) : M :=
  σ.val.down.hom x

/-- The image of a smooth simplex. -/
private def carrier {p : ℕ} (σ : Simplex n M p) : Set M := range (point σ)

private lemma simplex_ext {p : ℕ} {σ τ : Simplex n M p} (h : ∀ x, point σ x = point τ x) : σ = τ :=
  Subtype.ext (ULift.ext (TopCat.hom_ext (ContinuousMap.ext h)))

/-- A smooth simplex from a smooth map near the parameter simplex. -/
private def mkSimplex {p : ℕ} (f : SimplexCoordinates p → M) (N : Set (SimplexCoordinates p))
    (hN : IsOpen N) (hsub : standardParameterDomain p ⊆ N)
    (hf : ContMDiffOn 𝓘(ℝ, SimplexCoordinates p) 𝓘(ℝ, Coordinates n) ∞ f N) : Simplex n M p :=
  ⟨ULift.up (TopCat.ofHom ⟨fun x => f (simplexCoordinates p x),
    hf.continuousOn.comp_continuous (continuous_coordinates p) fun x => hsub (coordinates_mem x)⟩),
    ⟨⟨N, hN, hsub, f, hf, fun _ => rfl⟩⟩⟩

private lemma point_δ {p : ℕ} (i : Fin (p + 2)) (σ : Simplex n M (p + 1))
    (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) :
    point ((smoothSingularSet (n := n) (M := M)).δ i σ) x =
      point σ ((SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)).hom x) := rfl

private lemma carrier_δ {p : ℕ} (i : Fin (p + 2)) (σ : Simplex n M (p + 1)) :
    carrier ((smoothSingularSet (n := n) (M := M)).δ i σ) ⊆ carrier σ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (point_δ i σ x).symm⟩

private lemma carrier_nonempty {p : ℕ} (σ : Simplex n M p) : (carrier σ).Nonempty :=
  range_nonempty _

private lemma carrier_preconnected {p : ℕ} (σ : Simplex n M p) : IsPreconnected (carrier σ) :=
  isPreconnected_range σ.val.down.hom.continuous

private lemma coboundary_congr {p : ℕ} {c c' : Simplex n M p → ℝ} {σ : Simplex n M (p + 1)}
    (h : ∀ τ, carrier τ ⊆ carrier σ → c τ = c' τ) : coboundary c σ = coboundary c' σ :=
  Finset.sum_congr rfl fun i _ => by rw [h _ (carrier_δ i σ)]

private lemma coboundary_add {p : ℕ} (c c' : Simplex n M p → ℝ) (σ : Simplex n M (p + 1)) :
    coboundary (fun τ => c τ + c' τ) σ = coboundary c σ + coboundary c' σ := by
  simp only [coboundary, mul_add, Finset.sum_add_distrib]

private lemma coboundary_sub {p : ℕ} (c c' : Simplex n M p → ℝ) (σ : Simplex n M (p + 1)) :
    coboundary (fun τ => c τ - c' τ) σ = coboundary c σ - coboundary c' σ := by
  simp only [coboundary, mul_sub, Finset.sum_sub_distrib]

private lemma value_ext {p : ℕ} {α β : (smoothSingularCochains (n := n) (M := M) ℝ).X p}
    (h : ∀ σ, smoothCochainValue (n := n) ℝ p α σ = smoothCochainValue (n := n) ℝ p β σ) :
    α = β :=
  (eq_dual_iff.2 h).trans (eq_dual_iff.2 fun _ => rfl).symm

private lemma value_d {p : ℕ} (α : (smoothSingularCochains (n := n) (M := M) ℝ).X p) :
    smoothCochainValue (n := n) ℝ (p + 1)
      (((smoothSingularCochains (n := n) (M := M) ℝ).d p (p + 1)).hom α) =
      coboundary (smoothCochainValue (n := n) ℝ p α) := by
  have h : α = dual (smoothCochainValue (n := n) ℝ p α) := eq_dual_iff.2 fun _ => rfl
  have h' : ((smoothSingularCochains (n := n) (M := M) ℝ).d p (p + 1)).hom α =
      dual (coboundary (smoothCochainValue (n := n) ℝ p α)) := by
    rw [← d_dual]
    exact congrArg (((smoothSingularSet (n := n) (M := M)).chainComplex
      (ModuleCat.of ℝ ℝ)).d (p + 1) p ≫ ·) h
  rw [h']
  exact funext (dual_apply _)

/-- `z` is a coboundary on the smooth simplices in `U`; in degree `0` it vanishes on them. -/
private def IsCoboundaryOn (U : Set M) {p : ℕ} (z : Simplex n M p → ℝ) : Prop :=
  match p, z with
  | 0, z => ∀ σ, carrier σ ⊆ U → z σ = 0
  | _ + 1, z => ∃ b, ∀ σ, carrier σ ⊆ U → z σ = coboundary b σ

/-! ### Integration -/

/-- The integrals of a form over the smooth simplices. -/
private abbrev period {p : ℕ} (η : GlobalForms ℝ (Coordinates n) M p) : Simplex n M p → ℝ :=
  integrateSmoothSimplex (n := n) p η

private lemma map_mem_carrier {p : ℕ} (σ : Simplex n M p) (S : SmoothSimplexModel (n := n) p σ.val)
    {t : SimplexCoordinates p} (ht : t ∈ standardParameterDomain p) : S.map t ∈ carrier σ := by
  obtain ⟨x, rfl⟩ := exists_coordinates ht
  exact ⟨x, S.normalized x⟩

private lemma period_congr {p : ℕ} {η η' : GlobalForms ℝ (Coordinates n) M p} {σ : Simplex n M p}
    (h : ∀ x ∈ carrier σ, valAt η x = valAt η' x) :
    period η σ = period η' σ :=
  setIntegral_congr_fun (isClosed_parameterDomain p).measurableSet fun _ ht =>
    DFunLike.congr_fun (h _ (map_mem_carrier σ _ ht)) _

private lemma period_degree_zero (η : GlobalForms ℝ (Coordinates n) M 0) (σ : Simplex n M 0) {x : M}
    (hx : x ∈ carrier σ) : period η σ = valAt η x 0 := by
  have hdom : standardParameterDomain 0 = univ := eq_univ_of_forall fun t => by
    simp [standardParameterDomain]
  have hmem := map_mem_carrier σ (Classical.choice σ.property) (t := default) (by simp [hdom])
  have hpt : (Classical.choice σ.property).map default = x := by
    obtain ⟨y, hy⟩ := hmem
    obtain ⟨z, hz⟩ := hx
    rw [← hy, ← hz, Subsingleton.elim y z]
  rw [period, integrateSmoothSimplex, hdom, setIntegral_univ, volume_euclideanSpace_eq_dirac,
    integral_dirac]
  subst hpt
  exact congrArg (valAt η _) (funext fun i => Fin.elim0 i)

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

variable [ExteriorTheory ℝ (Coordinates n) M]

private lemma period_d (I : SingularIntegrationSource (n := n) (M := M)) {p : ℕ}
    (η : GlobalForms ℝ (Coordinates n) M p) :
    period (d ℝ (Coordinates n) M p η) = coboundary (period η) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.map.comm p (p + 1))) η
  have h' : smoothCochainValue (n := n) ℝ p ((I.map.f p).hom η) = period η :=
    funext (I.normalized p η)
  have hd : (realDeRhamComplex (n := n) (M := M)).d p (p + 1) =
      ModuleCat.ofHom (d ℝ (Coordinates n) M p) := by
    simp only [realDeRhamComplex, CochainComplex.of_d]
  rw [hd] at h
  rw [← h', ← value_d]
  funext σ
  rw [period, ← I.normalized]
  exact congrArg (smoothCochainValue (n := n) ℝ (p + 1) · σ) h.symm

private lemma period_add (I : SingularIntegrationSource (n := n) (M := M)) {p : ℕ}
    (η η' : GlobalForms ℝ (Coordinates n) M p) (σ : Simplex n M p) :
    period (η + η') σ = period η σ + period η' σ := by
  simp only [period, ← I.normalized]
  exact congrArg (smoothCochainValue (n := n) ℝ p · σ) (map_add (I.map.f p).hom η η')

private lemma period_sub (I : SingularIntegrationSource (n := n) (M := M)) {p : ℕ}
    (η η' : GlobalForms ℝ (Coordinates n) M p) (σ : Simplex n M p) :
    period (η - η') σ = period η σ - period η' σ := by
  rw [eq_sub_iff_add_eq, ← period_add I, sub_add_cancel]

end Basics

section Affine

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

/-- The affine map with prescribed values at the vertices, in parameter coordinates. -/
private def affineExt (a : Fin (p + 1) → F) (t : SimplexCoordinates p) : F :=
  (1 - ∑ i, t i) • a 0 + ∑ i, t i • a i.succ

private lemma contDiff_affineExt (a : Fin (p + 1) → F) : ContDiff ℝ ∞ (affineExt a) := by
  have h (i : Fin p) : ContDiff ℝ ∞ fun t : SimplexCoordinates p => t i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((contDiff_const.sub (ContDiff.sum fun i _ => h i)).smul contDiff_const).add
    (ContDiff.sum fun i _ => (h i).smul contDiff_const)

private lemma affineExt_coordinates (a : Fin (p + 1) → F) (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) :
    affineExt a (simplexCoordinates p x) = affineRealize a x.down := by
  rw [affineRealize_apply, Fin.sum_univ_succ, weights_zero]
  rfl

private lemma affineRealize_mem_Icc {a : Fin (p + 1) → ℝ} (h : ∀ i, a i ∈ Icc (0 : ℝ) 1)
    (x : Convexity.StdSimplex ℝ (Fin (p + 1))) : affineRealize a x ∈ Icc (0 : ℝ) 1 :=
  convexHull_min (range_subset_iff.2 h) (convex_Icc 0 1)
    (AlgebraicTopology.affineRealize_mem_convexHull a x)

end Affine

section Convex

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [SmoothSingularSource (n := n) (M := M)] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

/-- A smooth simplex moved towards `c` along segments of the chart at `a`, by the affine function
with values `w` at the vertices. -/
private lemma exists_straight (a : M) {C : Set (Coordinates n)} (hC : IsOpen C) (hc : Convex ℝ C)
    (hCt : C ⊆ (chartAt (Coordinates n) a).target) {c : Coordinates n} (hcC : c ∈ C) {p : ℕ}
    {σ : Simplex n M p} (hσ : carrier σ ⊆ (chartAt (Coordinates n) a).symm '' C)
    {w : Fin (p + 1) → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) :
    ∃ τ : Simplex n M p, carrier τ ⊆ (chartAt (Coordinates n) a).symm '' C ∧
      ∀ x, point τ x = (chartAt (Coordinates n) a).symm (chartAt (Coordinates n) a (point σ x) +
        affineRealize w x.down • (c - chartAt (Coordinates n) a (point σ x))) := by
  obtain ⟨S⟩ := σ.property
  let g : SimplexCoordinates p → Coordinates n := fun t =>
    chartAt (Coordinates n) a (S.map t) + affineExt w t • (c - chartAt (Coordinates n) a (S.map t))
  have hN : IsOpen (S.neighborhood ∩ S.map ⁻¹' (chartAt (Coordinates n) a).source) :=
    S.smooth.continuousOn.isOpen_inter_preimage S.open_neighborhood
      (chartAt (Coordinates n) a).open_source
  have hg : ContMDiffOn 𝓘(ℝ, SimplexCoordinates p) 𝓘(ℝ, Coordinates n) ∞ g
      (S.neighborhood ∩ S.map ⁻¹' (chartAt (Coordinates n) a).source) := by
    have h₁ : ContMDiffOn 𝓘(ℝ, SimplexCoordinates p) 𝓘(ℝ, Coordinates n) ∞
        (fun t => chartAt (Coordinates n) a (S.map t))
        (S.neighborhood ∩ S.map ⁻¹' (chartAt (Coordinates n) a).source) :=
      contMDiffOn_chart.comp (S.smooth.mono inter_subset_left) fun t ht => ht.2
    exact h₁.add ((contDiff_affineExt w).contMDiff.contMDiffOn.smul (contMDiffOn_const.sub h₁))
  have hmem {y : M} (hy : y ∈ (chartAt (Coordinates n) a).symm '' C) :
      y ∈ (chartAt (Coordinates n) a).source ∧ chartAt (Coordinates n) a y ∈ C := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨(chartAt (Coordinates n) a).map_target (hCt hz),
      ((chartAt (Coordinates n) a).right_inv (hCt hz)).symm ▸ hz⟩
  have hgx (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) : g (simplexCoordinates p x) =
      chartAt (Coordinates n) a (point σ x) +
        affineRealize w x.down • (c - chartAt (Coordinates n) a (point σ x)) := by
    simp only [g, affineExt_coordinates, point, S.normalized]
  have hgC (x : SimplexCategory.toTop.{0}.obj ⦋p⦌) : g (simplexCoordinates p x) ∈ C := by
    rw [hgx]
    exact hc.add_smul_sub_mem (hmem (hσ ⟨x, rfl⟩)).2 hcC (affineRealize_mem_Icc hw _)
  refine ⟨mkSimplex ((chartAt (Coordinates n) a).symm ∘ g) _
    (hg.continuousOn.isOpen_inter_preimage hN hC) (fun t ht => ?_)
    (contMDiffOn_chart_symm.comp (hg.mono inter_subset_left) fun t ht => hCt ht.2), ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_coordinates ht
    exact ⟨⟨S.contains ht, (hmem (hσ (map_mem_carrier σ S ht))).1⟩, hgC x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, hgC x, rfl⟩
  · exact congrArg (chartAt (Coordinates n) a).symm (hgx x)

omit [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] in
/-- The smooth simplices with image in `V`. -/
private def simplicesIn (V : Set M) : (smoothSingularSet (n := n) (M := M)).Subcomplex where
  obj m := {σ | carrier (p := m.unop.len) σ ⊆ V}
  map g σ hσ := by
    rintro _ ⟨x, rfl⟩
    exact hσ ⟨(SimplexCategory.toTop.{0}.map g.unop).hom x, rfl⟩

open Classical in
omit [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] in
/-- A cochain on the simplices in `V` extends to all smooth simplices. -/
private lemma exists_extension {V : Set M} {p : ℕ} (b : (simplicesIn (n := n) V).toSSet _⦋p⦌ → ℝ) :
    ∃ b' : Simplex n M p → ℝ, ∀ (σ : Simplex n M (p + 1)) (hσ : carrier σ ⊆ V),
      coboundary b' σ = coboundary b ⟨σ, hσ⟩ := by
  have h (τ : Simplex n M p) (hτ : carrier τ ⊆ V) : (if h : carrier τ ⊆ V then b ⟨τ, h⟩ else 0) =
      b ⟨τ, hτ⟩ := dite_eq_left hτ
  exact ⟨fun τ => if h : carrier τ ⊆ V then b ⟨τ, h⟩ else 0, fun σ hσ =>
    Finset.sum_congr rfl fun i _ =>
      congrArg (fun r : ℝ => (-1) ^ (i : ℕ) * r) (h _ ((carrier_δ i σ).trans hσ))⟩

/-- The affine weights on a simplex given by a simplex of `Δ[1]`. -/
private def vertexWeight {m : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj m)
    (i : Fin (m.unop.len + 1)) : ℝ :=
  if SSet.stdSimplex.asOrderHom s i = 1 then 1 else 0

private lemma vertexWeight_mem {m : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj m)
    (i : Fin (m.unop.len + 1)) : vertexWeight s i ∈ Icc (0 : ℝ) 1 := by
  rw [vertexWeight]
  split_ifs <;> simp

/-- The straight-line contraction on one simplex. -/
private def straight (a : M) {C : Set (Coordinates n)} (hC : IsOpen C) (hc : Convex ℝ C)
    (hCt : C ⊆ (chartAt (Coordinates n) a).target) {c : Coordinates n} (hcC : c ∈ C)
    {m : SimplexCategoryᵒᵖ}
    (σ : (simplicesIn (n := n) ((chartAt (Coordinates n) a).symm '' C)).toSSet.obj m)
    (s : (Δ[1] : SSet.{0}).obj m) :
    (simplicesIn (n := n) ((chartAt (Coordinates n) a).symm '' C)).toSSet.obj m :=
  ⟨(exists_straight a hC hc hCt hcC (p := m.unop.len) σ.property (vertexWeight_mem s)).choose,
    (exists_straight a hC hc hCt hcC (p := m.unop.len) σ.property
      (vertexWeight_mem s)).choose_spec.1⟩

private lemma point_straight (a : M) {C : Set (Coordinates n)} (hC : IsOpen C) (hc : Convex ℝ C)
    (hCt : C ⊆ (chartAt (Coordinates n) a).target) {c : Coordinates n} (hcC : c ∈ C)
    {m : SimplexCategoryᵒᵖ}
    (σ : (simplicesIn (n := n) ((chartAt (Coordinates n) a).symm '' C)).toSSet.obj m)
    (s : (Δ[1] : SSet.{0}).obj m) (x) :
    point (p := m.unop.len) (straight a hC hc hCt hcC σ s).val x =
      (chartAt (Coordinates n) a).symm
        (chartAt (Coordinates n) a (point (p := m.unop.len) σ.val x) +
          affineRealize (vertexWeight s) x.down •
            (c - chartAt (Coordinates n) a (point (p := m.unop.len) σ.val x))) :=
  (exists_straight a hC hc hCt hcC (p := m.unop.len) σ.property
    (vertexWeight_mem s)).choose_spec.2 x

/-- The straight-line contraction of the smooth simplices in a convex chart domain. -/
private def contraction (a : M) {C : Set (Coordinates n)} (hC : IsOpen C) (hc : Convex ℝ C)
    (hCt : C ⊆ (chartAt (Coordinates n) a).target) {c : Coordinates n} (hcC : c ∈ C) :
    (simplicesIn (n := n) ((chartAt (Coordinates n) a).symm '' C)).toSSet ⊗ Δ[1] ⟶
      (simplicesIn (n := n) ((chartAt (Coordinates n) a).symm '' C)).toSSet where
  app m := ↾fun q => straight a hC hc hCt hcC q.1 q.2
  naturality m m' g := by
    ext q
    refine Subtype.ext (simplex_ext (p := m'.unop.len) fun x => ?_)
    refine (point_straight a hC hc hCt hcC _ _ x).trans ?_
    refine Eq.trans ?_ (point_straight a hC hc hCt hcC q.1 q.2
      ((SimplexCategory.toTop.{0}.map g.unop).hom x)).symm
    have hw := DFunLike.congr_fun (affineRealize_comp_map (vertexWeight q.2)
      (SimplexCategory.Hom.toOrderHom g.unop)) x.down
    exact congrArg (fun r : ℝ => (chartAt (Coordinates n) a).symm
      (chartAt (Coordinates n) a (point (p := m.unop.len) q.1.val
        ((SimplexCategory.toTop.{0}.map g.unop).hom x)) + r • (c - chartAt (Coordinates n) a
          (point (p := m.unop.len) q.1.val ((SimplexCategory.toTop.{0}.map g.unop).hom x))))) hw

/-- The constant simplex. -/
private def constSimplex (p : ℕ) (y : M) : Simplex n M p :=
  mkSimplex (fun _ => y) univ isOpen_univ (subset_univ _) contMDiffOn_const

omit [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] in
private lemma constSimplex_δ {p : ℕ} (i : Fin (p + 2)) (y : M) :
    (smoothSingularSet (n := n) (M := M)).δ i (constSimplex (p + 1) y) = constSimplex p y :=
  simplex_ext fun _ => rfl

private lemma alternating_sum_add (p : ℕ) (r : ℝ) :
    ∑ i : Fin (p + 2), (-1 : ℝ) ^ (i : ℕ) * r + ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) * r = r := by
  rw [Fin.sum_univ_succ]
  simp [pow_succ]

/-- The contraction as a homotopy between its two ends. -/
private def contractionHomotopy (a : M) {C : Set (Coordinates n)} (hC : IsOpen C) (hc : Convex ℝ C)
    (hCt : C ⊆ (chartAt (Coordinates n) a).target) {c : Coordinates n} (hcC : c ∈ C) :
    SSet.Homotopy (SSet.ι₀ ≫ contraction a hC hc hCt hcC)
      (SSet.ι₁ ≫ contraction a hC hc hCt hcC) where
  h := contraction a hC hc hCt hcC
  h₀ := rfl
  h₁ := rfl
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

private lemma contraction_zero (a : M) {C : Set (Coordinates n)} (hC : IsOpen C) (hc : Convex ℝ C)
    (hCt : C ⊆ (chartAt (Coordinates n) a).target) {c : Coordinates n} (hcC : c ∈ C) {p : ℕ}
    (σ : (simplicesIn (n := n) ((chartAt (Coordinates n) a).symm '' C)).toSSet _⦋p⦌) :
    ((SSet.ι₀ ≫ contraction a hC hc hCt hcC).app _ σ).val = σ.val := by
  refine simplex_ext fun x =>
    (point_straight (m := op ⦋p⦌) a hC hc hCt hcC σ (SSet.ι₀.app (op ⦋p⦌) σ).2 x).trans ?_
  have hx : point σ.val x ∈ (chartAt (Coordinates n) a).source := by
    obtain ⟨z, hz, h⟩ := σ.property ⟨x, rfl⟩
    exact h ▸ (chartAt (Coordinates n) a).map_target (hCt hz)
  have hw : affineRealize (fun _ : Fin (p + 1) => (0 : ℝ)) x.down = 0 := by
    simp [affineRealize_apply]
  refine Eq.trans (congrArg (fun r : ℝ => (chartAt (Coordinates n) a).symm
    (chartAt (Coordinates n) a (point σ.val x) +
      r • (c - chartAt (Coordinates n) a (point σ.val x)))) hw) ?_
  rw [zero_smul, add_zero, (chartAt (Coordinates n) a).left_inv hx]

private lemma contraction_one (a : M) {C : Set (Coordinates n)} (hC : IsOpen C) (hc : Convex ℝ C)
    (hCt : C ⊆ (chartAt (Coordinates n) a).target) {c : Coordinates n} (hcC : c ∈ C) {p : ℕ}
    (σ : (simplicesIn (n := n) ((chartAt (Coordinates n) a).symm '' C)).toSSet _⦋p⦌) :
    ((SSet.ι₁ ≫ contraction a hC hc hCt hcC).app _ σ).val =
      constSimplex p ((chartAt (Coordinates n) a).symm c) := by
  refine simplex_ext fun x =>
    (point_straight (m := op ⦋p⦌) a hC hc hCt hcC σ (SSet.ι₁.app (op ⦋p⦌) σ).2 x).trans ?_
  have hw : affineRealize (fun _ : Fin (p + 1) => (1 : ℝ)) x.down = 1 := by
    simp [affineRealize_apply]
  refine Eq.trans (congrArg (fun r : ℝ => (chartAt (Coordinates n) a).symm
    (chartAt (Coordinates n) a (point σ.val x) +
      r • (c - chartAt (Coordinates n) a (point σ.val x)))) hw) ?_
  rw [one_smul, add_sub_cancel]
  rfl

/-- On a convex chart domain a closed `0`-cochain is constant. -/
private lemma exists_const_of_convex (a : M) {C : Set (Coordinates n)} (hC : IsOpen C)
    (hc : Convex ℝ C) (hCt : C ⊆ (chartAt (Coordinates n) a).target) (z : Simplex n M 0 → ℝ)
    (hz : ∀ σ, carrier σ ⊆ (chartAt (Coordinates n) a).symm '' C → coboundary z σ = 0) :
    ∃ r : ℝ, ∀ σ, carrier σ ⊆ (chartAt (Coordinates n) a).symm '' C → z σ = r := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hcC⟩
  · exact ⟨0, fun σ hσ => absurd ((carrier_nonempty σ).mono hσ) (by simp)⟩
  refine ⟨z (constSimplex 0 ((chartAt (Coordinates n) a).symm c)), fun σ hσ => ?_⟩
  have h := eq_of_homotopy (contractionHomotopy a hC hc hCt hcC) (z := fun τ => z τ.val)
    (funext fun τ => hz τ.val τ.property) ⟨σ, hσ⟩
  rwa [contraction_zero, contraction_one] at h

/-- On a convex chart domain a cocycle of positive degree is a coboundary. -/
private lemma isCoboundaryOn_of_convex (a : M) {C : Set (Coordinates n)} (hC : IsOpen C)
    (hc : Convex ℝ C) (hCt : C ⊆ (chartAt (Coordinates n) a).target) {p : ℕ}
    (z : Simplex n M (p + 1) → ℝ)
    (hz : ∀ σ, carrier σ ⊆ (chartAt (Coordinates n) a).symm '' C → coboundary z σ = 0) :
    IsCoboundaryOn ((chartAt (Coordinates n) a).symm '' C) z := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, hcC⟩
  · exact ⟨0, fun σ hσ => absurd ((carrier_nonempty σ).mono hσ) (by simp)⟩
  obtain ⟨b, hb⟩ := exists_cochain_homotopy (contractionHomotopy a hC hc hCt hcC)
    (z := fun τ => z τ.val) (funext fun τ => hz τ.val τ.property)
  set y := (chartAt (Coordinates n) a).symm c
  have hy : carrier (constSimplex (n := n) (p + 2) y) ⊆ (chartAt (Coordinates n) a).symm '' C := by
    rintro _ ⟨x, rfl⟩
    exact ⟨c, hcC, rfl⟩
  have hr : ∑ i : Fin (p + 3), (-1 : ℝ) ^ (i : ℕ) * z (constSimplex (p + 1) y) = 0 := by
    simpa only [coboundary, constSimplex_δ] using hz _ hy
  have hr' : ∑ i : Fin (p + 2), (-1 : ℝ) ^ (i : ℕ) * z (constSimplex (p + 1) y) =
      z (constSimplex (p + 1) y) := by
    have h := alternating_sum_add (p + 1) (z (constSimplex (p + 1) y))
    rwa [hr, zero_add] at h
  obtain ⟨b', hb'⟩ := exists_extension b
  refine ⟨fun τ => b' τ + z (constSimplex (p + 1) y), fun σ hσ => ?_⟩
  have h := hb ⟨σ, hσ⟩
  rw [contraction_zero, contraction_one] at h
  rw [coboundary_add, hb' σ hσ]
  exact h.trans (congrArg (coboundary b ⟨σ, hσ⟩ + ·) hr'.symm)

end Convex

section Subdivision

/-- The affine simplex with vertices `τ` in the standard simplex, followed by `σ`. -/
private def affineComp {X : TopCat.{0}} {p m : ℕ} (σ : (TopCat.toSSet.obj X) _⦋p⦌)
    (τ : Fin (m + 1) → ULift.{0} (Fin (p + 1) → ℝ)) (hτ : ∀ i, τ i ∈ liftedStdSimplex.{0} p) :
    (TopCat.toSSet.obj X) _⦋m⦌ :=
  (TopCat.toSSet.map (TopCat.toSSetTopHom X (op ⦋p⦌) σ)).app _
    ((TopCat.toSSet.map (liftedStdSimplexTopHom.{0} p)).app _
      ((realizeInNatTrans (liftedStdSimplex.{0} p) (convex_liftedStdSimplex.{0} p)).app _ ⟨τ, hτ⟩))

/-- Realising an affine chain and pushing it forward along `σ` gives a combination of the
simplices `affineComp σ τ`. -/
private lemma realize_mem_closure {X : TopCat.{0}} {p m : ℕ} (σ : (TopCat.toSSet.obj X) _⦋p⦌)
    {Y : Set (Fin (m + 1) → ULift.{0} (Fin (p + 1) → ℝ))}
    (hY : ∀ τ ∈ Y, ∀ i, τ i ∈ liftedStdSimplex.{0} p) {B : Set ((TopCat.toSSet.obj X) _⦋m⦌)}
    (hB : ∀ τ (hτ : τ ∈ Y), affineComp σ τ (hY τ hτ) ∈ B)
    {c : ModuleCat.of ℝ ℝ ⟶ (freemod (ModuleCat.of ℝ ℝ) (ULift.{0} (Fin (p + 1) → ℝ))).obj (op ⦋m⦌)}
    (hc : c ∈ chainSpan (ModuleCat.of ℝ ℝ) m Y) :
    c ≫ liftIn (ModuleCat.of ℝ ℝ) (liftedStdSimplex.{0} p) m ≫
      (realizeInChain (ModuleCat.of ℝ ℝ) (liftedStdSimplex.{0} p)
        (convex_liftedStdSimplex.{0} p)).f m ≫
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.toSSet.map (liftedStdSimplexTopHom.{0} p))).f m ≫
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.toSSet.map (TopCat.toSSetTopHom X (op ⦋p⦌) σ))).f m ∈
      AddSubgroup.closure ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) '' B) := by
  induction hc using AddSubgroup.closure_induction with
  | mem c hc =>
    obtain ⟨τ, hτ, rfl⟩ := hc
    refine AddSubgroup.subset_closure ⟨_, hB τ hτ, ?_⟩
    have h₁ : Sigma.ι (fun _ : Fin (m + 1) → ULift.{0} (Fin (p + 1) → ℝ) => ModuleCat.of ℝ ℝ) τ ≫
        liftIn (ModuleCat.of ℝ ℝ) (liftedStdSimplex.{0} p) m =
          (linSSetIn _ (liftedStdSimplex.{0} p)).ιChainComplex ⟨τ, hY τ hτ⟩ :=
      (liftIn_ι (ModuleCat.of ℝ ℝ) _ m τ).trans (dite_eq_left (hY τ hτ))
    have h₂ := realizeInChain_ι (ModuleCat.of ℝ ℝ) _ (convex_liftedStdSimplex.{0} p) m
      ⟨τ, hY τ hτ⟩
    symm
    calc _ = (Sigma.ι (fun _ : Fin (m + 1) → ULift.{0} (Fin (p + 1) → ℝ) => ModuleCat.of ℝ ℝ) τ ≫
          liftIn (ModuleCat.of ℝ ℝ) (liftedStdSimplex.{0} p) m) ≫ _ := (Category.assoc _ _ _).symm
      _ = _ := by rw [h₁, reassoc_of% h₂, SSet.ι_chainComplexMap_f_assoc,
        SSet.ι_chainComplexMap_f]; rfl
  | zero => simp only [zero_comp]; exact zero_mem _
  | add x y _ _ ihx ihy => simp only [Preadditive.add_comp]; exact add_mem ihx ihy
  | neg x _ ihx => simp only [Preadditive.neg_comp]; exact neg_mem ihx

/-- The span of a set of simplices is preserved by a map that preserves it on simplices. -/
private lemma comp_mem_closure {X : SSet.{0}} {p m : ℕ} {A : Set (X _⦋p⦌)} {B : Set (X _⦋m⦌)}
    {f : (X.chainComplex (ModuleCat.of ℝ ℝ)).X p ⟶ (X.chainComplex (ModuleCat.of ℝ ℝ)).X m}
    (hf : ∀ σ ∈ A, X.ιChainComplex σ ≫ f ∈ AddSubgroup.closure (X.ιChainComplex '' B))
    {c : ModuleCat.of ℝ ℝ ⟶ (X.chainComplex (ModuleCat.of ℝ ℝ)).X p}
    (hc : c ∈ AddSubgroup.closure (X.ιChainComplex '' A)) :
    c ≫ f ∈ AddSubgroup.closure (X.ιChainComplex '' B) := by
  induction hc using AddSubgroup.closure_induction with
  | mem c hc => obtain ⟨σ, hσ, rfl⟩ := hc; exact hf σ hσ
  | zero => rw [zero_comp]; exact zero_mem _
  | add x y _ _ ihx ihy => rw [Preadditive.add_comp]; exact add_mem ihx ihy
  | neg x _ ihx => rw [Preadditive.neg_comp]; exact neg_mem ihx

/-- A functional that vanishes on a set of simplices vanishes on their span. -/
private lemma comp_dual_eq_zero {X : SSet.{0}} {p : ℕ} {A : Set (X _⦋p⦌)} {z : X _⦋p⦌ → ℝ}
    (hz : ∀ σ ∈ A, z σ = 0) {c : ModuleCat.of ℝ ℝ ⟶ (X.chainComplex (ModuleCat.of ℝ ℝ)).X p}
    (hc : c ∈ AddSubgroup.closure (X.ιChainComplex '' A)) : c ≫ dual z = 0 := by
  induction hc using AddSubgroup.closure_induction with
  | mem c hc => obtain ⟨σ, hσ, rfl⟩ := hc; rw [ι_dual, hz σ hσ, zero_smul]
  | zero => rw [zero_comp]
  | add x y _ _ ihx ihy => rw [Preadditive.add_comp, ihx, ihy, add_zero]
  | neg x _ ihx => rw [Preadditive.neg_comp, ihx, neg_zero]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- The inclusion of the singular simplices of a subset. -/
private def incl (O : Set M) : TopCat.toSSet.obj (TopCat.of O) ⟶ nativeSingularSet (M := M) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

variable (n) in
/-- The singular simplices of `O` that are smooth in `M`. -/
private def smoothIn (O : Set M) (p : ℕ) : Set ((TopCat.toSSet.obj (TopCat.of O)) _⦋p⦌) :=
  {τ | IsSmoothSimplex (n := n) p ((incl O).app _ τ)}

/-- An affine simplex in the standard simplex, read in parameter coordinates, is the affine map
with the coordinates of its vertices. -/
private lemma affineExt_vertices {p m : ℕ} (τ : Fin (m + 1) → ULift.{0} (Fin (p + 1) → ℝ))
    (hτ : ∀ i, τ i ∈ liftedStdSimplex.{0} p) (y : SimplexCategory.toTop.{0}.obj ⦋m⦌) :
    affineExt (fun j => (WithLp.toLp 2 fun i : Fin p => (τ j).down i.succ : SimplexCoordinates p))
      (simplexCoordinates m y) = simplexCoordinates p ((liftedStdSimplexTopHom.{0} p).hom
        (affineRealizeIn (liftedStdSimplex.{0} p) (convex_liftedStdSimplex.{0} p) τ hτ
          y.down)) := by
  rw [affineExt_coordinates, affineRealize_apply]
  ext i
  have h : (affineRealize τ y.down).down = ∑ j, y.down.weights j • (τ j).down := by
    rw [affineRealize_apply]
    exact (map_sum (ULift.moduleEquiv (R := ℝ) (M := Fin (p + 1) → ℝ)) _ _)
  have h' : simplexCoordinates p ((liftedStdSimplexTopHom.{0} p).hom (affineRealizeIn
      (liftedStdSimplex.{0} p) (convex_liftedStdSimplex.{0} p) τ hτ y.down)) i =
        (affineRealize τ y.down).down i.succ := rfl
  rw [h', h]
  simp

private lemma affineComp_mem_smoothIn {O : Set M} {p m : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of O)) _⦋p⦌} (hσ : σ ∈ smoothIn n O p)
    (τ : Fin (m + 1) → ULift.{0} (Fin (p + 1) → ℝ)) (hτ : ∀ i, τ i ∈ liftedStdSimplex.{0} p) :
    affineComp σ τ hτ ∈ smoothIn n O m := by
  obtain ⟨S⟩ := hσ
  have hcont := contDiff_affineExt
    (fun j => (WithLp.toLp 2 fun i : Fin p => (τ j).down i.succ : SimplexCoordinates p))
  refine ⟨⟨_, S.open_neighborhood.preimage hcont.continuous, fun t ht => ?_, S.map ∘ affineExt _,
    S.smooth.comp hcont.contMDiff.contMDiffOn subset_rfl, fun y => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := exists_coordinates ht
    rw [mem_preimage, affineExt_vertices τ hτ]
    exact S.contains (coordinates_mem _)
  · rw [Function.comp_apply, affineExt_vertices τ hτ]
    exact S.normalized _

private lemma mem_stdSimplex_of_hull {p m : ℕ} {τ : Fin (m + 1) → ULift.{0} (Fin (p + 1) → ℝ)}
    (h : range τ ⊆ convexHull ℝ (range (liftedStdAffine.{0} p))) (i : Fin (m + 1)) :
    τ i ∈ liftedStdSimplex.{0} p :=
  convexHull_min (range_subset_iff.2 (liftedStdAffine_mem_liftedStdSimplex.{0} p))
    (convex_liftedStdSimplex.{0} p) (h (mem_range_self i))

/-- Iterated subdivision of a smooth simplex is a combination of smooth simplices. -/
private lemma iterate_mem_closure {O : Set M} {p : ℕ} (k : ℕ)
    {σ : (TopCat.toSSet.obj (TopCat.of O)) _⦋p⦌}
    (hσ : σ ∈ smoothIn n O p) :
    (TopCat.toSSet.obj (TopCat.of O)).ιChainComplex σ ≫
      (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) (TopCat.of O) k).f p ∈
      AddSubgroup.closure ((TopCat.toSSet.obj (TopCat.of O)).ιChainComplex '' smoothIn n O p) := by
  have h := realize_mem_closure σ (Y := subdivIterSimplices k (liftedStdAffine.{0} p))
    (fun τ hτ => mem_stdSimplex_of_hull hτ.1)
    (fun τ hτ => affineComp_mem_smoothIn hσ τ _)
    (subdivIter_mem_chainSpan (ModuleCat.of ℝ ℝ) p k (liftedStdAffine.{0} p))
  have h₁ := sigma_ι_genericSingSubdivIterULift (ModuleCat.of ℝ ℝ) p k (TopCat.of O) σ
  rw [univIterChainULift_eq] at h₁
  refine (congrArg (· ∈ _) (h₁.trans ?_)).mpr h
  simp only [Category.assoc]
  rfl

/-- The subdivision homotopy of a smooth simplex is a combination of smooth simplices. -/
private lemma homotopy_mem_closure {O : Set M} {p : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of O)) _⦋p⦌}
    (hσ : σ ∈ smoothIn n O p) :
    (TopCat.toSSet.obj (TopCat.of O)).ιChainComplex σ ≫
      genericSingHomotopyULift (ModuleCat.of ℝ ℝ) (TopCat.of O) p ∈
      AddSubgroup.closure
        ((TopCat.toSSet.obj (TopCat.of O)).ιChainComplex '' smoothIn n O (p + 1)) := by
  have h := realize_mem_closure σ (Y := hullSimplices (m := p + 1) (liftedStdAffine.{0} p))
    (fun τ hτ => mem_stdSimplex_of_hull hτ)
    (fun τ hτ => affineComp_mem_smoothIn hσ τ _)
    (homotopyOp_mem_chainSpan (ModuleCat.of ℝ ℝ) p (liftedStdAffine.{0} p))
  refine (congrArg (· ∈ _) ((genericSingHomotopyULift_ι _ _ p σ).trans ?_)).mpr h
  rw [univHomotopyULift]
  simp only [Category.assoc]
  rfl

end Subdivision

section Small

/-- Let `z` vanish on the simplices subordinate to an open cover, and let its coboundary vanish on
`A'`. If iterated subdivision keeps the simplices in `A` in the span of `A`, and the subdivision
homotopy sends them to the span of `A'`, then `z` is a coboundary on `A`. -/
private lemma exists_coboundary_of_small {X : TopCat.{0}} {W : Bool → Set X}
    (hW : ∀ b, IsOpen (W b)) (hcov : univ ⊆ ⋃ b, W b) {q : ℕ}
    {A : Set ((TopCat.toSSet.obj X) _⦋q + 1⦌)}
    {A' : Set ((TopCat.toSSet.obj X) _⦋q + 2⦌)} (z : (TopCat.toSSet.obj X) _⦋q + 1⦌ → ℝ)
    (hsmall : ∀ τ ∈ (subordinateCover W).obj (op ⦋q + 1⦌), z τ = 0)
    (hz : ∀ τ ∈ A', coboundary z τ = 0)
    (hA : ∀ σ ∈ A, ∀ k, (TopCat.toSSet.obj X).ιChainComplex σ ≫
      (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f (q + 1) ∈
        AddSubgroup.closure ((TopCat.toSSet.obj X).ιChainComplex '' A))
    (hA' : ∀ σ ∈ A, (TopCat.toSSet.obj X).ιChainComplex σ ≫
      genericSingHomotopyULift (ModuleCat.of ℝ ℝ) X (q + 1) ∈
        AddSubgroup.closure ((TopCat.toSSet.obj X).ιChainComplex '' A')) :
    ∃ b : (TopCat.toSSet.obj X) _⦋q⦌ → ℝ, ∀ σ ∈ A, z σ = coboundary b σ := by
  let t (k : ℕ) (τ : (TopCat.toSSet.obj X) _⦋q⦌) : ℝ :=
    ((TopCat.toSSet.obj X).ιChainComplex τ ≫
      (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f q ≫
        genericSingHomotopyULift (ModuleCat.of ℝ ℝ) X q ≫ dual z).hom (1 : ℝ)
  let s (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋q + 1⦌) : ℝ :=
    ((TopCat.toSSet.obj X).ιChainComplex σ ≫
      (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f (q + 1) ≫ dual z).hom (1 : ℝ)
  have ht (k : ℕ) : (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f q ≫
      genericSingHomotopyULift (ModuleCat.of ℝ ℝ) X q ≫ dual z = dual (t k) :=
    eq_dual_iff.2 fun _ => rfl
  -- the telescoping step
  have hnext (k : ℕ) : (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f (q + 1) ≫
      genericSingSubdivULift (ModuleCat.of ℝ ℝ) X (q + 1) =
        (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X (k + 1)).f (q + 1) := by
    rw [genericSingSubdivIterHomULift_add (ModuleCat.of ℝ ℝ) X k 1,
      genericSingSubdivIterHomULift_succ, genericSingSubdivIterHomULift_zero, Category.comp_id,
      HomologicalComplex.comp_f, genericSingSubdivHomULift_f]
  have hT : (sChain X (ModuleCat.of ℝ ℝ)).d (q + 1) q ≫
      genericSingHomotopyULift (ModuleCat.of ℝ ℝ) X q =
      𝟙 _ - genericSingSubdivULift (ModuleCat.of ℝ ℝ) X (q + 1) -
        genericSingHomotopyULift (ModuleCat.of ℝ ℝ) X (q + 1) ≫
          (sChain X (ModuleCat.of ℝ ℝ)).d (q + 2) (q + 1) :=
    eq_sub_of_add_eq' (genericSingHomotopyULift_comm_d (ModuleCat.of ℝ ℝ) X q)
  have hstep (k : ℕ) {σ} (hσ : σ ∈ A) : coboundary (t k) σ = s k σ - s (k + 1) σ := by
    have h₁ : dual (coboundary (t k)) =
        (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f (q + 1) ≫ dual z -
        (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X (k + 1)).f (q + 1) ≫ dual z -
          ((genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f (q + 1) ≫
            genericSingHomotopyULift (ModuleCat.of ℝ ℝ) X (q + 1)) ≫ dual (coboundary z) := by
      rw [← d_dual, ← ht, ← d_dual, ← hnext,
        ← (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).comm_assoc (q + 1) q,
        reassoc_of% hT]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc]
    have h₂ : (TopCat.toSSet.obj X).ιChainComplex σ ≫
        ((genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f (q + 1) ≫
          genericSingHomotopyULift (ModuleCat.of ℝ ℝ) X (q + 1)) ≫ dual (coboundary z) = 0 := by
      rw [← Category.assoc, ← Category.assoc]
      exact comp_dual_eq_zero hz (comp_mem_closure hA' (hA σ hσ k))
    rw [← dual_apply (coboundary (t k)) σ, h₁, Preadditive.comp_sub, Preadditive.comp_sub, h₂,
      sub_zero]
    rfl
  -- eventual vanishing
  have hincl : (smallChainInclusion (ModuleCat.of ℝ ℝ) W).f (q + 1) ≫ dual z = 0 := by
    have h : (fun σ : (subordinateCover W).toSSet _⦋q + 1⦌ => z σ.val) = 0 :=
      funext fun σ => hsmall σ.val σ.property
    exact (map_dual (subordinateCover W).ι z).trans ((congrArg dual h).trans dual_zero)
  have htv (τ) : ∃ N, ∀ k ≥ N, t k τ = 0 := by
    obtain ⟨N, hN⟩ := exists_iterate_simplex_factorsULift (ModuleCat.of ℝ ℝ) X W hW hcov q τ
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨g, hg⟩ := factors_iterate_of_factorsULift (ModuleCat.of ℝ ℝ) W q N (k - N) hN
    rw [Nat.add_sub_cancel' hk] at hg
    have h : (TopCat.toSSet.obj X).ιChainComplex τ ≫
        (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f q ≫
          genericSingHomotopyULift (ModuleCat.of ℝ ℝ) X q ≫ dual z = 0 := by
      rw [← Category.assoc, ← hg, Category.assoc, ← smallHomotopyLiftULift_comp_inclusion_assoc,
        hincl, comp_zero, comp_zero]
    exact congrArg (fun φ => φ.hom (1 : ℝ)) h
  have hsv (σ) : ∃ N, ∀ k ≥ N, s k σ = 0 := by
    obtain ⟨N, hN⟩ := exists_iterate_simplex_factorsULift (ModuleCat.of ℝ ℝ) X W hW hcov (q + 1) σ
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨g, hg⟩ := factors_iterate_of_factorsULift (ModuleCat.of ℝ ℝ) W (q + 1) N (k - N) hN
    rw [Nat.add_sub_cancel' hk] at hg
    have h : (TopCat.toSSet.obj X).ιChainComplex σ ≫
        (genericSingSubdivIterHomULift (ModuleCat.of ℝ ℝ) X k).f (q + 1) ≫ dual z = 0 := by
      rw [← Category.assoc, ← hg, Category.assoc, hincl, comp_zero]
    exact congrArg (fun φ => φ.hom (1 : ℝ)) h
  refine ⟨fun τ => ∑ᶠ k, t k τ, fun σ hσ => ?_⟩
  choose N hN using fun i : Fin (q + 2) => htv ((TopCat.toSSet.obj X).δ i σ)
  obtain ⟨N', hN'⟩ := hsv σ
  let K := max N' (Finset.univ.sup N)
  have hK (i : Fin (q + 2)) : ∑ᶠ k, t k ((TopCat.toSSet.obj X).δ i σ) =
      ∑ k ∈ Finset.range K, t k ((TopCat.toSSet.obj X).δ i σ) := by
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    rw [Finset.coe_range, mem_Iio]
    by_contra h
    exact hk (hN i k ((Finset.le_sup (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (not_lt.1 h))))
  calc z σ = s 0 σ - s K σ := by
        rw [hN' K (le_max_left _ _), sub_zero, ← dual_apply z σ]
        simp only [s, genericSingSubdivIterHomULift_zero, HomologicalComplex.id_f, Category.id_comp]
    _ = ∑ k ∈ Finset.range K, coboundary (t k) σ := by
        rw [Finset.sum_congr rfl fun k _ => hstep k hσ, Finset.sum_range_sub']
    _ = _ := by
        simp only [coboundary, hK, Finset.mul_sum]
        exact Finset.sum_comm

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [SmoothSingularSource (n := n) (M := M)]

/-- A smooth simplex as a singular simplex of a subset that contains its image. -/
private def liftTo {O : Set M} {p : ℕ} (σ : Simplex n M p) (hσ : carrier σ ⊆ O) :
    (TopCat.toSSet.obj (TopCat.of O)) _⦋p⦌ :=
  ULift.up (TopCat.ofHom
    ⟨fun x => ⟨point σ x, hσ ⟨x, rfl⟩⟩, σ.val.down.hom.continuous.subtype_mk _⟩)

open Classical in
/-- **Small simplices.** A cocycle on `U ∪ V` that vanishes on the simplices in `U` and on those
in `V` is a coboundary. -/
private lemma isCoboundaryOn_union_of_small {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) {p : ℕ}
    (z : Simplex n M p → ℝ) (hz : ∀ σ, carrier σ ⊆ U ∪ V → coboundary z σ = 0)
    (h : ∀ σ, carrier σ ⊆ U ∨ carrier σ ⊆ V → z σ = 0) : IsCoboundaryOn (U ∪ V) z := by
  cases p with
  | zero =>
    intro σ hσ
    have hx : carrier σ = {point σ default} := by
      ext y
      exact ⟨fun ⟨x, hx⟩ => hx ▸ congrArg (point σ) (Subsingleton.elim x _),
        fun hy => ⟨default, hy.symm⟩⟩
    rw [hx, singleton_subset_iff] at hσ
    exact h σ (by rwa [hx, singleton_subset_iff, singleton_subset_iff])
  | succ q =>
    let W : Bool → Set (U ∪ V : Set M) := fun b => Subtype.val ⁻¹' (if b then U else V)
    let z' (k : ℕ) (c : Simplex n M k → ℝ)
        (τ : (TopCat.toSSet.obj (TopCat.of (U ∪ V : Set M))) _⦋k⦌) : ℝ :=
      if h : τ ∈ smoothIn n (U ∪ V) k then c ⟨(incl (U ∪ V)).app _ τ, h⟩ else 0
    have hz' {k : ℕ} {c : Simplex n M k → ℝ} {τ} (hτ : τ ∈ smoothIn n (U ∪ V) k) :
        z' k c τ = c ⟨(incl (U ∪ V)).app _ τ, hτ⟩ := dite_eq_left hτ
    have hsub {k : ℕ} {τ} (hτ : τ ∈ smoothIn n (U ∪ V) k) :
        carrier (n := n) ⟨(incl (U ∪ V)).app _ τ, hτ⟩ ⊆ U ∪ V := by
      rintro _ ⟨x, rfl⟩
      exact (τ.down.hom x).property
    have hsmall (τ) (hτ : τ ∈ (subordinateCover W).obj (op ⦋q + 1⦌)) : z' (q + 1) z τ = 0 := by
      by_cases hs : τ ∈ smoothIn n (U ∪ V) (q + 1)
      · obtain ⟨b, hb⟩ : ∃ b, τ ∈ (subordinateSet (W b)).obj (op ⦋q + 1⦌) := by
          simpa [subordinateCover] using hτ
        have hb' : carrier (n := n) ⟨(incl (U ∪ V)).app _ τ, hs⟩ ⊆ if b then U else V := by
          rintro _ ⟨x, rfl⟩
          exact hb ⟨x.down, rfl⟩
        rw [hz' hs]
        exact h _ (by cases b; exacts [Or.inr hb', Or.inl hb'])
      · exact dite_eq_right hs
    have hcl (τ) (hτ : τ ∈ smoothIn n (U ∪ V) (q + 2)) : coboundary (z' (q + 1) z) τ = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
        (hz ⟨(incl (U ∪ V)).app _ τ, hτ⟩ (hsub hτ))
      exact congrArg (fun r : ℝ => (-1) ^ (i : ℕ) * r) (hz' (SmoothSingularSource.closed _ _
        (SimplexCategory.δ i).op _ hτ))
    obtain ⟨b, hb⟩ := exists_coboundary_of_small (X := TopCat.of (U ∪ V : Set M)) (W := W)
      (fun b => IsOpen.preimage continuous_subtype_val (by cases b <;> assumption))
      (fun x _ => mem_iUnion.2 (x.property.elim (fun hx => ⟨true, hx⟩) fun hx => ⟨false, hx⟩))
      (z' (q + 1) z) hsmall hcl (fun σ hσ k => iterate_mem_closure k hσ)
      (fun σ hσ => homotopy_mem_closure hσ)
    have hE (τ : Simplex n M q) (hτ : carrier τ ⊆ U ∪ V) :
        (if h : carrier τ ⊆ U ∪ V then b (liftTo τ h) else 0) = b (liftTo τ hτ) := dite_eq_left hτ
    refine ⟨fun τ => if h : carrier τ ⊆ U ∪ V then b (liftTo τ h) else 0, fun σ hσ => ?_⟩
    have hs : liftTo σ hσ ∈ smoothIn n (U ∪ V) (q + 1) := σ.property
    refine (hz' hs).symm.trans ((hb _ hs).trans (Finset.sum_congr rfl fun i _ => ?_))
    exact congrArg (fun r : ℝ => (-1) ^ (i : ℕ) * r) (hE _ ((carrier_δ i σ).trans hσ)).symm

end Small

section QuasiIso

/-- An elementwise criterion for a map of short complexes of real vector spaces to be a
quasi-isomorphism. -/
private lemma quasiIso_of_elements {S T : ShortComplex (ModuleCat.{0} ℝ)} (φ : S ⟶ T)
    (hinj : ∀ x : S.X₂, S.g.hom x = 0 → ∀ y : T.X₁, T.f.hom y = φ.τ₂.hom x →
      ∃ u : S.X₁, S.f.hom u = x)
    (hsurj : ∀ y : T.X₂, T.g.hom y = 0 →
      ∃ x : S.X₂, S.g.hom x = 0 ∧ ∃ w : T.X₁, φ.τ₂.hom x = y + T.f.hom w) :
    ShortComplex.QuasiIso φ := by
  have hi (U : ShortComplex (ModuleCat.{0} ℝ)) : Function.Injective U.iCycles.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hπ (U : ShortComplex (ModuleCat.{0} ℝ)) : Function.Surjective U.homologyπ.hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hg (U : ShortComplex (ModuleCat.{0} ℝ)) (z : U.cycles) : U.g.hom (U.iCycles.hom z) = 0 :=
    congrArg (fun f => f.hom z) U.iCycles_g
  have hc (z : S.cycles) : T.iCycles.hom ((ShortComplex.cyclesMap φ).hom z) =
      φ.τ₂.hom (S.iCycles.hom z) := congrArg (fun f => f.hom z) (ShortComplex.cyclesMap_i φ)
  have ht (U : ShortComplex (ModuleCat.{0} ℝ)) (u : U.X₁) :
      U.iCycles.hom (U.toCycles.hom u) = U.f.hom u := congrArg (fun f => f.hom u) U.toCycles_i
  have hb (U : ShortComplex (ModuleCat.{0} ℝ)) (u : U.X₁) :
      U.homologyπ.hom (U.toCycles.hom u) = 0 :=
    congrArg (fun f => f.hom u) U.toCycles_comp_homologyπ
  have hm (z : S.cycles) : (ShortComplex.homologyMap φ).hom (S.homologyπ.hom z) =
      T.homologyπ.hom ((ShortComplex.cyclesMap φ).hom z) :=
    congrArg (fun f => f.hom z) (ShortComplex.homologyπ_naturality φ)
  have hz (U : ShortComplex (ModuleCat.{0} ℝ)) (z : U.cycles) (h : U.homologyπ.hom z = 0) :
      ∃ u, U.toCycles.hom u = z :=
    (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ U.toCycles_comp_homologyπ) U.homologyIsCokernel) z h
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero (ShortComplex.homologyMap φ).hom).2 fun h hh => ?_,
    fun h => ?_⟩
  · obtain ⟨z, rfl⟩ := hπ S h
    rw [hm] at hh
    obtain ⟨y, hy⟩ := hz T _ hh
    obtain ⟨u, hu⟩ := hinj _ (hg S z) y (by rw [← ht, hy, hc])
    rw [← hi S ((ht S u).trans hu), hb]
  · obtain ⟨z, rfl⟩ := hπ T h
    obtain ⟨x, hx, w, hw⟩ := hsurj _ (hg T z)
    obtain ⟨z', hz'⟩ : ∃ z', S.iCycles.hom z' = x :=
      (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
        (ShortComplex.mk _ _ S.iCycles_g) S.cyclesIsKernel) x hx
    refine ⟨S.homologyπ.hom z', (hm z').trans ?_⟩
    have h : (ShortComplex.cyclesMap φ).hom z' = z + T.toCycles.hom w :=
      hi T (by rw [hc, hz', hw, map_add, ht])
    rw [h, map_add, hb, add_zero]

end QuasiIso

section Main

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [SmoothSingularSource (n := n) (M := M)]

/-! ### Coboundaries on open sets -/

private lemma IsCoboundaryOn.mono {U V : Set M} (h : U ⊆ V) {p : ℕ} {z : Simplex n M p → ℝ}
    (hz : IsCoboundaryOn V z) : IsCoboundaryOn U z := by
  cases p with
  | zero => exact fun σ hσ => hz σ (hσ.trans h)
  | succ q => exact hz.imp fun b hb σ hσ => hb σ (hσ.trans h)

private lemma IsCoboundaryOn.congr {U : Set M} {p : ℕ} {z z' : Simplex n M p → ℝ}
    (hz : IsCoboundaryOn U z) (h : ∀ σ, carrier σ ⊆ U → z' σ = z σ) : IsCoboundaryOn U z' := by
  cases p with
  | zero => exact fun σ hσ => (h σ hσ).trans (hz σ hσ)
  | succ q => exact hz.imp fun b hb σ hσ => (h σ hσ).trans (hb σ hσ)

private lemma IsCoboundaryOn.add {U : Set M} {p : ℕ} {z z' : Simplex n M p → ℝ}
    (hz : IsCoboundaryOn U z) (hz' : IsCoboundaryOn U z') :
    IsCoboundaryOn U fun σ => z σ + z' σ := by
  cases p with
  | zero => exact fun σ hσ => (congrArg₂ (· + ·) (hz σ hσ) (hz' σ hσ)).trans (add_zero 0)
  | succ q =>
    obtain ⟨b, hb⟩ := hz
    obtain ⟨b', hb'⟩ := hz'
    exact ⟨fun τ => b τ + b' τ, fun σ hσ =>
      (congrArg₂ (· + ·) (hb σ hσ) (hb' σ hσ)).trans (coboundary_add b b' σ).symm⟩

/-- A coboundary on `U` agrees there with a cocycle on all smooth simplices. -/
private lemma IsCoboundaryOn.exists_cocycle {U : Set M} {p : ℕ} {z : Simplex n M p → ℝ}
    (hz : IsCoboundaryOn U z) :
    ∃ e : Simplex n M p → ℝ, (∀ σ, carrier σ ⊆ U → z σ = e σ) ∧ coboundary e = 0 := by
  cases p with
  | zero => exact ⟨0, hz, funext fun σ => by simp [coboundary]⟩
  | succ q =>
    obtain ⟨b, hb⟩ := hz
    exact ⟨coboundary b, hb, coboundary_coboundary b⟩

/-- A cochain that is a coboundary on each of a family of disjoint open sets is one on the union. -/
private lemma isCoboundaryOn_iUnion {V : ℕ → Set M} (hV : ∀ i, IsOpen (V i))
    (hd : Pairwise (Function.onFun Disjoint V)) {p : ℕ} {z : Simplex n M p → ℝ}
    (hz : ∀ i, IsCoboundaryOn (V i) z) : IsCoboundaryOn (⋃ i, V i) z := by
  classical
  have key {q : ℕ} (σ : Simplex n M q) (hσ : carrier σ ⊆ ⋃ i, V i) : ∃ i, carrier σ ⊆ V i := by
    obtain ⟨x, hx⟩ := carrier_nonempty σ
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hσ hx)
    have ho : IsOpen (⋃ (j) (_ : j ≠ i), V j) := isOpen_iUnion fun j => isOpen_iUnion fun _ => hV j
    refine ⟨i, (carrier_preconnected σ).subset_left_of_subset_union (hV i) ho ?_ (fun y hy => ?_)
      ⟨x, hx, hi⟩⟩
    · exact disjoint_iUnion₂_right.2 fun j hj => hd hj.symm
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hσ hy)
      by_cases h : j = i
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
  cases p with
  | zero => exact fun σ hσ => let ⟨i, hi⟩ := key σ hσ; hz i σ hi
  | succ q =>
    choose b hb using hz
    have huniq {τ : Simplex n M q} {i j : ℕ} (hi : carrier τ ⊆ V i) (hj : carrier τ ⊆ V j) :
        i = j := by
      by_contra hne
      obtain ⟨x, hx⟩ := carrier_nonempty τ
      exact Set.disjoint_left.1 (hd hne) (hi hx) (hj hx)
    refine ⟨fun τ => if h : ∃ i, carrier τ ⊆ V i then b h.choose τ else 0, fun σ hσ => ?_⟩
    obtain ⟨i, hi⟩ := key σ hσ
    rw [hb i σ hi]
    refine coboundary_congr fun τ hτ => ?_
    have h : ∃ i, carrier τ ⊆ V i := ⟨i, hτ.trans hi⟩
    rw [dite_eq_left h, huniq h.choose_spec (hτ.trans hi)]

/-! ### The local statement -/

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]

variable (n) in
/-- Near `K`, a closed form whose integrals are a coboundary has a primitive whose integrals are
the given cochain up to a coboundary. -/
private def DeRhamNear (K : Set M) : Prop :=
  ∀ (p : ℕ) (α : GlobalForms ℝ (Coordinates n) M (p + 1)) (c : Simplex n M p → ℝ) (U : Set M),
    IsOpen U → K ⊆ U → (∀ x ∈ U, valAt (d ℝ (Coordinates n) M (p + 1) α) x = 0) →
    (∀ σ, carrier σ ⊆ U → period α σ = coboundary c σ) →
    ∃ (η : GlobalForms ℝ (Coordinates n) M p) (V : Set M), IsOpen V ∧ K ⊆ V ∧
      (∀ x ∈ V, valAt (d ℝ (Coordinates n) M p η) x = valAt α x) ∧
      IsCoboundaryOn V fun σ => period η σ - c σ

/-- It suffices to treat larger sets inside each neighbourhood of `K`. -/
private lemma DeRhamNear.of_sandwich {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ DeRhamNear n K') : DeRhamNear n K := by
  intro p α c U hU hKU hα hc
  obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
  obtain ⟨η, V, hV, hKV, hη, hb⟩ := hK' p α c U hU hK'U hα hc
  exact ⟨η, V, hV, hKK'.trans hKV, hη, hb⟩

private lemma deRhamNear_empty : DeRhamNear n (∅ : Set M) := fun p _ _ _ _ _ _ _ =>
  ⟨0, ∅, isOpen_empty, subset_rfl, fun _ h => h.elim, by
    have h {q : ℕ} (σ : Simplex n M q) (hσ : carrier σ ⊆ ∅) : False :=
      (carrier_nonempty σ).ne_empty (subset_empty_iff.1 hσ)
    cases p with
    | zero => exact fun σ hσ => (h σ hσ).elim
    | succ q => exact ⟨0, fun σ hσ => (h σ hσ).elim⟩⟩

omit [SmoothSingularSource (n := n) (M := M)] in
private lemma d_d {p : ℕ} (η : GlobalForms ℝ (Coordinates n) M p) :
    d ℝ (Coordinates n) M (p + 1) (d ℝ (Coordinates n) M p η) = 0 :=
  Subtype.ext (ExteriorTheory.square_zero p η)

variable [T2Space M] [SecondCountableTopology M]

/-- The local statement holds near a convex compact set of a chart. -/
private lemma deRhamNear_of_convex (I : SingularIntegrationSource (n := n) (M := M)) (a : M)
    {Q : Set (Coordinates n)} (hQ : IsCompact Q) (hQc : Convex ℝ Q)
    (hQt : Q ⊆ (chartAt (Coordinates n) a).target) :
    DeRhamNear n ((chartAt (Coordinates n) a).symm '' Q) := by
  intro p α c U hU hKU hα hc
  obtain ⟨η, C, hCo, hCc, hQC, hC, hη⟩ := exists_primitive a hQ hQc
    ((chartAt (Coordinates n) a).isOpen_inter_preimage_symm hU)
    (fun z hz => ⟨hQt hz, hKU ⟨z, hz, rfl⟩⟩) inter_subset_left α fun z hz => hα _ hz.2
  have hCt := hC.trans inter_subset_left
  have hVo : IsOpen ((chartAt (Coordinates n) a).symm '' C) :=
    (chartAt (Coordinates n) a).isOpen_image_symm_of_subset_target hCo hCt
  have hVU : (chartAt (Coordinates n) a).symm '' C ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hC hz).2
  have hη' : ∀ x ∈ (chartAt (Coordinates n) a).symm '' C,
      valAt (d ℝ (Coordinates n) M p η) x = valAt α x := by
    rintro _ ⟨z, hz, rfl⟩
    exact hη z hz
  have hcl : ∀ σ, carrier σ ⊆ (chartAt (Coordinates n) a).symm '' C →
      coboundary (fun τ => period η τ - c τ) σ = 0 := fun σ hσ => by
    rw [coboundary_sub, ← period_d I, ← hc σ (hσ.trans hVU), sub_eq_zero]
    exact period_congr fun x hx => hη' x (hσ hx)
  cases p with
  | zero =>
    obtain ⟨r, hr⟩ := exists_const_of_convex a hCo hCc hCt _ hcl
    obtain ⟨κ, hκ, hdκ⟩ := exists_const_form (n := n) (M := M) r
    refine ⟨η - κ, _, hVo, image_mono hQC, fun x hx => ?_, fun σ hσ => ?_⟩
    · rw [map_sub, hdκ, sub_zero]
      exact hη' x hx
    · obtain ⟨x, hx⟩ := carrier_nonempty σ
      change period (η - κ) σ - c σ = 0
      rw [period_sub I, period_degree_zero κ σ hx, hκ, sub_right_comm, hr σ hσ, sub_self]
  | succ q => exact ⟨η, _, hVo, image_mono hQC, hη', isCoboundaryOn_of_convex a hCo hCc hCt _ hcl⟩

end Main

section Gluing

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [SmoothSingularSource (n := n) (M := M)] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M]

/-- Changing the second of two local solutions so that both agree near `K ∩ L`. -/
private lemma DeRhamNear.exists_correction (I : SingularIntegrationSource (n := n) (M := M))
    {K L : Set M} (h : DeRhamNear n (K ∩ L)) {p : ℕ} (c : Simplex n M p → ℝ)
    {η₁ η₂ : GlobalForms ℝ (Coordinates n) M p}
    {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hK : K ⊆ U₁) (hL : L ⊆ U₂)
    (hd : ∀ x ∈ U₁ ∩ U₂, valAt (d ℝ (Coordinates n) M p η₁) x =
      valAt (d ℝ (Coordinates n) M p η₂) x)
    (h₁ : IsCoboundaryOn U₁ fun σ => period η₁ σ - c σ)
    (h₂ : IsCoboundaryOn U₂ fun σ => period η₂ σ - c σ) :
    ∃ (η : GlobalForms ℝ (Coordinates n) M p) (W : Set M), IsOpen W ∧ K ∩ L ⊆ W ∧
      d ℝ (Coordinates n) M p η = d ℝ (Coordinates n) M p η₂ ∧
      (∀ x ∈ W, valAt η₁ x = valAt η x) ∧ ∀ O₁ O₂, O₁ ⊆ U₁ → O₂ ⊆ U₂ → O₁ ∩ O₂ ⊆ W →
        ∃ u : Simplex n M p → ℝ, IsCoboundaryOn univ u ∧
          (∀ σ, carrier σ ⊆ O₁ → period η₁ σ - c σ = u σ) ∧
          ∀ σ, carrier σ ⊆ O₂ → period η σ - c σ = u σ := by
  classical
  cases p with
  | zero =>
    refine ⟨η₂, U₁ ∩ U₂, hU₁.inter hU₂, inter_subset_inter hK hL, rfl, fun x hx => ?_,
      fun O₁ O₂ hO₁ hO₂ _ => ⟨0, fun _ _ => rfl, fun σ hσ => h₁ σ (hσ.trans hO₁),
        fun σ hσ => h₂ σ (hσ.trans hO₂)⟩⟩
    have hs : carrier (constSimplex (n := n) 0 x) = {x} := range_const
    have hx₁ := h₁ (constSimplex 0 x) (hs ▸ singleton_subset_iff.2 hx.1)
    have hx₂ := h₂ (constSimplex 0 x) (hs ▸ singleton_subset_iff.2 hx.2)
    have hmem : x ∈ carrier (constSimplex (n := n) 0 x) := hs ▸ mem_singleton x
    rw [sub_eq_zero, period_degree_zero _ _ hmem] at hx₁ hx₂
    ext v
    rw [Subsingleton.elim v 0, hx₁, hx₂]
  | succ q =>
    obtain ⟨b₁, hb₁⟩ := h₁
    obtain ⟨b₂, hb₂⟩ := h₂
    obtain ⟨θ, W, hW, hKW, hdθ, hθ⟩ := h q (η₁ - η₂) (fun τ => b₁ τ - b₂ τ) (U₁ ∩ U₂)
      (hU₁.inter hU₂) (inter_subset_inter hK hL)
      (fun x hx => by rw [map_sub, valAt_sub, hd x hx, sub_self])
      (fun σ hσ => by
        rw [period_sub I, coboundary_sub, ← hb₁ σ (hσ.trans inter_subset_left),
          ← hb₂ σ (hσ.trans inter_subset_right)]
        ring)
    obtain ⟨e, he, hce⟩ := hθ.exists_cocycle
    refine ⟨η₂ + d ℝ (Coordinates n) M q θ, W, hW, hKW, by rw [map_add, d_d, add_zero],
      fun x hx => by rw [valAt_add, hdθ x hx, valAt_sub, add_sub_cancel],
      fun O₁ O₂ hO₁ hO₂ hO => ?_⟩
    let b₂' : Simplex n M q → ℝ := fun τ => b₂ τ + (period θ τ - e τ)
    have hW' {τ : Simplex n M q} (hτ : carrier τ ⊆ W) : b₂' τ = b₁ τ := by
      have := he τ hτ
      simp only [b₂']
      linarith
    refine ⟨coboundary fun τ => if carrier τ ⊆ O₁ then b₁ τ else b₂' τ, ⟨_, fun _ _ => rfl⟩,
      fun σ hσ => ?_, fun σ hσ => ?_⟩
    · exact (hb₁ σ (hσ.trans hO₁)).trans
        (coboundary_congr fun τ hτ => (ite_eq_left (hτ.trans hσ)).symm)
    · have h₃ : period (η₂ + d ℝ (Coordinates n) M q θ) σ - c σ = coboundary b₂' σ := by
        have h₄ := hb₂ σ (hσ.trans hO₂)
        rw [coboundary_add, coboundary_sub, hce, ← h₄, period_add I, period_d I,
          Pi.zero_apply]
        ring
      rw [h₃]
      refine coboundary_congr fun τ hτ => ?_
      split_ifs with h₅
      · exact hW' ((subset_inter h₅ (hτ.trans hσ)).trans hO)
      · rfl

variable [T2Space M] [SecondCountableTopology M]

/-- **Mayer–Vietoris.** The local statement for two closed sets and their intersection gives it for
their union. -/
private lemma DeRhamNear.union (I : SingularIntegrationSource (n := n) (M := M)) {K L : Set M}
    (hK : IsClosed K) (hL : IsClosed L) (h₁ : DeRhamNear n K) (h₂ : DeRhamNear n L)
    (h₁₂ : DeRhamNear n (K ∩ L)) : DeRhamNear n (K ∪ L) := by
  intro p α c U hU hKU hα hc
  obtain ⟨η₁, U₁, hU₁, hKU₁, hd₁, hb₁⟩ := h₁ p α c U hU (subset_union_left.trans hKU) hα hc
  obtain ⟨η₂, U₂, hU₂, hLU₂, hd₂, hb₂⟩ := h₂ p α c U hU (subset_union_right.trans hKU) hα hc
  obtain ⟨η₃, W, hW, hKW, hd₃, hη₃, hu⟩ := h₁₂.exists_correction I c hU₁ hU₂ hKU₁ hLU₂
    (fun x hx => (hd₁ x hx.1).trans (hd₂ x hx.2).symm) hb₁ hb₂
  obtain ⟨η, V₁, V₂, hV₁, hV₂, hAV, hBV, hV, hη₁, hη₂, hη⟩ := exists_glue η₁ η₃
    (hK.inter hW.isClosed_compl) (hL.inter hW.isClosed_compl)
    (Set.disjoint_left.2 fun x hx hx' => hx.2 (hKW ⟨hx.1, hx'.1⟩))
  have hO₁ : IsOpen ((V₁ ∪ W) ∩ (U₁ ∩ U)) := (hV₁.union hW).inter (hU₁.inter hU)
  have hO₂ : IsOpen ((V₂ ∪ W) ∩ (U₂ ∩ U)) := (hV₂.union hW).inter (hU₂.inter hU)
  have hE₁ : ∀ x ∈ (V₁ ∪ W) ∩ (U₁ ∩ U), valAt η x = valAt η₁ x := fun x hx =>
    hx.1.elim (hη₁ x) fun h => hη x (hη₃ x h)
  have hE₂ : ∀ x ∈ (V₂ ∪ W) ∩ (U₂ ∩ U), valAt η x = valAt η₃ x := fun x hx =>
    hx.1.elim (hη₂ x) fun h => (hη x (hη₃ x h)).trans (hη₃ x h)
  have hdη : ∀ x ∈ (V₁ ∪ W) ∩ (U₁ ∩ U) ∪ (V₂ ∪ W) ∩ (U₂ ∩ U),
      valAt (d ℝ (Coordinates n) M p η) x = valAt α x := by
    rintro x (hx | hx)
    · rw [d_congr (Filter.eventually_of_mem (hO₁.mem_nhds hx) hE₁), hd₁ x hx.2.1]
    · rw [d_congr (Filter.eventually_of_mem (hO₂.mem_nhds hx) hE₂), hd₃, hd₂ x hx.2.1]
  obtain ⟨u, hu₀, hu₁, hu₂⟩ := hu ((V₁ ∪ W) ∩ (U₁ ∩ U)) ((V₂ ∪ W) ∩ (U₂ ∩ U))
    (inter_subset_right.trans inter_subset_left) (inter_subset_right.trans inter_subset_left)
    fun x hx => hx.1.1.elim (fun h => hx.2.1.elim (fun h' =>
      (Set.disjoint_left.1 hV h h').elim) id) id
  obtain ⟨e, he, hce⟩ := hu₀.exists_cocycle
  have hz : IsCoboundaryOn ((V₁ ∪ W) ∩ (U₁ ∩ U) ∪ (V₂ ∪ W) ∩ (U₂ ∩ U))
      fun σ => period η σ - c σ - u σ := by
    refine isCoboundaryOn_union_of_small hO₁ hO₂ _ (fun σ hσ => ?_) fun σ hσ => ?_
    · have hσU : carrier σ ⊆ U := hσ.trans (union_subset
        (inter_subset_right.trans inter_subset_right) (inter_subset_right.trans inter_subset_right))
      rw [coboundary_sub, coboundary_sub, ← period_d I, period_congr fun x hx => hdη x (hσ hx),
        ← hc σ hσU, funext fun τ => he τ (subset_univ _), hce]
      simp [period]
    · rcases hσ with hσ | hσ
      · rw [period_congr fun x hx => hE₁ x (hσ hx), hu₁ σ hσ, sub_self]
      · rw [period_congr fun x hx => hE₂ x (hσ hx), hu₂ σ hσ, sub_self]
  refine ⟨η, _, hO₁.union hO₂, union_subset (fun x hx => Or.inl ⟨?_, hKU₁ hx, hKU (Or.inl hx)⟩)
    fun x hx => Or.inr ⟨?_, hLU₂ hx, hKU (Or.inr hx)⟩, hdη,
      (hz.add (hu₀.mono (subset_univ _))).congr fun σ _ => (sub_add_cancel _ _).symm⟩
  · by_cases h : x ∈ W
    exacts [Or.inr h, Or.inl (hAV ⟨hx, h⟩)]
  · by_cases h : x ∈ W
    exacts [Or.inr h, Or.inl (hBV ⟨hx, h⟩)]

/-- The local statement passes to a locally finite union of closed sets with disjoint
neighbourhoods. -/
private lemma DeRhamNear.iUnion {K W : ℕ → Set M} (hK : ∀ i, IsClosed (K i))
    (hW : ∀ i, IsOpen (W i)) (hKW : ∀ i, K i ⊆ W i) (hd : Pairwise (Function.onFun Disjoint W))
    (hf : LocallyFinite W) (h : ∀ i, DeRhamNear n (K i)) : DeRhamNear n (⋃ i, K i) := by
  intro p α c U hU hKU hα hc
  choose η V hV hKV hdη hη using fun i => h i p α c U hU ((subset_iUnion K i).trans hKU) hα hc
  obtain ⟨θ, V', hV', hKV', hVV', hθ⟩ := exists_glue_family η (U := fun i => V i ∩ W i) hK
    (fun i => (hV i).inter (hW i)) (fun i => subset_inter (hKV i) (hKW i))
    (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right)
    (hf.subset fun i => inter_subset_right)
  refine ⟨θ, ⋃ i, V' i, isOpen_iUnion hV', iUnion_mono hKV', fun x hx => ?_,
    isCoboundaryOn_iUnion hV' (fun i j hij => (hd hij).mono ((hVV' i).trans inter_subset_right)
      ((hVV' j).trans inter_subset_right)) fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [d_congr (Filter.eventually_of_mem ((hV' i).mem_nhds hi) (hθ i)), hdη i x (hVV' i hi).1]
  · refine ((hη i).mono ((hVV' i).trans inter_subset_left)).congr fun σ hσ => ?_
    rw [period_congr fun x hx => hθ i x (hσ hx)]

end Gluing

section Global

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [SmoothSingularSource (n := n) (M := M)] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M] [T2Space M] [SecondCountableTopology M]

/-- The local statement passes from an intersection-stable class of closed sets to its finite
unions. -/
private lemma deRhamNear_biUnion (I : SingularIntegrationSource (n := n) (M := M)) {𝒞 : Set (Set M)}
    (hcl : ∀ C ∈ 𝒞, IsClosed C) (hg : ∀ C ∈ 𝒞, DeRhamNear n C) (hi : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ∩ C' ∈ 𝒞)
    {ι : Type*} (s : Finset ι) :
    ∀ K : ι → Set M, (∀ i ∈ s, K i ∈ 𝒞) → DeRhamNear n (⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun K _ => by simpa using deRhamNear_empty
  | insert a s ha ih =>
    intro K hK
    have hs : ∀ i ∈ s, K i ∈ 𝒞 := fun i h => hK i (Finset.mem_insert_of_mem h)
    have h₀ := hK a (Finset.mem_insert_self a s)
    rw [Finset.set_biUnion_insert]
    refine DeRhamNear.union I (hcl _ h₀) (isClosed_biUnion_finset fun i h => hcl _ (hs i h))
      (hg _ h₀) (ih K hs) ?_
    rw [inter_iUnion₂]
    exact ih _ fun i h => hi _ h₀ _ (hs i h)

/-- The local statement holds near a compact set whose points have arbitrarily small
neighbourhoods in an intersection-stable class of closed sets. -/
private lemma deRhamNear_of_basis (I : SingularIntegrationSource (n := n) (M := M))
    {𝒞 : Set (Set M)}
    (hcl : ∀ C ∈ 𝒞, IsClosed C) (hg : ∀ C ∈ 𝒞, DeRhamNear n C) (hi : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ∩ C' ∈ 𝒞)
    {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ U, IsOpen U → x ∈ U → ∃ C ∈ 𝒞, C ∈ 𝓝 x ∧ C ⊆ U) : DeRhamNear n K := by
  refine DeRhamNear.of_sandwich fun U hU hKU => ?_
  choose! C hC hCx hCU using fun x (hx : x ∈ K) => h x hx U hU (hKU hx)
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover C hCx
  exact ⟨_, hKt, iUnion₂_subset fun x hx => hCU x (ht x hx),
    deRhamNear_biUnion I hcl hg hi t C fun x hx => hC x (ht x hx)⟩

omit [SmoothSingularSource (n := n) (M := M)] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M] [T2Space M] [SecondCountableTopology M] in
/-- A point of a chart has arbitrarily small neighbourhoods that are convex and compact in the
chart. -/
private lemma exists_convex_nhd (a : M) {x : M} (hx : x ∈ (chartAt (Coordinates n) a).source)
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ Q : Set (Coordinates n), IsCompact Q ∧ Convex ℝ Q ∧
      Q ⊆ (chartAt (Coordinates n) a).target ∧
      (chartAt (Coordinates n) a).symm '' Q ∈ 𝓝 x ∧ (chartAt (Coordinates n) a).symm '' Q ⊆ U := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((chartAt (Coordinates n) a).isOpen_inter_preimage_symm hU).mem_nhds
      ⟨(chartAt (Coordinates n) a).map_source hx, by
        rwa [mem_preimage, (chartAt (Coordinates n) a).left_inv hx]⟩)
  refine ⟨_, isCompact_closedBall _ r, convex_closedBall _ r, h.trans inter_subset_left,
    Filter.mem_of_superset (((chartAt (Coordinates n) a).isOpen_image_symm_of_subset_target
      Metric.isOpen_ball ((Metric.ball_subset_closedBall.trans h).trans inter_subset_left)).mem_nhds
        ⟨_, Metric.mem_ball_self hr, (chartAt (Coordinates n) a).left_inv hx⟩)
      (image_mono Metric.ball_subset_closedBall), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (h hz).2

/-- The local statement holds near every compact set. -/
private lemma deRhamNear_of_isCompact (I : SingularIntegrationSource (n := n) (M := M)) {K : Set M}
    (hK : IsCompact K) : DeRhamNear n K := by
  have h₁ (a : M) {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (chartAt (Coordinates n) a).source) :
      DeRhamNear n K := by
    refine deRhamNear_of_basis I (𝒞 := {C | ∃ Q : Set (Coordinates n), IsCompact Q ∧ Convex ℝ Q ∧
      Q ⊆ (chartAt (Coordinates n) a).target ∧ (chartAt (Coordinates n) a).symm '' Q = C})
      ?_ ?_ ?_ hK fun x hx U hU hxU => ?_
    · rintro _ ⟨Q, hQ, -, hQt, rfl⟩
      exact (hQ.image_of_continuousOn
        ((chartAt (Coordinates n) a).continuousOn_symm.mono hQt)).isClosed
    · rintro _ ⟨Q, hQ, hQc, hQt, rfl⟩
      exact deRhamNear_of_convex I a hQ hQc hQt
    · rintro _ ⟨Q, hQ, hQc, hQt, rfl⟩ _ ⟨Q', hQ', hQc', hQt', rfl⟩
      exact ⟨Q ∩ Q', hQ.inter hQ', hQc.inter hQc', inter_subset_left.trans hQt,
        (chartAt (Coordinates n) a).symm.injOn.image_inter hQt hQt'⟩
    · obtain ⟨Q, hQ, hQc, hQt, hQx, hQU⟩ := exists_convex_nhd a (hKa hx) hU hxU
      exact ⟨_, ⟨Q, hQ, hQc, hQt, rfl⟩, hQx, hQU⟩
  refine deRhamNear_of_basis I
    (𝒞 := {C | IsCompact C ∧ ∃ a, C ⊆ (chartAt (Coordinates n) a).source})
    (fun C hC => hC.1.isClosed) (fun C hC => hC.2.elim fun a ha => h₁ a hC.1 ha)
    (fun C hC C' hC' => ⟨hC.1.inter hC'.1, hC.2.imp fun a ha => inter_subset_left.trans ha⟩) hK
    fun x _ U hU hxU => ?_
  obtain ⟨Q, hQ, -, hQt, hQx, hQU⟩ :=
    exists_convex_nhd x (mem_chart_source (Coordinates n) x) hU hxU
  refine ⟨_, ⟨hQ.image_of_continuousOn
    ((chartAt (Coordinates n) x).continuousOn_symm.mono hQt), x, ?_⟩, hQx, hQU⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (chartAt (Coordinates n) x).map_target (hQt hz)

/-- The local statement holds near a closed set covered by a locally finite family of disjoint
relatively compact open sets. -/
private lemma deRhamNear_of_disjoint_cover (I : SingularIntegrationSource (n := n) (M := M))
    {F : Set M} (hF : IsClosed F) {W L : ℕ → Set M} (hW : ∀ i, IsOpen (W i))
    (hL : ∀ i, IsCompact (L i)) (hWL : ∀ i, W i ⊆ L i)
    (hd : Pairwise (Function.onFun Disjoint W)) (hf : LocallyFinite W) (hFW : F ⊆ ⋃ i, W i) :
    DeRhamNear n F := by
  have hcl (i : ℕ) : IsClosed (F ∩ W i) := by
    have h : F ∩ W i = F \ ⋃ (j) (_ : j ≠ i), W j := by
      ext x
      refine and_congr_right fun hx => ⟨fun hi h => ?_, fun h => ?_⟩
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
        exact Set.disjoint_left.1 (hd hj) hxj hi
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hFW hx)
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact (h (mem_iUnion₂.2 ⟨j, hji, hj⟩)).elim
    rw [h]
    exact hF.sdiff (isOpen_iUnion fun j => isOpen_iUnion fun _ => hW j)
  have h := DeRhamNear.iUnion hcl hW (fun i => inter_subset_right) hd hf fun i =>
    deRhamNear_of_isCompact I ((hL i).of_isClosed_subset (hcl i) (inter_subset_right.trans (hWL i)))
  rwa [← inter_iUnion, inter_eq_self_of_subset_left hFW] at h

/-- The local statement holds near all of `M`. -/
private lemma deRhamNear_univ (I : SingularIntegrationSource (n := n) (M := M)) :
    DeRhamNear n (univ : Set M) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Coordinates n) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  let C := (CompactExhaustion.choice M).shiftr
  have hC₀ : C 0 = ∅ := rfl
  have key {F : Set M} (hF : IsClosed F) (e : ℕ)
      (h : F ⊆ ⋃ k : ℕ, interior (C (2 * k + e + 2)) \ C (2 * k + e)) : DeRhamNear n F := by
    refine deRhamNear_of_disjoint_cover I hF (L := fun k => C (2 * k + e + 2))
      (fun k => isOpen_interior.sdiff (C.isCompact _).isClosed) (fun k => C.isCompact _)
      (fun k => sdiff_subset.trans interior_subset) ?_ (fun x => ?_) h
    · refine (pairwise_disjoint_on _).2 fun i j hij => Set.disjoint_left.2 fun x hx hx' => hx'.2 ?_
      exact C.subset (by lia) (interior_subset hx.1)
    · obtain ⟨N, hN⟩ := C.exists_mem_nhds x
      refine ⟨C N, hN, (finite_lt_nat N).subset ?_⟩
      rintro k ⟨y, hy, hyN⟩
      by_contra hk
      exact hy.2 (C.subset (by simp only [mem_ofPred_eq, not_lt] at hk; lia) hyN)
  have hcov : (⋃ k : ℕ, interior (C (2 * k + 0 + 2)) \ C (2 * k + 0))ᶜ ⊆
      ⋃ k : ℕ, interior (C (2 * k + 1 + 2)) \ C (2 * k + 1) := by
    intro x hx
    have h₁ : C.find x ≠ 0 := fun h => (hC₀ ▸ (h ▸ C.mem_find x : x ∈ C 0) : x ∈ (∅ : Set M))
    have h₂ (m : ℕ) (h : C.find x = m + 1) : x ∈ interior (C (m + 2)) \ C m :=
      ⟨C.subset_interior_succ _ (h ▸ C.mem_find x), fun hm => by
        have := C.mem_iff_find_le.1 hm
        lia⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h₁
    rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
    · exact (hx (mem_iUnion.2 ⟨k, h₂ (2 * k) (hk ▸ hm)⟩)).elim
    · exact mem_iUnion.2 ⟨k, h₂ (2 * k + 1) (hk ▸ hm)⟩
  have ho (e : ℕ) : IsOpen (⋃ k : ℕ, interior (C (2 * k + e + 2)) \ C (2 * k + e)) :=
    isOpen_iUnion fun k => isOpen_interior.sdiff (C.isCompact _).isClosed
  obtain ⟨V, hV, hAV, hVB⟩ := normal_exists_closure_subset (ho 0).isClosed_compl (ho 1) hcov
  have h := DeRhamNear.union I hV.isClosed_compl isClosed_closure (key hV.isClosed_compl 0
    (compl_subset_comm.1 hAV)) (key isClosed_closure 1 hVB) (key (hV.isClosed_compl.inter
      isClosed_closure) 1 (inter_subset_right.trans hVB))
  have hu : Vᶜ ∪ closure V = univ :=
    eq_univ_of_forall fun x => (em (x ∈ V)).symm.imp_right fun hx => subset_closure hx
  rwa [hu] at h

omit [T2Space M] [SecondCountableTopology M] in
/-- The local statement near all of `M` makes integration a quasi-isomorphism. -/
private lemma quasiIso_of_deRhamNear (I : SingularIntegrationSource (n := n) (M := M))
    (h : DeRhamNear n (univ : Set M)) : QuasiIso I.map := by
  have hd (p : ℕ) (η : GlobalForms ℝ (Coordinates n) M p) :
      ((realDeRhamComplex (n := n) (M := M)).d p (p + 1)).hom η = d ℝ (Coordinates n) M p η := by
    simp only [realDeRhamComplex, CochainComplex.of_d]
    rfl
  have hv (p : ℕ) (η : GlobalForms ℝ (Coordinates n) M p) :
      smoothCochainValue (n := n) ℝ p ((I.map.f p).hom η) = period η := funext (I.normalized p η)
  -- the global form of the local statement
  have key (p : ℕ) (α : GlobalForms ℝ (Coordinates n) M (p + 1)) (c : Simplex n M p → ℝ)
      (hα : d ℝ (Coordinates n) M (p + 1) α = 0) (hc : period α = coboundary c) :
      ∃ η : GlobalForms ℝ (Coordinates n) M p, d ℝ (Coordinates n) M p η = α ∧
        IsCoboundaryOn univ fun σ => period η σ - c σ := by
    obtain ⟨η, V, -, hV, hη, hb⟩ := h p α c univ isOpen_univ subset_rfl (fun x _ => hα ▸ rfl)
      fun σ _ => congrFun hc σ
    exact ⟨η, form_ext fun x => hη x (hV (mem_univ x)), hb.mono hV⟩
  have hsurj (p : ℕ) (y : (smoothSingularCochains (n := n) (M := M) ℝ).X p)
      (hy : ((smoothSingularCochains (n := n) (M := M) ℝ).d p (p + 1)).hom y = 0) :
      ∃ η : GlobalForms ℝ (Coordinates n) M p, d ℝ (Coordinates n) M p η = 0 ∧
        IsCoboundaryOn univ fun σ => period η σ - smoothCochainValue (n := n) ℝ p y σ := by
    refine key p 0 _ (map_zero _) ?_
    rw [← value_d, hy]
    funext σ
    have h₀ := period_sub I (0 : GlobalForms ℝ (Coordinates n) M (p + 1)) 0 σ
    rw [sub_self, sub_self] at h₀
    exact h₀
  refine ⟨fun i => ?_⟩
  cases i with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    refine quasiIso_of_elements _ (fun (α : GlobalForms ℝ (Coordinates n) M 0) hα y hy => ?_)
      fun y hy => ?_
    · have h₀ : (I.map.f 0).hom α = 0 := hy.symm.trans (congrArg (fun f => f.hom y)
        ((smoothSingularCochains (n := n) (M := M) ℝ).shape 0 0 (by simp)))
      refine ⟨0, (map_zero _).trans (form_ext fun x => ?_)⟩
      have hx := period_degree_zero α (constSimplex 0 x) (x := x) ⟨default, rfl⟩
      rw [← hv, h₀] at hx
      ext v
      rw [Subsingleton.elim v 0, ← hx]
      rfl
    · obtain ⟨η, hη, hb⟩ := hsurj 0 y hy
      refine ⟨η, (hd 0 η).trans hη, 0, value_ext fun σ => ?_⟩
      rw [map_zero, add_zero]
      exact (congrFun (hv 0 η) σ).trans (sub_eq_zero.1 (hb σ (subset_univ _)))
  | succ q =>
    rw [quasiIsoAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp)]
    refine quasiIso_of_elements _ (fun (α : GlobalForms ℝ (Coordinates n) M (q + 1)) hα y hy => ?_)
      fun y hy => ?_
    · obtain ⟨η, hη, -⟩ := key q α (smoothCochainValue (n := n) ℝ q y) ((hd _ α).symm.trans hα)
        (by rw [← value_d, ← hv]; exact congrArg (smoothCochainValue (n := n) ℝ (q + 1)) hy.symm)
      exact ⟨η, (hd q η).trans hη⟩
    · obtain ⟨η, hη, b, hb⟩ := hsurj (q + 1) y hy
      obtain ⟨w, hw⟩ : ∃ w : (smoothSingularCochains (n := n) (M := M) ℝ).X q,
          smoothCochainValue (n := n) ℝ q w = b := ⟨dual b, funext (dual_apply b)⟩
      refine ⟨η, (hd _ η).trans hη, w, value_ext fun σ => ?_⟩
      have h₁ := congrFun (value_d w) σ
      rw [hw, ← hb σ (subset_univ _)] at h₁
      exact ((congrFun (hv _ η) σ).trans (add_sub_cancel _ _).symm).trans
        (congrArg (smoothCochainValue (n := n) ℝ (q + 1) y σ + ·) h₁.symm)

end Global

end MathlibExt.AlgebraicGeometry.SmoothSingularDeRham

open MathlibExt.AlgebraicGeometry.SmoothSingularDeRham

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M] [SmoothSingularSource (n := n) (M := M)]

/-- The genuine de Rham theorem concerns the same actual integration map. -/
theorem native_smooth_singular_integration_quasiIso [T2Space M] [SecondCountableTopology M]
    (I : SingularIntegrationSource (n := n) (M := M)) : QuasiIso I.map :=
  quasiIso_of_deRhamNear I (deRhamNear_univ I)
