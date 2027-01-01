/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import MathlibExt.MeasureTheory.Integral.CurveIntegral.StarConvexPoincare

/-!
# Poincaré lemma for 1-forms on simply connected open sets

As in Mathlib, a `1`-form is a map `ω : E → E →L[𝕜] F`, a potential of `ω` on a set `s` is a map
`f : E → F` with `HasFDerivAt f (ω a) a` at every `a ∈ s`, and `ω` is closed on an open set `s`
when it is real-differentiable on `s` with symmetric derivative there,
`fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ s`. Differentiability is part of the condition:
`fderiv` is zero where `ω` is not differentiable, so symmetry alone says nothing there. Mathlib
proves that a closed form with values in a complete space is exact
on an open convex set (`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`), and its
`Mathlib/MeasureTheory/Integral/CurveIntegral/Poincare.lean` names simply connected open sets as
the next step. Here we take it.

If every point of an open simply connected set `U` has a neighbourhood on which `ω` has a
potential, then `ω` has a potential on all of `U`. The proof builds the covering space of local
potentials: the set `U × F`, topologized by the graphs `{(y, g y) | y ∈ V}` of the potentials `g`
of `ω` on open convex sets `V`. Two potentials on an open convex set that agree at one point agree
everywhere (`IsOpen.eqOn_of_fderiv_eq`), so these graphs form a basis, and the
projection to `U` is a covering map. Since `U` is simply connected and locally path connected,
the identity of `U` lifts to a continuous section
(`IsCoveringMap.existsUnique_continuousMap_lifts`), and the second coordinate of the section is a
potential: near each point it agrees with one of the local potentials.

## Main results

* `IsSimplyConnected.exists_forall_hasFDerivAt_of_forall_exists_nhds`: local potentials on an
  open simply connected set give a potential on the whole set.
* `IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric`: a real-differentiable closed
  `1`-form with values in a complete space on an open simply connected set is exact.
* `IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`: a real `1`-form
  with values in a complete space that is `Cⁿ`, `n ≥ 1` (so real-differentiable), with symmetric
  derivative on an open simply connected set has a `Cⁿ⁺¹` potential there.
-/

public section

open Filter Function Metric Set Topology TopologicalSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace SimplyConnectedPoincare

variable [NormedSpace ℝ E] {U : Set E} {ω : E → E →L[𝕜] F}

/-- The set `U × F`, which carries the topology of local potentials of `ω`. -/
private def PotentialGerm (U : Set E) (_ω : E → E →L[𝕜] F) : Type _ := U × F

/-- The graph over `V` of a map `g`, as a set of `PotentialGerm U ω`. -/
private def graph (U : Set E) (ω : E → E →L[𝕜] F) (V : Set E) (g : E → F) :
    Set (PotentialGerm U ω) :=
  {z | ((z.1 : U) : E) ∈ V ∧ z.2 = g z.1}

/-- The graphs of the potentials of `ω` on open convex sets. -/
private def potentialGraphs (U : Set E) (ω : E → E →L[𝕜] F) : Set (Set (PotentialGerm U ω)) :=
  {S | ∃ V : Set E, ∃ g : E → F, IsOpen V ∧ Convex ℝ V ∧ (∀ a ∈ V, HasFDerivAt g (ω a) a) ∧
    S = graph U ω V g}

private instance : TopologicalSpace (PotentialGerm U ω) := generateFrom (potentialGraphs U ω)

/-- The projection of `PotentialGerm U ω` to `U`. -/
private def proj (U : Set E) (ω : E → E →L[𝕜] F) : PotentialGerm U ω → U := fun z => z.1

/-- Two potentials on an open convex set that agree at one point agree on the set. -/
private lemma eqOn_of_hasFDerivAt {V : Set E} (hVo : IsOpen V) (hVc : Convex ℝ V) {g₁ g₂ : E → F}
    (h₁ : ∀ a ∈ V, HasFDerivAt g₁ (ω a) a) (h₂ : ∀ a ∈ V, HasFDerivAt g₂ (ω a) a) {x : E}
    (hx : x ∈ V) (hx' : g₁ x = g₂ x) : EqOn g₁ g₂ V :=
  hVo.eqOn_of_fderiv_eq hVc.isPreconnected
    (fun a ha => (h₁ a ha).differentiableAt.differentiableWithinAt)
    (fun a ha => (h₂ a ha).differentiableAt.differentiableWithinAt)
    (fun a ha => by rw [(h₁ a ha).fderiv, (h₂ a ha).fderiv]) hx hx'

private lemma isOpen_graph {V : Set E} {g : E → F} (hVo : IsOpen V) (hVc : Convex ℝ V)
    (hg : ∀ a ∈ V, HasFDerivAt g (ω a) a) : IsOpen (graph U ω V g) :=
  isOpen_generateFrom_of_mem ⟨V, g, hVo, hVc, hg, rfl⟩

variable (hloc : ∀ x ∈ U, ∃ t ∈ 𝓝 x, ∃ f : E → F, ∀ a ∈ t, HasFDerivAt f (ω a) a)
include hloc

/-- Every point lies on the graph of a local potential over an open convex set inside any given
neighbourhood of its base point. -/
private lemma exists_mem_graph (z : PotentialGerm U ω) {N : Set E}
    (hN : N ∈ 𝓝 ((z.1 : U) : E)) :
    ∃ V : Set E, ∃ g : E → F, IsOpen V ∧ Convex ℝ V ∧ (∀ a ∈ V, HasFDerivAt g (ω a) a) ∧
      V ⊆ N ∧ z ∈ graph U ω V g := by
  obtain ⟨t, ht, f, hf⟩ := hloc (z.1 : U) (z.1 : U).2
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hN)
  refine ⟨ball ((z.1 : U) : E) r, fun y => f y + (z.2 - f (z.1 : U)), isOpen_ball,
    convex_ball _ _, fun a ha => (hf a (hrt ha).1).add_const _, fun a ha => (hrt ha).2,
    mem_ball_self hr, ?_⟩
  simp

private lemma isTopologicalBasis : IsTopologicalBasis (potentialGraphs U ω) := by
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨V₁, g₁, hV₁, hV₁c, hg₁, rfl⟩ _ ⟨V₂, g₂, hV₂, hV₂c, hg₂, rfl⟩ z ⟨hz₁, hz₂⟩
    have heq : EqOn g₁ g₂ (V₁ ∩ V₂) :=
      eqOn_of_hasFDerivAt (hV₁.inter hV₂) (hV₁c.inter hV₂c) (fun a ha => hg₁ a ha.1)
        (fun a ha => hg₂ a ha.2) ⟨hz₁.1, hz₂.1⟩ (hz₁.2.symm.trans hz₂.2)
    refine ⟨graph U ω (V₁ ∩ V₂) g₁,
      ⟨_, g₁, hV₁.inter hV₂, hV₁c.inter hV₂c, fun a ha => hg₁ a ha.1, rfl⟩,
      ⟨⟨hz₁.1, hz₂.1⟩, hz₁.2⟩, fun w hw => ⟨⟨hw.1.1, hw.2⟩, hw.1.2, hw.2.trans (heq hw.1)⟩⟩
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨V, g, hV, hVc, hg, -, hz⟩ := exists_mem_graph hloc z univ_mem
    exact ⟨_, ⟨V, g, hV, hVc, hg, rfl⟩, hz⟩

private lemma continuous_proj : Continuous (proj U ω) := by
  refine continuous_iff_continuousAt.mpr fun z => tendsto_subtype_rng.mpr ?_
  intro N hN
  obtain ⟨V, g, hV, hVc, hg, hVN, hz⟩ := exists_mem_graph hloc z hN
  exact mem_map.mpr (mem_of_superset ((isOpen_graph hV hVc hg).mem_nhds hz) fun w hw => hVN hw.1)

private lemma isCoveringMap : IsCoveringMap (proj U ω) := by
  intro x₀
  obtain ⟨t, ht, g, hg⟩ := hloc x₀ x₀.2
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
  set B := ball (x₀ : E) r
  have hgB : ∀ a ∈ B, HasFDerivAt g (ω a) a := fun a ha => hg a (hrt ha)
  set W : Set U := {y | (y : E) ∈ B}
  have hW : IsOpen W := isOpen_ball.preimage continuous_subtype_val
  -- The fibre is discrete: each of its points is cut out by the graph of a shifted `g`.
  have hdisc : DiscreteTopology (proj U ω ⁻¹' {x₀}) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun e => isOpen_induced_iff.mpr
      ⟨graph U ω B (fun y => g y + ((e : PotentialGerm U ω).2 - g x₀)),
        isOpen_graph isOpen_ball (convex_ball _ _) fun a ha => (hgB a ha).add_const _, ?_⟩
    ext e'
    have he : (e : PotentialGerm U ω).1 = x₀ := e.2
    have he' : (e' : PotentialGerm U ω).1 = x₀ := e'.2
    simp only [mem_preimage, graph, mem_ofPred_eq, mem_singleton_iff, he', add_sub_cancel]
    refine ⟨fun h => Subtype.ext (Prod.ext (he'.trans he.symm) h.2), fun h => ?_⟩
    subst h
    exact ⟨mem_ball_self hr, rfl⟩
  refine ⟨hdisc, W, mem_ball_self hr, hW, hW.preimage (continuous_proj hloc), ?_⟩
  -- Over `B`, a point `(y, c)` corresponds to `(y, c - g y + g x₀)`, with `c - g y` locally
  -- constant.
  refine ⟨{ toFun := fun z => (⟨(z : PotentialGerm U ω).1, z.2⟩,
              ⟨(x₀, (z : PotentialGerm U ω).2 - g (z : PotentialGerm U ω).1 + g x₀), rfl⟩)
            invFun := fun w => ⟨((w.1 : U), (w.2 : PotentialGerm U ω).2 + g (w.1 : U) - g x₀),
              w.1.2⟩
            left_inv := fun z => ?_
            right_inv := fun w => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun z => rfl⟩
  · apply Subtype.ext
    refine Prod.ext rfl ?_
    change (z : PotentialGerm U ω).2 - g _ + g x₀ + g _ - g x₀ = _
    abel
  · have hw : (w.2 : PotentialGerm U ω).1 = x₀ := w.2.2
    refine Prod.ext rfl (Subtype.ext (Prod.ext hw.symm ?_))
    change (w.2 : PotentialGerm U ω).2 + g _ - g x₀ - g _ + g x₀ = _
    abel
  · refine Continuous.prodMk
      (((continuous_proj hloc).comp continuous_subtype_val).subtype_mk _) ?_
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr ?_)
    intro z
    have hz : (z : PotentialGerm U ω) ∈ graph U ω B
        (fun y => g y + ((z : PotentialGerm U ω).2 - g (z : PotentialGerm U ω).1)) :=
      ⟨z.2, by simp⟩
    filter_upwards [(continuous_subtype_val.tendsto z).eventually
      ((isOpen_graph isOpen_ball (convex_ball _ _)
        fun a ha => (hgB a ha).add_const _).mem_nhds hz)] with z' hz'
    refine Subtype.ext (Prod.ext rfl ?_)
    change (z' : PotentialGerm U ω).2 - _ + _ = (z : PotentialGerm U ω).2 - _ + _
    rw [hz'.2]
    abel
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun w => ?_) _
    refine ((isTopologicalBasis hloc).nhds_hasBasis).tendsto_right_iff.mpr ?_
    rintro _ ⟨⟨V, g', hV, hVc, hg', rfl⟩, hwV, hwg⟩
    have heq : EqOn g' (fun y => g y + ((w.2 : PotentialGerm U ω).2 - g x₀)) (V ∩ B) :=
      eqOn_of_hasFDerivAt (hV.inter isOpen_ball) (hVc.inter (convex_ball _ _))
        (fun a ha => hg' a ha.1) (fun a ha => (hgB a ha.2).add_const _) ⟨hwV, w.1.2⟩
        (by rw [← hwg]; dsimp only; abel)
    have h₁ : ∀ᶠ w' in 𝓝 w, ((w'.1 : U) : E) ∈ V :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).tendsto w
        |>.eventually (hV.mem_nhds hwV)
    have h₂ : ∀ᶠ w' in 𝓝 w, w'.2 = w.2 :=
      continuous_snd.tendsto w |>.eventually (isOpen_discrete {w.2} |>.mem_nhds rfl)
    filter_upwards [h₁, h₂] with w' hw'₁ hw'₂
    refine ⟨hw'₁, ?_⟩
    change (w'.2 : PotentialGerm U ω).2 + g (w'.1 : U) - g x₀ = g' (w'.1 : U)
    rw [heq ⟨hw'₁, w'.1.2⟩, hw'₂]
    beta_reduce
    abel

end SimplyConnectedPoincare

open SimplyConnectedPoincare in
/-- **Local potentials on simply connected sets.** Let `U` be an open simply connected subset of a
real normed space `E` (Mathlib's topological `IsSimplyConnected`), and let `ω : E → E →L[𝕜] F`,
where `𝕜` is `ℝ` or `ℂ` and `E` and `F` are normed spaces over `𝕜`. If every point `x ∈ U` has a
neighbourhood `t` on which `ω` has a potential, that is, some `f : E → F` with derivative (over
`𝕜`) `ω a` at every `a ∈ t`, then some `f : E → F` has derivative `ω a` at every `a ∈ U`.

Derived here: the projection to `U` of the space of germs of local potentials is a covering map,
through which the identity of `U` lifts. -/
theorem IsSimplyConnected.exists_forall_hasFDerivAt_of_forall_exists_nhds [NormedSpace ℝ E]
    {U : Set E} {ω : E → E →L[𝕜] F} (hU : IsOpen U) (hUs : IsSimplyConnected U)
    (hloc : ∀ x ∈ U, ∃ t ∈ 𝓝 x, ∃ f : E → F, ∀ a ∈ t, HasFDerivAt f (ω a) a) :
    ∃ f : E → F, ∀ a ∈ U, HasFDerivAt f (ω a) a := by
  classical
  have := hUs.simplyConnectedSpace
  have := hU.locallyPathConnectedSpace
  obtain ⟨x₀, hx₀⟩ := hUs.nonempty
  obtain ⟨L, ⟨-, hL⟩, -⟩ := (isCoveringMap hloc).existsUnique_continuousMap_lifts
    (ContinuousMap.id U) ⟨x₀, hx₀⟩ ((⟨x₀, hx₀⟩, 0) : PotentialGerm U ω) rfl
  have hL' : ∀ y : U, (L y : PotentialGerm U ω).1 = y := fun y => congrFun hL y
  refine ⟨fun y => if h : y ∈ U then (L ⟨y, h⟩ : PotentialGerm U ω).2 else 0, fun a ha => ?_⟩
  obtain ⟨V, g, hV, hVc, hg, -, hz⟩ := exists_mem_graph hloc (L ⟨a, ha⟩) univ_mem
  have hev : ∀ᶠ y in 𝓝 (⟨a, ha⟩ : U), L y ∈ graph U ω V g :=
    L.continuous.continuousAt.eventually ((isOpen_graph hV hVc hg).mem_nhds hz)
  rw [nhds_subtype, eventually_comap] at hev
  have hfg : (fun y => if h : y ∈ U then (L ⟨y, h⟩ : PotentialGerm U ω).2 else 0) =ᶠ[𝓝 a] g := by
    filter_upwards [hev, hU.mem_nhds ha] with b hb hbU
    simp only [hbU, ↓reduceDIte]
    rw [(hb ⟨b, hbU⟩ rfl).2, hL']
  have haV : a ∈ V := by
    have := hz.1
    rwa [hL'] at this
  exact (hg a haV).congr_of_eventuallyEq hfg

/-- **Poincaré lemma on simply connected open sets.** Let `U` be an open simply connected subset
of a real normed space `E` (Mathlib's topological `IsSimplyConnected`), and let
`ω : E → E →L[𝕜] F`, where `𝕜` is `ℝ` or `ℂ`, `E` and `F` are normed spaces over `𝕜` and `F`
is a complete real normed space, be real-differentiable on `U` with symmetric derivative,
`fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ U`. Then some `f : E → F` has derivative (over
`𝕜`) `ω a` at every `a ∈ U`.

Derived here from local exactness near each point
(`IsOpen.exists_mem_nhds_forall_hasFDerivAt_of_fderiv_symmetric`, Mathlib's case of open convex
sets applied on balls) and `IsSimplyConnected.exists_forall_hasFDerivAt_of_forall_exists_nhds`. -/
theorem IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric [NormedSpace ℝ E]
    [NormedSpace ℝ F] [CompleteSpace F] {U : Set E} {ω : E → E →L[𝕜] F} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) (hω : DifferentiableOn ℝ ω U)
    (hdω : ∀ a ∈ U, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) :
    ∃ f : E → F, ∀ a ∈ U, HasFDerivAt f (ω a) a := by
  refine hUs.exists_forall_hasFDerivAt_of_forall_exists_nhds hU fun x hx => ?_
  obtain ⟨t, ht, -, f, hf⟩ := hU.exists_mem_nhds_forall_hasFDerivAt_of_fderiv_symmetric hω hdω hx
  exact ⟨t, ht, f, hf⟩

/-- **Smooth potentials on simply connected open sets.** Let `U` be an open simply connected
subset of a real normed space `E` (Mathlib's topological `IsSimplyConnected`), and let
`ω : E → E →L[ℝ] F`, with `F` complete, be `Cⁿ` on `U` for some `n ≥ 1`, `n ∈ ℕ∞`, with
symmetric derivative, `fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ U`. Then there is a
`Cⁿ⁺¹` map `f : E → F` on `U` with derivative `ω a` at every `a ∈ U`.

Derived here from `IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric`. -/
theorem IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {U : Set E} {ω : E → E →L[ℝ] F} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) {n : ℕ∞} (hn : 1 ≤ n) (hω : ContDiffOn ℝ n ω U)
    (hdω : ∀ a ∈ U, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) :
    ∃ f : E → F, ContDiffOn ℝ (n + 1) f U ∧ ∀ a ∈ U, HasFDerivAt f (ω a) a := by
  obtain ⟨f, hf⟩ := hUs.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (hω.differentiableOn (by exact_mod_cast Order.one_le_iff_ne_zero.mp hn)) hdω
  refine ⟨f, ?_, hf⟩
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun a ha ↦ (hf a ha).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hω.congr fun a ha ↦ (hf a ha).fderiv
