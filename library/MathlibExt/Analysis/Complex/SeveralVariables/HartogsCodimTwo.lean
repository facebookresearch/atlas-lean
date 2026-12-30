/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hartogs extension across a linear subspace of codimension two

Let `E` be a finite-dimensional complex normed space and `U` an open subset of `ℂ × ℂ × E`. A
function complex differentiable on `U` minus the subspace `P = {z₀ = z₁ = 0}` of codimension two
extends to a function complex differentiable on `U`, and the extension is unique on `U`
(`eqOn_of_eqOn_diff_codimTwo`). As a total function it is unique only once normalised to be `0`
outside `U`: `existsUnique_zeroOutside_differentiableOn_eqOn_diff_codimTwo` gives this unique
zero-outside representative. For `ℂⁿ`, `n ≥ 2`, with the subspace `{z₀ = z₁ = 0}`, this is
`existsUnique_zeroOutside_differentiableOn_eqOn_diff_codimTwo_pi`.

The compact Hartogs extension theorem does not apply, since `P ∩ U` is not compact in general
(when `E ≠ 0`). Instead, near a
point `(0, 0, w₀)` of `P`, the extension is the Cauchy integral in the first variable,
`(z₀, z₁, w) ↦ (2πi)⁻¹ ∮_{|ζ| = ρ} f(ζ, z₁, w) / (ζ - z₀) dζ`. The circle `|ζ| = ρ` avoids `P`, so
this is complex differentiable in all variables, by differentiation under the integral sign. It
agrees with `f` where `z₁ ≠ 0` by the one-variable Cauchy formula, hence off `P` by continuity.

## Main declarations

All in the namespace `MathlibExt.SeveralComplexVariables`:

* `codimTwoLocus`: the set `{p : ℂ × ℂ × E | p.1 = 0 ∧ p.2.1 = 0}`.
* `eqOn_of_eqOn_diff_codimTwo`: uniqueness on `U`.
* `exists_differentiableOn_eqOn_diff_codimTwo` and
  `existsUnique_zeroOutside_differentiableOn_eqOn_diff_codimTwo`.
* `existsUnique_zeroOutside_differentiableOn_eqOn_diff_codimTwo_pi`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Section 1.1, Exercise 1.1.20.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public noncomputable section

open Filter Topology Metric Set Complex Real
open scoped Interval

namespace MathlibExt.SeveralComplexVariables

variable {E : Type*}

variable (E) in
/-- The set `{z₀ = z₁ = 0}` of `ℂ × ℂ × E`; when `E` is a complex vector space, it is a complex
linear subspace of codimension two. -/
def codimTwoLocus : Set (ℂ × ℂ × E) :=
  {p | p.1 = 0 ∧ p.2.1 = 0}

/-- A point lies in `codimTwoLocus E` exactly when its first two coordinates vanish. -/
theorem mem_codimTwoLocus {p : ℂ × ℂ × E} : p ∈ codimTwoLocus E ↔ p.1 = 0 ∧ p.2.1 = 0 :=
  Iff.rfl

section Topological

variable [TopologicalSpace E]

/-- For a topological space `E`, the set `codimTwoLocus E` is closed. The case of a normed additive
commutative group `E` is the special case. -/
theorem isClosed_codimTwoLocus : IsClosed (codimTwoLocus E) :=
  (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)

/-- Every point is a limit of points off the subspace of codimension two, through points of the
form `(p₀, p₁ + ε, p₂)`. -/
private theorem neBot_nhdsWithin_compl (p : ℂ × ℂ × E) :
    (𝓝[(codimTwoLocus E)ᶜ] p).NeBot := by
  have ht : Tendsto (fun ε : ℂ => ((p.1, p.2.1 + ε, p.2.2) : ℂ × ℂ × E)) (𝓝[≠] 0)
      (𝓝[(codimTwoLocus E)ᶜ] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun ε : ℂ => ((p.1, p.2.1 + ε, p.2.2) : ℂ × ℂ × E) := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
      simpa using h
    · by_cases hp : p.2.1 = 0
      · filter_upwards [self_mem_nhdsWithin] with ε hε h
        exact hε (by simpa [hp] using h.2)
      · have : ∀ᶠ ε : ℂ in 𝓝 0, p.2.1 + ε ≠ 0 :=
          (continuous_const.add continuous_id).continuousAt.eventually_ne (by simpa using hp)
        filter_upwards [nhdsWithin_le_nhds this] with ε hε h
        exact hε (by simpa using h.2)
  exact ht.neBot

/-- **Uniqueness.** Let `E` be a topological space (no group structure, complex structure or finite
dimension is needed) and `U ⊆ ℂ × ℂ × E` open. Two functions `ℂ × ℂ × E → ℂ` continuous on `U`
that agree on `U \ {z₀ = z₁ = 0}` agree on `U`. The case of a normed additive commutative group `E`
is the special case. -/
theorem eqOn_of_eqOn_diff_codimTwo {U : Set (ℂ × ℂ × E)} (hU : IsOpen U) {F G : ℂ × ℂ × E → ℂ}
    (hF : ContinuousOn F U) (hG : ContinuousOn G U) (h : EqOn F G (U \ codimTwoLocus E)) :
    EqOn F G U := by
  intro p hp
  have := neBot_nhdsWithin_compl p
  have hev : F =ᶠ[𝓝[(codimTwoLocus E)ᶜ] p] G := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hp), self_mem_nhdsWithin] with q hq hqP
    exact h ⟨hq, hqP⟩
  exact tendsto_nhds_unique
    (((hF p hp).continuousAt (hU.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds)
    ((((hG p hp).continuousAt (hU.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds).congr'
      hev.symm)

end Topological

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
/-- Every point is a limit of points off the subspace of codimension two, through points of the
form `p + (0, ε, 0)`. -/
private theorem tendsto_add_inr (p : ℂ × ℂ × E) :
    Tendsto (fun ε : ℂ => p + (0, ε, 0)) (𝓝[≠] 0) (𝓝[(codimTwoLocus E)ᶜ] p) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun ε : ℂ => p + (0, ε, 0) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [show ((0 : ℂ), (0 : ℂ), (0 : E)) = 0 from rfl, add_zero] at h
  · by_cases hp : p.2.1 = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε h
      exact hε (by simpa [hp] using h.2)
    · have : ∀ᶠ ε : ℂ in 𝓝 0, p.2.1 + ε ≠ 0 :=
        (continuous_const.add continuous_id).continuousAt.eventually_ne (by simpa using hp)
      filter_upwards [nhdsWithin_le_nhds this] with ε hε h
      exact hε (by simpa using h.2)

/-! ### The local extension by a Cauchy integral -/

variable [FiniteDimensional ℂ E]

/-- The integrand of the Cauchy integral in the first variable. -/
private def cauchyIntegrand (f : ℂ × ℂ × E → ℂ) (ρ : ℝ) (x : ℂ × ℂ × E) (θ : ℝ) : ℂ :=
  deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - x.1)⁻¹ • f (circleMap 0 ρ θ, x.2))

/-- Its derivative in `x`. -/
private def cauchyIntegrandDeriv (f : ℂ × ℂ × E → ℂ) (ρ : ℝ) (x : ℂ × ℂ × E) (θ : ℝ) :
    (ℂ × ℂ × E) →L[ℂ] ℂ :=
  deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - x.1)⁻¹ •
      (fderiv ℂ f (circleMap 0 ρ θ, x.2)).comp
        ((0 : (ℂ × ℂ × E) →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ (ℂ × E))) +
    (((circleMap 0 ρ θ - x.1) ^ 2)⁻¹ * f (circleMap 0 ρ θ, x.2)) •
      ContinuousLinearMap.fst ℂ ℂ (ℂ × E))

omit [FiniteDimensional ℂ E] in
private theorem hasFDerivAt_cauchyIntegrand {f : ℂ × ℂ × E → ℂ} {ρ : ℝ} {x : ℂ × ℂ × E} {θ : ℝ}
    (hne : circleMap 0 ρ θ - x.1 ≠ 0) (hf : DifferentiableAt ℂ f (circleMap 0 ρ θ, x.2)) :
    HasFDerivAt (fun y => cauchyIntegrand f ρ y θ) (cauchyIntegrandDeriv f ρ x θ) x := by
  set c := circleMap 0 ρ θ
  have hu : HasFDerivAt (fun y : ℂ × ℂ × E => c - y.1)
      (-ContinuousLinearMap.fst ℂ ℂ (ℂ × E)) x := (hasFDerivAt_fst).const_sub c
  have hinv := (hasFDerivAt_inv hne).comp x hu
  have hv : HasFDerivAt (fun y : ℂ × ℂ × E => f (c, y.2))
      ((fderiv ℂ f (c, x.2)).comp
        ((0 : (ℂ × ℂ × E) →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ (ℂ × E)))) x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_const c x).prodMk hasFDerivAt_snd)
  have h := (hinv.smul hv).const_smul (deriv (circleMap 0 ρ) θ)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp only [cauchyIntegrandDeriv, c, smul_apply, add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- **Local extension.** Let `p` be a point with `p₀ = 0`, `0 < R` and `ball p R ⊆ U`. A function
complex differentiable on `U` minus the subspace of codimension two agrees, off the subspace, with a
function complex differentiable on a neighbourhood of `p` inside `U`; `U` need not be open. A point
of the subspace is the special case. -/
private theorem exists_local_extension {U : Set (ℂ × ℂ × E)} {f : ℂ × ℂ × E → ℂ}
    (hf : DifferentiableOn ℂ f (U \ codimTwoLocus E)) {p : ℂ × ℂ × E}
    (hp : p.1 = 0) {R : ℝ} (hR : 0 < R) (hRU : ball p R ⊆ U) :
    ∃ V : Set (ℂ × ℂ × E), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∃ G : ℂ × ℂ × E → ℂ,
      DifferentiableOn ℂ G V ∧ EqOn G f (V \ codimTwoLocus E) := by
  set P := codimTwoLocus E
  set ρ := R / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ < R := by linarith
  set V : Set (ℂ × ℂ × E) := ball (0 : ℂ) ρ ×ˢ ball p.2 R
  have hVo : IsOpen V := isOpen_ball.prod isOpen_ball
  have hpV : p ∈ V := ⟨by simp [hp, hρ0], mem_ball_self hR⟩
  -- points `(ζ, y)` with `|ζ| ≤ ρ` and `y` close to `p.2` lie in `ball p R`
  have hmemB : ∀ ζ ∈ closedBall (0 : ℂ) ρ, ∀ y ∈ ball p.2 R,
      ((ζ, y) : ℂ × ℂ × E) ∈ ball p R := by
    intro ζ hζ y hy
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ hy
    rw [hp]
    exact (mem_closedBall.1 hζ).trans_lt hρR
  have hVB : V ⊆ ball p R := fun x hx => by
    have := hmemB x.1 (ball_subset_closedBall hx.1) x.2 hx.2
    simpa using this
  have hVU : V ⊆ U := hVB.trans hRU
  -- the open set off `P` on which `f` is differentiable
  set W := ball p R \ P
  have hWU : W ⊆ U \ P := fun q hq => ⟨hRU hq.1, hq.2⟩
  have hf : DifferentiableOn ℂ f W := hf.mono hWU
  have hWo' : ∀ θ : ℝ, ∀ y ∈ ball p.2 R, ((circleMap 0 ρ θ, y) : ℂ × ℂ × E) ∈ W := by
    intro θ y hy
    refine ⟨hmemB _ (by simp [abs_of_pos hρ0]) y hy, fun h => ?_⟩
    exact circleMap_ne_center hρ0.ne' h.1
  have hne : ∀ θ : ℝ, ∀ x ∈ V, circleMap 0 ρ θ - x.1 ≠ 0 := by
    intro θ x hx h
    have h1 : ‖x.1‖ < ρ := mem_ball_zero_iff.1 hx.1
    rw [sub_eq_zero] at h
    rw [← h, norm_circleMap_zero, abs_of_pos hρ0] at h1
    exact lt_irrefl _ h1
  have hWo : IsOpen W := isOpen_ball.sdiff isClosed_codimTwoLocus
  have hWmem : ∀ q ∈ ball p R, q ∉ P → q ∈ W := fun q h1 h2 => ⟨h1, h2⟩
  clear_value W
  have hfd : ∀ q ∈ W, DifferentiableAt ℂ f q := fun q hq => (hf q hq).differentiableAt
    (hWo.mem_nhds hq)
  have hfc : ContinuousOn f W := hf.continuousOn
  have hfd' : ContinuousOn (fderiv ℂ f) W :=
    (contDiffOn_of_differentiableOn_of_isOpen hWo hf (n := 1)).continuousOn_fderiv_of_isOpen hWo
      le_rfl
  set G : ℂ × ℂ × E → ℂ := fun x =>
    (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, ρ), (ζ - x.1)⁻¹ • f (ζ, x.2)
  have hGeq : ∀ x, G x = (2 * π * I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, cauchyIntegrand f ρ x θ :=
    fun x => by simp only [G, circleIntegral, cauchyIntegrand]
  -- continuity of the pieces on `V × ℝ`
  have hderiv : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * I :=
    funext (deriv_circleMap 0 ρ)
  have hmaps : MapsTo (fun q : (ℂ × ℂ × E) × ℝ => ((circleMap 0 ρ q.2, q.1.2) : ℂ × ℂ × E))
      (V ×ˢ univ) W := fun q hq => hWo' q.2 q.1.2 hq.1.2
  have hcm : Continuous fun q : (ℂ × ℂ × E) × ℝ => ((circleMap 0 ρ q.2, q.1.2) : ℂ × ℂ × E) :=
    ((continuous_circleMap 0 ρ).comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)
  have hfcq : ContinuousOn (fun q : (ℂ × ℂ × E) × ℝ => f (circleMap 0 ρ q.2, q.1.2))
      (V ×ˢ univ) := hfc.comp hcm.continuousOn hmaps
  have hfdq : ContinuousOn (fun q : (ℂ × ℂ × E) × ℝ => fderiv ℂ f (circleMap 0 ρ q.2, q.1.2))
      (V ×ˢ univ) := hfd'.comp hcm.continuousOn hmaps
  have hinvq : ContinuousOn (fun q : (ℂ × ℂ × E) × ℝ => (circleMap 0 ρ q.2 - q.1.1)⁻¹)
      (V ×ˢ univ) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun q hq => hne q.2 q.1 hq.1
  have hint : ContinuousOn (fun q : (ℂ × ℂ × E) × ℝ => cauchyIntegrand f ρ q.1 q.2)
      (V ×ˢ univ) := by
    simp only [cauchyIntegrand, hderiv]
    exact ((continuous_circleMap 0 ρ).comp continuous_snd |>.mul continuous_const).continuousOn.smul
      (hinvq.smul hfcq)
  have hintD : ContinuousOn (fun q : (ℂ × ℂ × E) × ℝ => cauchyIntegrandDeriv f ρ q.1 q.2)
      (V ×ˢ univ) := by
    simp only [cauchyIntegrandDeriv, hderiv]
    refine ((continuous_circleMap 0 ρ).comp continuous_snd |>.mul
      continuous_const).continuousOn.smul ((hinvq.smul (hfdq.clm_comp continuousOn_const)).add
        ((((hinvq.pow 2).congr fun q _ => by simp [inv_pow]).mul hfcq).smul continuousOn_const))
  -- (a) `G` is differentiable on `V`
  have hGd : DifferentiableOn ℂ G V := by
    intro x₀ hx₀
    have hD : ∀ q ∈ V ×ˢ [[(0 : ℝ), 2 * π]],
        fderiv ℂ (fun y => cauchyIntegrand f ρ y q.2) q.1 = cauchyIntegrandDeriv f ρ q.1 q.2 :=
      fun q hq => (hasFDerivAt_cauchyIntegrand (hne q.2 q.1 hq.1)
        (hfd _ (hWo' q.2 q.1.2 hq.1.2))).fderiv
    have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := MeasureTheory.volume) (f := cauchyIntegrand f ρ) (hVo.mem_nhds hx₀)
      (hint.mono (prod_mono subset_rfl (subset_univ _)))
      (fun θ _ x hx => (hasFDerivAt_cauchyIntegrand (hne θ x hx)
        (hfd _ (hWo' θ x.2 hx.2))).differentiableAt.differentiableWithinAt)
      ((hintD.mono (prod_mono subset_rfl (subset_univ _))).congr hD)
    have h' := h.const_smul (2 * π * I : ℂ)⁻¹
    refine (h'.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Eventually.of_forall hGeq
  -- (b) the Cauchy formula where `z₁ ≠ 0`
  have hGf : ∀ x ∈ V, x.2.1 ≠ 0 → G x = f x := by
    intro x hx hx1
    have hW : ∀ ζ ∈ closedBall (0 : ℂ) ρ, ((ζ, x.2) : ℂ × ℂ × E) ∈ W := fun ζ hζ =>
      hWmem _ (hmemB ζ hζ x.2 hx.2) fun h => hx1 h.2
    have := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (f := fun ζ => f (ζ, x.2)) countable_empty hx.1
      (hfc.comp (Continuous.prodMk_left x.2).continuousOn fun ζ hζ => hW ζ hζ)
      (fun ζ hζ => (hfd _ (hW ζ (ball_subset_closedBall hζ.1))).comp ζ
        (differentiableAt_id.prodMk (differentiableAt_const _)))
    exact this
  -- (c) agreement off `P`, by continuity
  refine ⟨V, hVo, hpV, hVU, G, hGd, fun x hx => ?_⟩
  by_cases hx1 : x.2.1 = 0
  · have ht := (tendsto_add_inr (E := E) x).mono_right nhdsWithin_le_nhds
    have hev : (fun ε : ℂ => G (x + (0, ε, 0))) =ᶠ[𝓝[≠] 0] fun ε => f (x + (0, ε, 0)) := by
      filter_upwards [ht (hVo.mem_nhds hx.1), self_mem_nhdsWithin] with ε hε hε0
      exact hGf _ hε (by simpa [hx1] using hε0)
    have hGc := ((hGd x hx.1).differentiableAt (hVo.mem_nhds hx.1)).continuousAt
    have hfc' := (hfd x (hWmem x (hVB hx.1) hx.2)).continuousAt
    exact tendsto_nhds_unique (hGc.tendsto.comp ht) ((hfc'.tendsto.comp ht).congr' hev.symm)
  · exact hGf x hx.1 hx1

/-! ### The extension -/

/-- **Hartogs extension across a subspace of codimension two.** Let `E` be a finite-dimensional
complex normed space, `U ⊆ ℂ × ℂ × E` open, and `f : ℂ × ℂ × E → ℂ` complex differentiable on
`U \ {z₀ = z₁ = 0}`. Then there is `F : ℂ × ℂ × E → ℂ`, complex differentiable on `U`, equal to `f`
on `U \ {z₀ = z₁ = 0}`. -/
theorem exists_differentiableOn_eqOn_diff_codimTwo {U : Set (ℂ × ℂ × E)} (hU : IsOpen U)
    {f : ℂ × ℂ × E → ℂ} (hf : DifferentiableOn ℂ f (U \ codimTwoLocus E)) :
    ∃ F : ℂ × ℂ × E → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U \ codimTwoLocus E) := by
  classical
  set P := codimTwoLocus E
  set F : ℂ × ℂ × E → ℂ := fun x => if x ∈ P then limUnder (𝓝[Pᶜ] x) f else f x
  have hWo : IsOpen (U \ P) := hU.sdiff isClosed_codimTwoLocus
  refine ⟨F, fun p hp => ?_, fun x hx => by simp [F, hx.2]⟩
  by_cases hpP : p ∈ P
  · obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU p hp
    obtain ⟨V, hVo, hpV, hVU, G, hGd, hGf⟩ := exists_local_extension hf hpP.1 hR hRU
    -- `F = G` on `V`
    have hFG : EqOn F G V := by
      intro x hx
      by_cases hxP : x ∈ P
      · have := neBot_nhdsWithin_compl x
        have hGc := ((hGd x hx).differentiableAt (hVo.mem_nhds hx)).continuousAt
        have hlim : Tendsto f (𝓝[Pᶜ] x) (𝓝 (G x)) := by
          refine (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hx), self_mem_nhdsWithin] with y hy hyP
          exact hGf ⟨hy, hyP⟩
        simp only [F, hxP, ite_true]
        exact hlim.limUnder_eq
      · simp only [F, hxP, ite_false]
        exact (hGf ⟨hx, hxP⟩).symm
    exact ((hGd p hpV).differentiableAt (hVo.mem_nhds hpV)).congr_of_eventuallyEq
      (eventually_of_mem (hVo.mem_nhds hpV) hFG) |>.differentiableWithinAt
  · have hev : F =ᶠ[𝓝 p] f := by
      filter_upwards [hWo.mem_nhds ⟨hp, hpP⟩] with x hx
      simp [F, hx.2]
    exact (((hf p ⟨hp, hpP⟩).differentiableAt (hWo.mem_nhds ⟨hp, hpP⟩)).congr_of_eventuallyEq
      hev).differentiableWithinAt

/-- **Hartogs extension across a subspace of codimension two, with uniqueness.** Let `E` be a
finite-dimensional complex normed space, `U ⊆ ℂ × ℂ × E` open, and `f : ℂ × ℂ × E → ℂ` complex
differentiable on `U \ {z₀ = z₁ = 0}`. Then there is a unique `F : ℂ × ℂ × E → ℂ`, complex
differentiable on `U`, equal to `f` on `U \ {z₀ = z₁ = 0}` and zero outside `U`. -/
theorem existsUnique_zeroOutside_differentiableOn_eqOn_diff_codimTwo {U : Set (ℂ × ℂ × E)}
    (hU : IsOpen U) {f : ℂ × ℂ × E → ℂ} (hf : DifferentiableOn ℂ f (U \ codimTwoLocus E)) :
    ∃! F : ℂ × ℂ × E → ℂ, (DifferentiableOn ℂ F U ∧ EqOn F f (U \ codimTwoLocus E)) ∧
      ∀ x ∉ U, F x = 0 := by
  obtain ⟨F, hFd, hFf⟩ := exists_differentiableOn_eqOn_diff_codimTwo hU hf
  classical
  refine ⟨fun x => if x ∈ U then F x else 0, ⟨⟨?_, fun x hx => ?_⟩, fun x hx => ?_⟩, ?_⟩
  · exact hFd.congr fun x hx => by simp [hx]
  · simp [hx.1, hFf hx]
  · simp [hx]
  · rintro G ⟨⟨hGd, hGf⟩, hG0⟩
    funext x
    by_cases hx : x ∈ U
    · simp only [hx, ite_true]
      exact eqOn_of_eqOn_diff_codimTwo hU hGd.continuousOn hFd.continuousOn
        (fun y hy => (hGf hy).trans (hFf hy).symm) hx
    · simp [hx, hG0 x hx]

/-! ### `ℂⁿ`, `n ≥ 2` -/

/-- The coordinates `(z₀, z₁, (z₂, …))` of `ℂⁿ⁺²`. -/
private def piSplit (n : ℕ) : (Fin (n + 2) → ℂ) ≃L[ℂ] ℂ × ℂ × (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z 0, z 1, fun i => z i.succ.succ)
      invFun := fun p => Fin.cons p.1 (Fin.cons p.2.1 p.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => by
        funext i
        refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i
      right_inv := fun p => rfl }

/-- **Hartogs extension across a codimension-two linear subspace of `ℂⁿ⁺²`.** Let `U ⊆ ℂⁿ⁺²` be
open and `f : ℂⁿ⁺² → ℂ` complex differentiable on `U \ {z₀ = z₁ = 0}`. Then there is a unique
`F : ℂⁿ⁺² → ℂ`, complex differentiable on `U`, equal to `f` on `U \ {z₀ = z₁ = 0}` and zero outside
`U`. -/
theorem existsUnique_zeroOutside_differentiableOn_eqOn_diff_codimTwo_pi {n : ℕ}
    {U : Set (Fin (n + 2) → ℂ)} (hU : IsOpen U) {f : (Fin (n + 2) → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (U \ {z | z 0 = 0 ∧ z 1 = 0})) :
    ∃! F : (Fin (n + 2) → ℂ) → ℂ, (DifferentiableOn ℂ F U ∧
      EqOn F f (U \ {z | z 0 = 0 ∧ z 1 = 0})) ∧ ∀ x ∉ U, F x = 0 := by
  set e := piSplit n
  have hP : e.symm ⁻¹' {z : Fin (n + 2) → ℂ | z 0 = 0 ∧ z 1 = 0} = codimTwoLocus (Fin n → ℂ) :=
    by ext p; rfl
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hf' : DifferentiableOn ℂ (f ∘ e.symm) (e.symm ⁻¹' U \ codimTwoLocus (Fin n → ℂ)) := by
    rw [← hP, ← preimage_sdiff]
    exact hf.comp e.symm.differentiableOn (mapsTo_preimage _ _)
  refine ((e.toLinearEquiv.toEquiv.arrowCongr (Equiv.refl ℂ)).existsUnique_congr fun F => ?_).2
    (existsUnique_zeroOutside_differentiableOn_eqOn_diff_codimTwo hU' hf')
  rw [← hP, ← preimage_sdiff]
  exact and_congr (and_congr e.symm.comp_right_differentiableOn_iff.symm
    e.symm.toLinearEquiv.toEquiv.forall_congr_right.symm)
    e.symm.toLinearEquiv.toEquiv.forall_congr_right.symm

end MathlibExt.SeveralComplexVariables
