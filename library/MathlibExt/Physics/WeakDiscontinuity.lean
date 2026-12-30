/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weak discontinuities travel on acoustic characteristics

A perfect gas flows isentropically in one dimension, with density `ρ > 0`, velocity `u` and
pressure `p = K ρ^γ` (`K > 0`, `γ > 1`), so that on each side of a smooth front `x = b(t)`

  `ρ_t + (ρ u)_x = 0`,   `ρ (u_t + u u_x) + p_x = 0`.

Points of the plane are `(x, t) : ℝ × ℝ`, and `∂ₓ f`, `∂ₜ f` are the partial derivatives
`fderiv ℝ f q (1, 0)` and `fderiv ℝ f q (0, 1)`. The density and velocity are continuous on an
open neighbourhood `U` of the front over an open time interval `J`, and on each side of the
front they agree with functions that are `C¹` on `U` (their one-sided `C¹` extensions). At each
time where the one-sided traces of `(ρ_x, u_x)` differ, the front moves on a characteristic
(`weak_discontinuity_speed`): `b'(t) ∈ {u - c, u + c}` with `c = √(γ p / ρ)`, all evaluated at
`(b(t), t)`. With a jump at every time, as the page assumes, this holds at every time.

## Proof

Continuity of `ρ` and `u` makes the two extensions agree on the front, and the equations hold
for each extension on the front by continuity of its derivatives. Differentiating
`ρ⁻(b(t), t) = ρ⁺(b(t), t)` along the front gives `[ρ_t] = -b' [ρ_x]`, and the same for `u`,
where `[·]` is the jump across the front. Subtracting the equations of the two sides then gives
`(u - b') [ρ_x] + ρ [u_x] = 0` and `ρ (u - b') [u_x] + c² [ρ_x] = 0`, since `p_x = c² ρ_x`. A
nonzero jump forces `(u - b')² = c²`.

## References

* M. Zdanowicz and Z. Peradzyński, *Propagation of weak discontinuities for quasilinear
  hyperbolic systems with coefficients functionally dependent on solutions*, Annales Polonici
  Mathematici 109 (2013), §2, Theorem 2.1 (not read; unverified).
* A. R. Rasmussen, *Thermoviscous Model Equations in Nonlinear Acoustics*, PhD thesis,
  Technical University of Denmark (2009), §3.2 (not read; unverified).
-/

namespace MathlibExt.Physics.WeakDiscontinuity

open Set Filter Topology

variable {U : Set (ℝ × ℝ)} {J : Set ℝ} {b : ℝ → ℝ} {f g : ℝ × ℝ → ℝ}

/-- Points `(b(t) - s, t)` with small `s > 0` lie inside `U` on the left of the front. -/
private theorem tendsto_left (hU : IsOpen U) {t : ℝ} (ht : (b t, t) ∈ U) (htJ : t ∈ J) :
    Tendsto (fun s : ℝ ↦ ((b t - s, t) : ℝ × ℝ)) (𝓝[>] 0)
      (𝓝[{q ∈ U | q.2 ∈ J ∧ q.1 < b q.2}] (b t, t)) := by
  have hc : Tendsto (fun s : ℝ ↦ ((b t - s, t) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (b t, t)) := by
    have : Continuous (fun s : ℝ ↦ ((b t - s, t) : ℝ × ℝ)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩
  have hU' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((b t - s, t) : ℝ × ℝ) ∈ U := hc (hU.mem_nhds ht)
  filter_upwards [hU', self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs, htJ, by linarith [mem_Ioi.1 hs0]⟩

/-- Points `(b(t) + s, t)` with small `s > 0` lie inside `U` on the right of the front. -/
private theorem tendsto_right (hU : IsOpen U) {t : ℝ} (ht : (b t, t) ∈ U) (htJ : t ∈ J) :
    Tendsto (fun s : ℝ ↦ ((b t + s, t) : ℝ × ℝ)) (𝓝[>] 0)
      (𝓝[{q ∈ U | q.2 ∈ J ∧ b q.2 < q.1}] (b t, t)) := by
  have hc : Tendsto (fun s : ℝ ↦ ((b t + s, t) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (b t, t)) := by
    have : Continuous (fun s : ℝ ↦ ((b t + s, t) : ℝ × ℝ)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩
  have hU' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((b t + s, t) : ℝ × ℝ) ∈ U := hc (hU.mem_nhds ht)
  filter_upwards [hU', self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs, htJ, by linarith [mem_Ioi.1 hs0]⟩

/-- Two functions continuous within a set `S` at `q₀` that agree on `S` agree at `q₀`, when `q₀`
is approached by points of `S`. -/
private theorem eq_of_tendsto {S : Set (ℝ × ℝ)} {q₀ : ℝ × ℝ} {φ : ℝ → ℝ × ℝ}
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝[S] q₀)) (hf : ContinuousWithinAt f S q₀)
    (hg : ContinuousWithinAt g S q₀) (hfg : EqOn f g S) : f q₀ = g q₀ := by
  have h1 : Tendsto (f ∘ φ) (𝓝[>] 0) (𝓝 (f q₀)) := hf.tendsto.comp hφ
  have h2 : Tendsto (g ∘ φ) (𝓝[>] 0) (𝓝 (g q₀)) := hg.tendsto.comp hφ
  have hev : f ∘ φ =ᶠ[𝓝[>] 0] g ∘ φ := by
    filter_upwards [hφ self_mem_nhdsWithin] with s hs
    exact hfg hs
  exact tendsto_nhds_unique (h1.congr' hev) h2

/-- On one side `V` of the front, where `ρ, u` agree with `C¹` functions `ρS, uS`, the
equations hold for `ρS, uS` in expanded form at any point `q₀` of `U` approached from `V`. -/
private theorem front_equations {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hVU : V ⊆ U) (hU : IsOpen U)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ U) {φ : ℝ → ℝ × ℝ} (hφ : Tendsto φ (𝓝[>] 0) (𝓝[V] q₀))
    {K γ : ℝ} {ρ u ρS uS : ℝ × ℝ → ℝ} (hρS : ContDiffOn ℝ 1 ρS U) (huS : ContDiffOn ℝ 1 uS U)
    (hρ : EqOn ρ ρS V) (hu : EqOn u uS V) (hpos : ∀ q ∈ V, 0 < ρ q) (hpos₀ : 0 < ρS q₀)
    (hmass : ∀ q ∈ V, fderiv ℝ ρ q (0, 1) + fderiv ℝ (fun q ↦ ρ q * u q) q (1, 0) = 0)
    (hmom : ∀ q ∈ V, ρ q * (fderiv ℝ u q (0, 1) + u q * fderiv ℝ u q (1, 0)) +
      fderiv ℝ (fun q ↦ K * ρ q ^ γ) q (1, 0) = 0) :
    fderiv ℝ ρS q₀ (0, 1) + fderiv ℝ ρS q₀ (1, 0) * uS q₀ + ρS q₀ * fderiv ℝ uS q₀ (1, 0) = 0 ∧
      ρS q₀ * (fderiv ℝ uS q₀ (0, 1) + uS q₀ * fderiv ℝ uS q₀ (1, 0)) +
        K * (γ * ρS q₀ ^ (γ - 1) * fderiv ℝ ρS q₀ (1, 0)) = 0 := by
  have hdρ : ∀ q ∈ U, HasFDerivAt ρS (fderiv ℝ ρS q) q := fun q hq ↦
    ((hρS.differentiableOn (by simp) q hq).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have hdu : ∀ q ∈ U, HasFDerivAt uS (fderiv ℝ uS q) q := fun q hq ↦
    ((huS.differentiableOn (by simp) q hq).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  -- the expanded equations on `V`
  have hG : ∀ q ∈ V, fderiv ℝ ρS q (0, 1) + fderiv ℝ ρS q (1, 0) * uS q +
      ρS q * fderiv ℝ uS q (1, 0) = 0 := by
    intro q hq
    have hev1 : ρ =ᶠ[𝓝 q] ρS := eventuallyEq_of_mem (hV.mem_nhds hq) hρ
    have hev2 : u =ᶠ[𝓝 q] uS := eventuallyEq_of_mem (hV.mem_nhds hq) hu
    have h := hmass q hq
    have hprod : fderiv ℝ (fun q ↦ ρ q * u q) q = fderiv ℝ (fun q ↦ ρS q * uS q) q :=
      (hev1.mul hev2).fderiv_eq
    rw [hev1.fderiv_eq, hprod, show fderiv ℝ (fun q ↦ ρS q * uS q) q = _ from
      ((hdρ q (hVU hq)).mul (hdu q (hVU hq))).fderiv] at h
    simp only [add_apply, smul_apply, smul_eq_mul] at h
    linear_combination h
  have hH : ∀ q ∈ V, ρS q * (fderiv ℝ uS q (0, 1) + uS q * fderiv ℝ uS q (1, 0)) +
      K * (γ * ρS q ^ (γ - 1) * fderiv ℝ ρS q (1, 0)) = 0 := by
    intro q hq
    have hev1 : ρ =ᶠ[𝓝 q] ρS := eventuallyEq_of_mem (hV.mem_nhds hq) hρ
    have hev2 : u =ᶠ[𝓝 q] uS := eventuallyEq_of_mem (hV.mem_nhds hq) hu
    have h := hmom q hq
    have hpq : 0 < ρS q := hρ hq ▸ hpos q hq
    have hpow : fderiv ℝ (fun q ↦ K * ρ q ^ γ) q = fderiv ℝ (fun q ↦ K * ρS q ^ γ) q :=
      (hev1.fun_comp fun y ↦ K * y ^ γ).fderiv_eq
    have hd : fderiv ℝ (fun q ↦ K * ρS q ^ γ) q = _ :=
      (((hdρ q (hVU hq)).rpow_const (Or.inl hpq.ne')).const_mul K).fderiv
    rw [hev2.fderiv_eq, hpow, hd, hρ hq, hu hq] at h
    simp only [smul_apply, smul_eq_mul] at h
    linear_combination h
  -- continuity at `q₀` within `V`
  have hcρ : ContinuousOn (fun q ↦ fderiv ℝ ρS q) U :=
    hρS.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcu : ContinuousOn (fun q ↦ fderiv ℝ uS q) U :=
    huS.continuousOn_fderiv_of_isOpen hU le_rfl
  have c1 (v : ℝ × ℝ) : ContinuousWithinAt (fun q ↦ fderiv ℝ ρS q v) V q₀ :=
    ((hcρ q₀ hq₀).clm_apply continuousWithinAt_const).mono hVU
  have c2 (v : ℝ × ℝ) : ContinuousWithinAt (fun q ↦ fderiv ℝ uS q v) V q₀ :=
    ((hcu q₀ hq₀).clm_apply continuousWithinAt_const).mono hVU
  have c3 : ContinuousWithinAt ρS V q₀ := (hρS.continuousOn q₀ hq₀).mono hVU
  have c4 : ContinuousWithinAt uS V q₀ := (huS.continuousOn q₀ hq₀).mono hVU
  have c5 : ContinuousWithinAt (fun q ↦ ρS q ^ (γ - 1)) V q₀ :=
    c3.rpow_const (Or.inl hpos₀.ne')
  refine ⟨eq_of_tendsto hφ (((c1 _).add ((c1 _).mul c4)).add (c3.mul (c2 _)))
      continuousWithinAt_const hG, ?_⟩
  exact eq_of_tendsto hφ ((c3.mul ((c2 _).add (c4.mul (c2 _)))).add
    (continuousWithinAt_const.mul ((continuousWithinAt_const.mul c5).mul (c1 _))))
    continuousWithinAt_const hH

/-- The sides of the front over `J` inside `U` are open. -/
private theorem isOpen_sides (hU : IsOpen U) (hJ : IsOpen J)
    (hb : ∀ t ∈ J, DifferentiableAt ℝ b t) :
    IsOpen {q ∈ U | q.2 ∈ J ∧ q.1 < b q.2} ∧ IsOpen {q ∈ U | q.2 ∈ J ∧ b q.2 < q.1} := by
  have hbc : ContinuousOn b J := fun s hs ↦ (hb s hs).continuousAt.continuousWithinAt
  have hW : IsOpen {q : ℝ × ℝ | q ∈ U ∧ q.2 ∈ J} := hU.inter (hJ.preimage continuous_snd)
  have hc : ContinuousOn (fun q : ℝ × ℝ ↦ b q.2 - q.1) {q | q ∈ U ∧ q.2 ∈ J} :=
    (hbc.comp (continuous_snd.continuousOn (s := {q : ℝ × ℝ | q ∈ U ∧ q.2 ∈ J}))
      fun q hq ↦ hq.2).sub continuous_fst.continuousOn
  constructor
  · convert hc.isOpen_inter_preimage hW (isOpen_Ioi (a := (0 : ℝ))) using 1
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
    tauto
  · convert hc.isOpen_inter_preimage hW (isOpen_Iio (a := (0 : ℝ))) using 1
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio, sub_neg]
    tauto

/-- Two functions that are `C¹` on `U` and agree along the front have the same derivative along
it: `b' f_x + f_t = b' g_x + g_t` at `(b(t), t)`. -/
private theorem tangential (hU : IsOpen U) (hJ : IsOpen J) (hb : ∀ t ∈ J, DifferentiableAt ℝ b t)
    (hbU : ∀ t ∈ J, (b t, t) ∈ U) (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    (hfg : ∀ τ ∈ J, f (b τ, τ) = g (b τ, τ)) {t : ℝ} (ht : t ∈ J) :
    deriv b t * fderiv ℝ f (b t, t) (1, 0) + fderiv ℝ f (b t, t) (0, 1) =
      deriv b t * fderiv ℝ g (b t, t) (1, 0) + fderiv ℝ g (b t, t) (0, 1) := by
  have hq := hbU t ht
  have hdf : HasFDerivAt f (fderiv ℝ f (b t, t)) (b t, t) :=
    ((hf.differentiableOn (by simp) _ hq).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have hdg : HasDerivAt (fun τ ↦ ((b τ, τ) : ℝ × ℝ)) (deriv b t, 1) t :=
    (hb t ht).hasDerivAt.prodMk (hasDerivAt_id t)
  have hdg' : HasFDerivAt g (fderiv ℝ g (b t, t)) (b t, t) :=
    ((hg.differentiableOn (by simp) _ hq).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun τ ↦ ((b τ, τ) : ℝ × ℝ)) t hdf hdg
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun τ ↦ ((b τ, τ) : ℝ × ℝ)) t hdg' hdg
  have hev : (f ∘ fun τ ↦ ((b τ, τ) : ℝ × ℝ)) =ᶠ[𝓝 t] (g ∘ fun τ ↦ ((b τ, τ) : ℝ × ℝ)) := by
    filter_upwards [hJ.mem_nhds ht] with τ hτ
    exact hfg τ hτ
  have heq := h1.unique (h2.congr_of_eventuallyEq hev)
  have hv : ((deriv b t, 1) : ℝ × ℝ) = deriv b t • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
  exact heq

/-- **Weak discontinuities travel on acoustic characteristics.** Let `U ⊆ ℝ × ℝ` be open (points
`(x, t)`), `J` an open set of times (the page's open interval is a case), and `b` differentiable
on `J` with the front
`{(b(t), t) | t ∈ J}` inside `U`. Let `K > 0` and `γ > 1`. Let the density `ρ > 0` and velocity
`u` be continuous on `U`, and let `ρL, uL` and `ρR, uR` be `C¹` on `U` and agree with `ρ, u` on
the left side `{(x, t) ∈ U | t ∈ J, x < b(t)}` and the right side `{(x, t) ∈ U | t ∈ J, x > b(t)}`
respectively (the one-sided `C¹` extensions). Suppose that at every point of `U` off the front
with `t ∈ J`

  `ρ_t + (ρ u)_x = 0`  and  `ρ (u_t + u u_x) + p_x = 0`  with `p = K ρ^γ`,

where `f_x = fderiv ℝ f q (1, 0)` and `f_t = fderiv ℝ f q (0, 1)`. If at a time `t ∈ J` the
one-sided traces `(∂ₓ ρL, ∂ₓ uL)` and `(∂ₓ ρR, ∂ₓ uR)` differ at `(b(t), t)`, then
`b'(t) = u - c` or `b'(t) = u + c`, where `c = √(γ p / ρ)` and `u`, `ρ`, `p = K ρ^γ` are
evaluated at `(b(t), t)`. The page assumes the jump at every time and concludes at every time;
the theorem is the pointwise form. The functions `ρL, uL, ρR, uR` are this module's reading of
the page's one-sided `C¹` extensions of `ρ` and `u` across the front.

Source: M. Zdanowicz and Z. Peradzyński, *Propagation of weak discontinuities for quasilinear
hyperbolic systems with coefficients functionally dependent on solutions*, Annales Polonici
Mathematici 109 (2013), §2, Theorem 2.1 (not read; unverified). -/
public theorem weak_discontinuity_speed {U : Set (ℝ × ℝ)} (hU : IsOpen U) {J : Set ℝ}
    (hJ : IsOpen J) {b : ℝ → ℝ} (hb : ∀ t ∈ J, DifferentiableAt ℝ b t)
    (hbU : ∀ t ∈ J, (b t, t) ∈ U) {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    {ρ u ρL ρR uL uR : ℝ × ℝ → ℝ} (hρpos : ∀ q ∈ U, 0 < ρ q)
    (hρc : ContinuousOn ρ U) (huc : ContinuousOn u U)
    (hρL : ContDiffOn ℝ 1 ρL U) (hρR : ContDiffOn ℝ 1 ρR U)
    (huL : ContDiffOn ℝ 1 uL U) (huR : ContDiffOn ℝ 1 uR U)
    (hρL_eq : EqOn ρ ρL {q ∈ U | q.2 ∈ J ∧ q.1 < b q.2})
    (hρR_eq : EqOn ρ ρR {q ∈ U | q.2 ∈ J ∧ b q.2 < q.1})
    (huL_eq : EqOn u uL {q ∈ U | q.2 ∈ J ∧ q.1 < b q.2})
    (huR_eq : EqOn u uR {q ∈ U | q.2 ∈ J ∧ b q.2 < q.1})
    (hmass : ∀ q ∈ U, q.2 ∈ J → q.1 ≠ b q.2 →
      fderiv ℝ ρ q (0, 1) + fderiv ℝ (fun q ↦ ρ q * u q) q (1, 0) = 0)
    (hmom : ∀ q ∈ U, q.2 ∈ J → q.1 ≠ b q.2 →
      ρ q * (fderiv ℝ u q (0, 1) + u q * fderiv ℝ u q (1, 0)) +
        fderiv ℝ (fun q ↦ K * ρ q ^ γ) q (1, 0) = 0)
    {t : ℝ} (ht : t ∈ J)
    (hjump : (fderiv ℝ ρL (b t, t) (1, 0), fderiv ℝ uL (b t, t) (1, 0)) ≠
      (fderiv ℝ ρR (b t, t) (1, 0), fderiv ℝ uR (b t, t) (1, 0))) :
    deriv b t = u (b t, t) - √(γ * (K * ρ (b t, t) ^ γ) / ρ (b t, t)) ∨
      deriv b t = u (b t, t) + √(γ * (K * ρ (b t, t) ^ γ) / ρ (b t, t)) := by
  obtain ⟨hVL, hVR⟩ := isOpen_sides hU hJ hb
  have hVLU : {q ∈ U | q.2 ∈ J ∧ q.1 < b q.2} ⊆ U := fun q hq ↦ hq.1
  have hVRU : {q ∈ U | q.2 ∈ J ∧ b q.2 < q.1} ⊆ U := fun q hq ↦ hq.1
  -- the extensions agree with `ρ, u` on the front
  have hfront : ∀ τ ∈ J, ρ (b τ, τ) = ρL (b τ, τ) ∧ ρ (b τ, τ) = ρR (b τ, τ) ∧
      u (b τ, τ) = uL (b τ, τ) ∧ u (b τ, τ) = uR (b τ, τ) := by
    intro τ hτ
    have hq := hbU τ hτ
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact eq_of_tendsto (tendsto_left hU hq hτ) ((hρc _ hq).mono hVLU)
        ((hρL.continuousOn _ hq).mono hVLU) hρL_eq
    · exact eq_of_tendsto (tendsto_right hU hq hτ) ((hρc _ hq).mono hVRU)
        ((hρR.continuousOn _ hq).mono hVRU) hρR_eq
    · exact eq_of_tendsto (tendsto_left hU hq hτ) ((huc _ hq).mono hVLU)
        ((huL.continuousOn _ hq).mono hVLU) huL_eq
    · exact eq_of_tendsto (tendsto_right hU hq hτ) ((huc _ hq).mono hVRU)
        ((huR.continuousOn _ hq).mono hVRU) huR_eq
  have hq₀ := hbU t ht
  obtain ⟨hρ₁, hρ₂, hu₁, hu₂⟩ := hfront t ht
  have hρ₀ := hρpos _ hq₀
  -- the equations hold for both extensions on the front
  obtain ⟨GL, HL⟩ := front_equations hVL hVLU hU hq₀ (tendsto_left hU hq₀ ht) hρL huL hρL_eq
    huL_eq (fun q hq ↦ hρpos q hq.1) (hρ₁ ▸ hρ₀)
    (fun q hq ↦ hmass q hq.1 hq.2.1 hq.2.2.ne) (fun q hq ↦ hmom q hq.1 hq.2.1 hq.2.2.ne)
  obtain ⟨GR, HR⟩ := front_equations hVR hVRU hU hq₀ (tendsto_right hU hq₀ ht) hρR huR hρR_eq
    huR_eq (fun q hq ↦ hρpos q hq.1) (hρ₂ ▸ hρ₀)
    (fun q hq ↦ hmass q hq.1 hq.2.1 hq.2.2.ne') (fun q hq ↦ hmom q hq.1 hq.2.1 hq.2.2.ne')
  -- derivatives along the front agree
  have tρ := tangential hU hJ hb hbU hρL hρR
    (fun τ hτ ↦ ((hfront τ hτ).1.symm.trans (hfront τ hτ).2.1)) ht
  have tu := tangential hU hJ hb hbU huL huR
    (fun τ hτ ↦ ((hfront τ hτ).2.2.1.symm.trans (hfront τ hτ).2.2.2)) ht
  rw [← hρ₁, ← hu₁] at GL HL
  rw [← hρ₂, ← hu₂] at GR HR
  set ρ₀ := ρ (b t, t)
  set u₀ := u (b t, t)
  set c := √(γ * (K * ρ₀ ^ γ) / ρ₀) with hc
  set s := u₀ - deriv b t with hs
  set m := K * (γ * ρ₀ ^ (γ - 1)) with hm
  have e1 : s * (fderiv ℝ ρL (b t, t) (1, 0) - fderiv ℝ ρR (b t, t) (1, 0)) +
      ρ₀ * (fderiv ℝ uL (b t, t) (1, 0) - fderiv ℝ uR (b t, t) (1, 0)) = 0 := by
    rw [hs]
    linear_combination GL - GR - tρ
  have e2 : ρ₀ * s * (fderiv ℝ uL (b t, t) (1, 0) - fderiv ℝ uR (b t, t) (1, 0)) +
      m * (fderiv ℝ ρL (b t, t) (1, 0) - fderiv ℝ ρR (b t, t) (1, 0)) = 0 := by
    rw [hs, hm]
    linear_combination HL - HR - ρ₀ * tu
  have e3 : (fderiv ℝ ρL (b t, t) (1, 0) - fderiv ℝ ρR (b t, t) (1, 0)) * (s ^ 2 - m) = 0 := by
    linear_combination s * e1 - e2
  have hcm : c ^ 2 = m := by
    rw [hc, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith)
      (mul_nonneg hK.le (Real.rpow_nonneg hρ₀.le _))) hρ₀.le), hm, Real.rpow_sub_one hρ₀.ne']
    ring
  rcases mul_eq_zero.1 e3 with ha | hsm
  · exfalso
    have ha' : fderiv ℝ ρL (b t, t) (1, 0) = fderiv ℝ ρR (b t, t) (1, 0) := sub_eq_zero.1 ha
    rw [ha, mul_zero, zero_add] at e1
    have hw : fderiv ℝ uL (b t, t) (1, 0) = fderiv ℝ uR (b t, t) (1, 0) :=
      sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hρ₀.ne')
    exact hjump (Prod.ext ha' hw)
  · have hsc : s ^ 2 = c ^ 2 := by rw [hcm]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsc with h | h
    · left
      rw [hs] at h
      linarith
    · right
      rw [hs] at h
      linarith

end MathlibExt.Physics.WeakDiscontinuity
