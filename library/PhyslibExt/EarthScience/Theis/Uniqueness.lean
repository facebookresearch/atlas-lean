/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.Theis.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the Theis similarity profile

The pumping rate and decay at infinity determine the radial similarity solution.

## i. Overview

At the positive time `S / (4 T)`, the similarity variable is `r²`. Every positive
value occurs on this time slice. The radial aquifer equation then gives
`u F″ + (1 + u) F′ = 0`. Thus `u exp(u) F′(u)` is constant on the positive axis.
The flux at the well fixes this constant. Decay at infinity fixes the additive constant
left after matching the derivative of the well function.

## ii. Key results

- `similarity_unique` identifies every twice continuously differentiable, decaying
  similarity profile with the prescribed well flux.

## iii. Table of contents

- A. Reduction on a positive time slice
- B. The two constants of integration
- C. Uniqueness for a pumping well

## iv. References

- [C. V. Theis, *The relation between the lowering of the piezometric surface and the
  rate and duration of discharge of a well using ground-water storage*
  (USGS 1952 reprint, p. 3, (4), and p. 4, conditions below (5))][theis1935relation]
-/

namespace PhyslibExt.EarthScience.Theis

open Filter Set Topology

variable {T S Q : ℝ} {F : ℝ → ℝ}

/-! ## A. Reduction on a positive time slice -/

private lemma profile_derivatives (hF : ContDiffOn ℝ 2 F (Ioi 0)) {u : ℝ} (hu : 0 < u) :
    HasDerivAt F (deriv F u) u ∧ HasDerivAt (deriv F) (deriv (deriv F) u) u := by
  have hd : ContDiffOn ℝ 1 (deriv F) (Ioi 0) :=
    hF.deriv_of_isOpen isOpen_Ioi le_rfl
  exact ⟨((hF.contDiffAt (Ioi_mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt,
    (hd.contDiffAt (Ioi_mem_nhds hu)).differentiableAt_one.hasDerivAt⟩

private lemma variable_on_slice (hT : 0 < T) (hS : 0 < S) (r : ℝ) :
    theisVariable S T r (S / (4 * T)) = r ^ 2 := by
  unfold theisVariable
  field_simp

private lemma radial_on_slice (hT : 0 < T) (hS : 0 < S)
    (hF : ContDiffOn ℝ 2 F (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    radialDeriv (fun ρ t => F (theisVariable S T ρ t)) r (S / (4 * T)) =
      deriv F (r ^ 2) * (2 * r) := by
  have hs : HasDerivAt (fun x => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  unfold radialDeriv
  simp only [variable_on_slice hT hS]
  exact ((profile_derivatives hF (pow_pos hr 2)).1.comp_of_eq r hs rfl).deriv

private lemma profile_ode (hT : 0 < T) (hS : 0 < S)
    (hF : ContDiffOn ℝ 2 F (Ioi 0))
    (hpde : IsRadialAquiferSolution S T (fun r t => F (theisVariable S T r t)))
    {u : ℝ} (hu : 0 < u) :
    u * deriv (deriv F) u + (1 + u) * deriv F u = 0 := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = u :=
    ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
  let t := S / (4 * T)
  let s (ρ τ : ℝ) := F (theisVariable S T ρ τ)
  have ht : 0 < t := by
    unfold t
    positivity
  obtain ⟨hd, hd'⟩ := profile_derivatives hF hu
  have hs : HasDerivAt (fun x => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hrr : radialDeriv2 s r t =
      deriv (deriv F) (r ^ 2) * (2 * r) * (2 * r) + deriv F (r ^ 2) * 2 := by
    have he : (fun x => radialDeriv s x t) =ᶠ[𝓝 r] fun x => deriv F (x ^ 2) * (2 * x) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      exact radial_on_slice hT hS hF hx
    have h₂ := (hd'.comp_of_eq r hs rfl).mul (hasDerivAt_const_mul 2)
    exact (h₂.congr_of_eventuallyEq he).deriv
  have hr₁ : 1 / r * radialDeriv s r t = 2 * deriv F (r ^ 2) := by
    dsimp [s, t]
    rw [radial_on_slice hT hS hF hr]
    field_simp
  -- Differentiate in time before evaluating the derivative on the chosen slice.
  have hv : HasDerivAt (theisVariable S T r) (-4 * T * r ^ 2 / S) t := by
    have hne : 4 * T * t ≠ 0 := by positivity
    refine ((hasDerivAt_const t (r ^ 2 * S)).div (hasDerivAt_const_mul (4 * T)) hne).congr_deriv ?_
    dsimp [t]
    field_simp
    ring
  have hdₜ : timeDeriv s r t = deriv F (r ^ 2) * (-4 * T * r ^ 2 / S) :=
    (hd.comp_of_eq t hv (variable_on_slice hT hS r).symm).deriv
  have ht₁ : S * timeDeriv s r t = T * (-4 * r ^ 2 * deriv F (r ^ 2)) := by
    rw [hdₜ]
    field_simp
  have he : S * timeDeriv s r t = T * (radialDeriv2 s r t + 1 / r * radialDeriv s r t) :=
    hpde r t hr ht
  rw [ht₁, hrr, hr₁] at he
  linarith only [mul_left_cancel₀ hT.ne' he]

/-! ## B. The two constants of integration -/

private lemma constant_on_positive_axis {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, 0 < x → HasDerivAt g 0 x) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    g u = g v :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (f := g) isPreconnected_Ioi
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun {x} hx => (hg x hx).deriv) hu hv

private lemma flux_constant (hT : 0 < T) (hS : 0 < S)
    (hF : ContDiffOn ℝ 2 F (Ioi 0))
    (hpde : IsRadialAquiferSolution S T (fun r t => F (theisVariable S T r t)))
    (hflux : Tendsto (fun r => 2 * Real.pi * T * r *
      radialDeriv (fun ρ t => F (theisVariable S T ρ t)) r (S / (4 * T))) (𝓝[>] 0) (𝓝 (-Q)))
    {u : ℝ} (hu : 0 < u) :
    4 * Real.pi * T * (u * deriv F u * Real.exp u) = -Q := by
  let P (v : ℝ) := v * deriv F v * Real.exp v
  have hd (v : ℝ) (hv : 0 < v) : HasDerivAt P 0 v := by
    have hd' := (profile_derivatives hF hv).2
    refine (((hasDerivAt_id' v).mul hd').mul (Real.hasDerivAt_exp v)).congr_deriv ?_
    change (1 * deriv F v + v * deriv (deriv F) v) * Real.exp v +
      v * deriv F v * Real.exp v = 0
    linear_combination Real.exp v * profile_ode hT hS hF hpde hv
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun r : ℝ => Real.exp (r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hid.pow 2).rexp
  have hlim : Tendsto (fun _ : ℝ => 4 * Real.pi * T * P u) (𝓝[>] 0) (𝓝 (-Q)) := by
    have h := hflux.mul he
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [radial_on_slice hT hS hF hr, ← constant_on_positive_axis hd (pow_pos hr 2) hu]
    dsimp [P]
    ring
  exact tendsto_nhds_unique tendsto_const_nhds hlim

private lemma unique_of_slice_flux (hT : 0 < T) (hS : 0 < S)
    (hF : ContDiffOn ℝ 2 F (Ioi 0)) (hdecay : Tendsto F atTop (𝓝 0))
    (hpde : IsRadialAquiferSolution S T (fun r t => F (theisVariable S T r t)))
    (hflux : Tendsto (fun r => 2 * Real.pi * T * r *
      radialDeriv (fun ρ t => F (theisVariable S T ρ t)) r (S / (4 * T))) (𝓝[>] 0) (𝓝 (-Q)))
    (u : ℝ) (hu : 0 < u) :
    F u = Q / (4 * Real.pi * T) * wellFunction u := by
  let D (v : ℝ) := F v - Q / (4 * Real.pi * T) * wellFunction v
  have hd (v : ℝ) (hv : 0 < v) : HasDerivAt D 0 v := by
    refine ((profile_derivatives hF hv).1.sub
      ((hasDerivAt_wellFunction hv).const_mul (Q / (4 * Real.pi * T)))).congr_deriv ?_
    rw [Real.exp_neg]
    field_simp
    linarith only [flux_constant hT hS hF hpde hflux hv]
  have hlim : Tendsto D atTop (𝓝 0) := by
    simpa [D] using hdecay.sub (tendsto_wellFunction_atTop.const_mul (Q / (4 * Real.pi * T)))
  have he : D =ᶠ[atTop] fun _ => D u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact constant_on_positive_axis hd hv hu
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (hlim.congr' he))

/-! ## C. Uniqueness for a pumping well -/

/-- Let $T,S,Q > 0$. If $F$ is twice continuously differentiable on the positive axis
and tends to zero at infinity, and $s(r,t)=F(r^2 S/(4 T t))$ satisfies the radial
aquifer equation with limiting well flux $-Q$ for every $t > 0$, then
$F(u)=Q W(u)/(4\pi T)$ for all $u>0$.

The hypothesis `_hQ` specifies pumping. The proof works for either sign of the flux
and needs its limit only at the single positive time `S / (4 T)`.

Source: [C. V. Theis, *The relation between the lowering of the piezometric surface
and the rate and duration of discharge of a well using ground-water storage*
(USGS 1952 reprint, p. 3, (4), and p. 4, conditions below (5))][theis1935relation]
for the drawdown formula and model. Uniqueness within this similarity class is
derived here. -/
public lemma similarity_unique
    (T S Q : ℝ) (hT : 0 < T) (hS : 0 < S) (_hQ : 0 < Q) :
    ∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Ioi 0) → Tendsto F atTop (𝓝 0) →
      IsRadialAquiferSolution S T (fun r t => F (theisVariable S T r t)) →
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r *
            radialDeriv (fun r' t' => F (theisVariable S T r' t')) r t)
          (𝓝[>] 0) (𝓝 (-Q))) →
      ∀ u : ℝ, 0 < u → F u = Q / (4 * Real.pi * T) * wellFunction u := by
  intro F hF hdecay hpde hflux
  exact unique_of_slice_flux hT hS hF hdecay hpde (hflux (S / (4 * T)) (by positivity))

end PhyslibExt.EarthScience.Theis
