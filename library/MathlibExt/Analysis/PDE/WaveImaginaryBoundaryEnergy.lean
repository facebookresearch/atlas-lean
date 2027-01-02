/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Energy conservation for a half-line wave with an imaginary boundary coefficient

A complex classical solution $u(x, t)$ of the wave equation $u_{tt} = c^2 u_{xx}$ on the half-line
$x > 0$, over an open time interval, with first derivatives continuous up to $x = 0$ and the
boundary law $u_x(0, t) = i\alpha\, u_t(0, t)$ for a real $\alpha$, has the same wave energy
$E(t) = \frac12 \int_0^\infty (|u_t|^2 + c^2 |u_x|^2)\, dx \in [0, \infty]$ at every time.

## Main definitions

* `halfLineWaveEnergy c u t`: the wave energy at time `t`, a lower Lebesgue integral in `[0, ∞]`.

## Main results

* `halfLineWaveEnergy_eq_of_mem`: the energy takes the same value, finite or not, at any two
  times of the interval.
* `halfLineWaveEnergy_eq_of_lt_top`: if the energy is finite at one time, it has the same finite
  value at every time of the interval.

## Implementation notes

Points of the half-strip are pairs `(x, t)`. The partial derivatives in the energy, the wave
equation and the boundary law are derivatives of the slices `s ↦ u (x, s)` and `y ↦ u (y, t)`;
at the wall `x = 0` the `x`-derivative is the one-sided derivative within `[0, ∞)`. The proof
follows the characteristic combinations `P = u_t + c u_x` and `Q = u_t - c u_x`, which are
constant along the lines `x + c t = const` and `x - c t = const`: by the parallelogram law
`4 E(t) = ∫ (|P|² + |Q|²)`, and translating and reflecting these masses along the
characteristics, with `|P(0, τ)| = |Q(0, τ)|` at the wall because `α` is real, moves the energy
at one time to the energy at another. Being lower Lebesgue integrals, the energies are compared
without any integrability assumption.

## References

* [V. Ivrii, *Partial Differential Equations* (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace MathlibExt.Analysis.PDE.HalfLineWaveImaginaryBoundary

/-- **Wave energy on the half-line.** Let $c$ be a real number and $u : \mathbb{R} \times
\mathbb{R} \to \mathbb{C}$, $(x, t) \mapsto u(x, t)$. The wave energy of $u$ at time $t$ is
$E(t) = \frac12 \int_0^\infty \bigl(|u_t(x, t)|^2 + c^2 |u_x(x, t)|^2\bigr)\, dx$, the lower
Lebesgue integral over $x > 0$ of a nonnegative function, a value in $[0, \infty]$; here
$u_t(x, t)$ and $u_x(x, t)$ are the derivatives at $t$ of $s \mapsto u(x, s)$ and at $x$ of
$y \mapsto u(y, t)$ (taken to be $0$ where these do not exist). The definition requires no
hypothesis on $c$ or $u$.

Source: [V. Ivrii, *Partial Differential Equations* (Problems to Section 2.7, Problem 4, printed
p. 91) (not read; unverified)][ivrii2021pde]. -/
def halfLineWaveEnergy (c : ℝ) (u : ℝ × ℝ → ℂ) (t : ℝ) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖deriv (fun s ↦ u (x, s)) t‖ ^ 2 +
    c ^ 2 * ‖deriv (fun y ↦ u (y, t)) x‖ ^ 2)

variable {c α : ℝ} {J : Set ℝ} {u : ℝ × ℝ → ℂ}

/-- The characteristic combination $P = u_t + c\,u_x$, from the derivative within the closed
half-strip. -/
private def rP (c : ℝ) (J : Set ℝ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderivWithin ℝ u (Ici 0 ×ˢ J) p (0, 1) + c * fderivWithin ℝ u (Ici 0 ×ˢ J) p (1, 0)

/-- The characteristic combination $Q = u_t - c\,u_x$, from the derivative within the closed
half-strip. -/
private def rQ (c : ℝ) (J : Set ℝ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderivWithin ℝ u (Ici 0 ×ˢ J) p (0, 1) - c * fderivWithin ℝ u (Ici 0 ×ˢ J) p (1, 0)

/-- On the open half-strip, the derivatives of `rP` along `(-c, 1)` and of `rQ` along `(c, 1)`
vanish. -/
private theorem hasFDerivAt_rP_rQ (hJo : IsOpen J) (hu2 : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ J))
    (hwave : ∀ x > 0, ∀ t ∈ J, deriv (fun s ↦ deriv (fun s' ↦ u (x, s')) s) t =
      c ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ u (y', t)) y) x)
    {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ J) :
    (∃ L : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (rP c J u) L p ∧ L (-c, 1) = 0) ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (rQ c J u) L p ∧ L (c, 1) = 0 := by
  obtain ⟨x, t⟩ := p
  have hS' : IsOpen (Ioi (0 : ℝ) ×ˢ J) := isOpen_Ioi.prod hJo
  have hev : ∀ᶠ q in 𝓝 (x, t), q ∈ Ioi (0 : ℝ) ×ˢ J := hS'.mem_nhds hp
  have hu : ContDiffAt ℝ 2 u (x, t) := hu2.contDiffAt (hS'.mem_nhds hp)
  have hD : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (x, t)) (x, t) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  set D2 := fderiv ℝ (fderiv ℝ u) (x, t)
  -- the derivative within the closed half-strip is the derivative near interior points
  have hloc : ∀ᶠ q in 𝓝 (x, t), fderivWithin ℝ u (Ici 0 ×ˢ J) q = fderiv ℝ u q := by
    filter_upwards [hS'.eventually_mem hp] with q hq
    exact fderivWithin_of_mem_nhds (mem_of_superset (hS'.mem_nhds hq)
      (prod_mono Ioi_subset_Ici_self le_rfl))
  -- the derivative of `q ↦ fderiv ℝ u q w`
  have hDw : ∀ w : ℝ × ℝ, HasFDerivAt (fun q ↦ fderiv ℝ u q w) (D2.flip w) (x, t) := by
    intro w
    simpa using hD.clm_apply (hasFDerivAt_const w (x, t))
  -- slice derivatives near the point
  have hslice_t : (fun s ↦ deriv (fun s' ↦ u (x, s')) s) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ u (x, s) (0, 1) := by
    have : ∀ᶠ s in 𝓝 t, (x, s) ∈ Ioi (0 : ℝ) ×ˢ J :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hS'.mem_nhds hp)
    filter_upwards [this] with s hs
    have hd : DifferentiableAt ℝ u (x, s) :=
      ((hu2.contDiffAt (hS'.mem_nhds hs)).differentiableAt (by norm_num))
    exact (hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))).deriv
  have hslice_x : (fun y ↦ deriv (fun y' ↦ u (y', t)) y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u (y, t) (1, 0) := by
    have : ∀ᶠ y in 𝓝 x, (y, t) ∈ Ioi (0 : ℝ) ×ˢ J :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hS'.mem_nhds hp)
    filter_upwards [this] with y hy
    have hd : DifferentiableAt ℝ u (y, t) :=
      ((hu2.contDiffAt (hS'.mem_nhds hy)).differentiableAt (by norm_num))
    exact (hd.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))).deriv
  -- the wave equation in terms of the second derivative
  have htt : deriv (fun s ↦ deriv (fun s' ↦ u (x, s')) s) t = D2 (0, 1) (0, 1) := by
    rw [hslice_t.deriv_eq]
    exact ((hDw (0, 1)).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  have hxx : deriv (fun y ↦ deriv (fun y' ↦ u (y', t)) y) x = D2 (1, 0) (1, 0) := by
    rw [hslice_x.deriv_eq]
    exact ((hDw (1, 0)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv
  have hw : D2 (0, 1) (0, 1) = c ^ 2 * D2 (1, 0) (1, 0) := by
    rw [← htt, ← hxx]
    exact hwave x hp.1 t hp.2
  have hsymm : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) := hu.isSymmSndFDerivAt (by simp) _ _
  have hsplit : ∀ a : ℝ, ((a, 1) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    intro a; ext <;> simp
  refine ⟨⟨D2.flip (0, 1) + (c : ℂ) • D2.flip (1, 0), ?_, ?_⟩,
    ⟨D2.flip (0, 1) - (c : ℂ) • D2.flip (1, 0), ?_, ?_⟩⟩
  · refine HasFDerivAt.congr_of_eventuallyEq ((hDw (0, 1)).add ((hDw (1, 0)).const_mul (c : ℂ))) ?_
    filter_upwards [hloc] with q hq
    simp [rP, hq]
  · rw [hsplit (-c)]
    simp only [map_add, map_smul, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast
    linear_combination hw - (c : ℂ) * hsymm
  · refine HasFDerivAt.congr_of_eventuallyEq ((hDw (0, 1)).sub ((hDw (1, 0)).const_mul (c : ℂ))) ?_
    filter_upwards [hloc] with q hq
    simp [rQ, hq]
  · rw [hsplit c]
    simp only [map_add, map_smul, sub_apply, smul_apply, ContinuousLinearMap.flip_apply,
      Complex.real_smul, smul_eq_mul]
    linear_combination hw + (c : ℂ) * hsymm

/-- `rP` and `rQ` are continuous on the closed half-strip. -/
private theorem continuousOn_rP_rQ (hJo : IsOpen J) (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J)) :
    ContinuousOn (rP c J u) (Ici 0 ×ˢ J) ∧ ContinuousOn (rQ c J u) (Ici 0 ×ˢ J) := by
  have hD : ContinuousOn (fderivWithin ℝ u (Ici 0 ×ˢ J)) (Ici 0 ×ˢ J) :=
    hu1.continuousOn_fderivWithin ((uniqueDiffOn_Ici 0).prod hJo.uniqueDiffOn) le_rfl
  have h01 := hD.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  have h10 := hD.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  exact ⟨h01.add (continuousOn_const.mul h10), h01.sub (continuousOn_const.mul h10)⟩

/-- **Transport of `P`.** For `x ≥ 0` and times `s ≤ t` of `J`,
`P (x, t) = P (x + c (t - s), s)`. -/
private theorem rP_transport (hc : 0 < c) (hJo : IsOpen J) (hJ : J.OrdConnected)
    (hu2 : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ J)) (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J))
    (hwave : ∀ x > 0, ∀ t ∈ J, deriv (fun s ↦ deriv (fun s' ↦ u (x, s')) s) t =
      c ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ u (y', t)) y) x)
    {x s t : ℝ} (hx : 0 ≤ x) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    rP c J u (x, t) = rP c J u (x + c * (t - s), s) := by
  set γ : ℝ → ℝ × ℝ := fun τ ↦ (x + c * (t - τ), τ)
  have hmem : ∀ τ ∈ Icc s t, γ τ ∈ Ici (0 : ℝ) ×ˢ J := fun τ hτ ↦
    ⟨show 0 ≤ x + c * (t - τ) by nlinarith [hτ.2], hJ.out hs ht hτ⟩
  have hγ : ∀ τ, HasDerivAt γ ((-c : ℝ), (1 : ℝ)) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ x + c * (t - τ)) (-c) τ := by
      simpa using ((hasDerivAt_id τ).const_sub t).const_mul c |>.const_add x
    exact h1.prodMk (hasDerivAt_id τ)
  have hγc : Continuous γ :=
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).prodMk
      continuous_id
  have hcont : ContinuousOn (fun τ ↦ rP c J u (γ τ)) (Icc s t) :=
    (continuousOn_rP_rQ (c := c) hJo hu1).1.comp hγc.continuousOn (fun τ hτ ↦ hmem τ hτ)
  have hderiv : ∀ τ ∈ Ico s t, HasDerivWithinAt (fun τ ↦ rP c J u (γ τ)) 0 (Ici τ) τ := by
    intro τ hτ
    have hint : γ τ ∈ Ioi (0 : ℝ) ×ˢ J :=
      ⟨show 0 < x + c * (t - τ) by nlinarith [hτ.2], hJ.out hs ht (Ico_subset_Icc_self hτ)⟩
    obtain ⟨L, hL, hL0⟩ := (hasFDerivAt_rP_rQ hJo hu2 hwave hint).1
    have := hL.comp_hasDerivAt τ (hγ τ)
    rw [hL0] at this
    exact this.hasDerivWithinAt
  have h := constant_of_has_deriv_right_zero hcont hderiv t (right_mem_Icc.2 hst)
  simpa [γ] using h

/-- **Transport of `Q`.** For `y ≥ 0` and times `s ≤ t` of `J`,
`Q (y + c (t - s), t) = Q (y, s)`. -/
private theorem rQ_transport (hc : 0 < c) (hJo : IsOpen J) (hJ : J.OrdConnected)
    (hu2 : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ J)) (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J))
    (hwave : ∀ x > 0, ∀ t ∈ J, deriv (fun s ↦ deriv (fun s' ↦ u (x, s')) s) t =
      c ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ u (y', t)) y) x)
    {y s t : ℝ} (hy : 0 ≤ y) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    rQ c J u (y + c * (t - s), t) = rQ c J u (y, s) := by
  set γ : ℝ → ℝ × ℝ := fun σ ↦ (y + c * (t - σ), s + t - σ)
  have hmem : ∀ σ ∈ Icc s t, γ σ ∈ Ici (0 : ℝ) ×ˢ J := fun σ hσ ↦
    ⟨show 0 ≤ y + c * (t - σ) by nlinarith [hσ.2],
      hJ.out hs ht ⟨by linarith [hσ.2], by linarith [hσ.1]⟩⟩
  have hγ : ∀ σ, HasDerivAt γ ((-c : ℝ), (-1 : ℝ)) σ := fun σ ↦ by
    have h1 : HasDerivAt (fun σ : ℝ ↦ y + c * (t - σ)) (-c) σ := by
      simpa using ((hasDerivAt_id σ).const_sub t).const_mul c |>.const_add y
    have h2 : HasDerivAt (fun σ : ℝ ↦ s + t - σ) (-1) σ := by
      simpa using (hasDerivAt_id σ).const_sub (s + t)
    exact h1.prodMk h2
  have hγc : Continuous γ :=
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).prodMk
      (continuous_const.sub continuous_id)
  have hcont : ContinuousOn (fun σ ↦ rQ c J u (γ σ)) (Icc s t) :=
    (continuousOn_rP_rQ (c := c) hJo hu1).2.comp hγc.continuousOn (fun σ hσ ↦ hmem σ hσ)
  have hderiv : ∀ σ ∈ Ico s t, HasDerivWithinAt (fun σ ↦ rQ c J u (γ σ)) 0 (Ici σ) σ := by
    intro σ hσ
    have hint : γ σ ∈ Ioi (0 : ℝ) ×ˢ J :=
      ⟨show 0 < y + c * (t - σ) by nlinarith [hσ.2],
        hJ.out hs ht ⟨by linarith [hσ.2], by linarith [hσ.1]⟩⟩
    obtain ⟨L, hL, hL0⟩ := (hasFDerivAt_rP_rQ hJo hu2 hwave hint).2
    have := hL.comp_hasDerivAt σ (hγ σ)
    have hneg : L ((-c : ℝ), (-1 : ℝ)) = 0 := by
      rw [show ((-c : ℝ), (-1 : ℝ)) = -((c, 1) : ℝ × ℝ) by ext <;> simp, map_neg, hL0, neg_zero]
    rw [hneg] at this
    exact this.hasDerivWithinAt
  have h := constant_of_has_deriv_right_zero hcont hderiv t (right_mem_Icc.2 hst)
  simpa [γ] using h.symm

/-- **The boundary law.** Under `u_x(0, τ) = i α u_t(0, τ)`, `‖Q (0, τ)‖ = ‖P (0, τ)‖`. -/
private theorem norm_rQ_eq_norm_rP_zero (hJo : IsOpen J) (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J))
    (hbc : ∀ t ∈ J, derivWithin (fun y ↦ u (y, t)) (Ici 0) 0 =
      Complex.I * α * deriv (fun s ↦ u (0, s)) t)
    {τ : ℝ} (hτ : τ ∈ J) : ‖rQ c J u (0, τ)‖ = ‖rP c J u (0, τ)‖ := by
  have hdiff : HasFDerivWithinAt u (fderivWithin ℝ u (Ici 0 ×ˢ J) (0, τ)) (Ici 0 ×ˢ J) (0, τ) :=
    (hu1.differentiableOn one_ne_zero _ (Set.mk_mem_prod self_mem_Ici hτ)).hasFDerivWithinAt
  have hx : derivWithin (fun y ↦ u (y, τ)) (Ici 0) 0 =
      fderivWithin ℝ u (Ici 0 ×ˢ J) (0, τ) (1, 0) := by
    have hpath : HasDerivWithinAt (fun y : ℝ ↦ (y, τ)) ((1 : ℝ), (0 : ℝ)) (Ici 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) τ)).hasDerivWithinAt
    exact (hdiff.comp_hasDerivWithinAt (0 : ℝ) hpath (fun y hy ↦ Set.mk_mem_prod hy hτ)).derivWithin
      ((uniqueDiffOn_Ici 0) 0 self_mem_Ici)
  have ht : deriv (fun s ↦ u (0, s)) τ = fderivWithin ℝ u (Ici 0 ×ˢ J) (0, τ) (0, 1) := by
    have hpath : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) τ :=
      (hasDerivAt_const τ (0 : ℝ)).prodMk (hasDerivAt_id τ)
    have h := hdiff.comp_hasDerivWithinAt τ (hpath.hasDerivWithinAt (s := J))
      (fun s hs ↦ Set.mk_mem_prod self_mem_Ici hs)
    exact (h.hasDerivAt (hJo.mem_nhds hτ)).deriv
  have hb := hbc τ hτ
  rw [hx, ht] at hb
  simp only [rP, rQ, hb]
  set w := fderivWithin ℝ u (Ici 0 ×ˢ J) (0, τ) (0, 1)
  have h1 : w - (c : ℂ) * (Complex.I * α * w) =
      (((1 : ℝ) : ℂ) + ((-(c * α) : ℝ) : ℂ) * Complex.I) * w := by
    push_cast; ring
  have h2 : w + (c : ℂ) * (Complex.I * α * w) =
      (((1 : ℝ) : ℂ) + ((c * α : ℝ) : ℂ) * Complex.I) * w := by
    push_cast; ring
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_add_mul_I, Complex.norm_add_mul_I, neg_sq]

/-- **Reflection at the wall.** For `0 < x ≤ c (t - s)`, `‖Q (x, t)‖ = ‖P (c (t - s) - x, s)‖`. -/
private theorem norm_rQ_reflect (hc : 0 < c) (hJo : IsOpen J) (hJ : J.OrdConnected)
    (hu2 : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ J)) (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J))
    (hwave : ∀ x > 0, ∀ t ∈ J, deriv (fun s ↦ deriv (fun s' ↦ u (x, s')) s) t =
      c ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ u (y', t)) y) x)
    (hbc : ∀ t ∈ J, derivWithin (fun y ↦ u (y, t)) (Ici 0) 0 =
      Complex.I * α * deriv (fun s ↦ u (0, s)) t)
    {x s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hx0 : 0 < x) (hxh : x ≤ c * (t - s)) :
    ‖rQ c J u (x, t)‖ = ‖rP c J u (c * (t - s) - x, s)‖ := by
  set τ := t - x / c
  have hxc : x / c * c = x := div_mul_cancel₀ x hc.ne'
  have hsτ : s ≤ τ := by
    have : x / c ≤ t - s := by rw [div_le_iff₀ hc]; linarith
    linarith
  have hτt : τ ≤ t := by have : 0 < x / c := div_pos hx0 hc; linarith
  have hτ : τ ∈ J := hJ.out hs ht ⟨hsτ, hτt⟩
  have hQ := rQ_transport hc hJo hJ hu2 hu1 hwave le_rfl hτ ht hτt
  have hP := rP_transport hc hJo hJ hu2 hu1 hwave le_rfl hs hτ hsτ
  have e1 : (0 : ℝ) + c * (t - τ) = x := by simp only [τ]; field_simp; ring
  have e2 : (0 : ℝ) + c * (τ - s) = c * (t - s) - x := by simp only [τ]; field_simp; ring
  rw [e1] at hQ
  rw [e2] at hP
  rw [hQ, norm_rQ_eq_norm_rP_zero hJo hu1 hbc hτ, hP]

/-- The energy in terms of `P` and `Q`. -/
private theorem energy_eq_rP_rQ (hJo : IsOpen J) (hu2 : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ J))
    (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J)) {τ : ℝ} (hτ : τ ∈ J) :
    2⁻¹ * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖deriv (fun s ↦ u (x, s)) τ‖ ^ 2 +
        c ^ 2 * ‖deriv (fun y ↦ u (y, τ)) x‖ ^ 2) =
      4⁻¹ * ((∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖rP c J u (x, τ)‖ ^ 2)) +
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖rQ c J u (x, τ)‖ ^ 2)) := by
  have hS' : IsOpen (Ioi (0 : ℝ) ×ˢ J) := isOpen_Ioi.prod hJo
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (‖deriv (fun s ↦ u (x, s)) τ‖ ^ 2 +
      c ^ 2 * ‖deriv (fun y ↦ u (y, τ)) x‖ ^ 2) =
      2⁻¹ * (ENNReal.ofReal (‖rP c J u (x, τ)‖ ^ 2) + ENNReal.ofReal (‖rQ c J u (x, τ)‖ ^ 2)) := by
    intro x hx
    have hp : (x, τ) ∈ Ioi (0 : ℝ) ×ˢ J := ⟨hx, hτ⟩
    have hd : DifferentiableAt ℝ u (x, τ) :=
      (hu2.contDiffAt (hS'.mem_nhds hp)).differentiableAt (by norm_num)
    have hW : fderivWithin ℝ u (Ici 0 ×ˢ J) (x, τ) = fderiv ℝ u (x, τ) :=
      fderivWithin_of_mem_nhds (mem_of_superset (hS'.mem_nhds hp)
        (prod_mono Ioi_subset_Ici_self le_rfl))
    have ht : deriv (fun s ↦ u (x, s)) τ = fderiv ℝ u (x, τ) (0, 1) :=
      (hd.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ x).prodMk (hasDerivAt_id τ))).deriv
    have hy : deriv (fun y ↦ u (y, τ)) x = fderiv ℝ u (x, τ) (1, 0) :=
      (hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x τ))).deriv
    simp only [rP, rQ, hW, ht, hy]
    set a := fderiv ℝ u (x, τ) (0, 1)
    set b := fderiv ℝ u (x, τ) (1, 0)
    have hpar : ‖a + (c : ℂ) * b‖ ^ 2 + ‖a - (c : ℂ) * b‖ ^ 2 =
        2 * (‖a‖ ^ 2 + c ^ 2 * ‖b‖ ^ 2) := by
      have h := parallelogram_law_with_norm ℝ a ((c : ℂ) * b)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
      nlinarith [h]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hpar, ENNReal.ofReal_mul (by norm_num),
      ← mul_assoc, ENNReal.ofReal_ofNat]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hcont := continuousOn_rP_rQ (c := c) hJo hu1
  have hslice : ContinuousOn (fun x : ℝ ↦ (x, τ)) (Ioi 0) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hmaps : MapsTo (fun x : ℝ ↦ (x, τ)) (Ioi 0) (Ici 0 ×ˢ J) :=
    fun x hx ↦ Set.mk_mem_prod (Ioi_subset_Ici_self hx) hτ
  have hmP : AEMeasurable (fun x ↦ ENNReal.ofReal (‖rP c J u (x, τ)‖ ^ 2))
      (volume.restrict (Ioi 0)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hcont.1.comp hslice hmaps).norm.pow 2).aemeasurable measurableSet_Ioi)
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul' _ _ (by simp),
    lintegral_add_left' hmP, ← mul_assoc]
  congr 1
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- **The `P`, `Q` masses at two times agree.** -/
private theorem masses_eq (hc : 0 < c) (hJo : IsOpen J) (hJ : J.OrdConnected)
    (hu2 : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ J)) (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J))
    (hwave : ∀ x > 0, ∀ t ∈ J, deriv (fun s ↦ deriv (fun s' ↦ u (x, s')) s) t =
      c ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ u (y', t)) y) x)
    (hbc : ∀ t ∈ J, derivWithin (fun y ↦ u (y, t)) (Ici 0) 0 =
      Complex.I * α * deriv (fun s ↦ u (0, s)) t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖rP c J u (x, t)‖ ^ 2)) +
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖rQ c J u (x, t)‖ ^ 2) =
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖rP c J u (x, s)‖ ^ 2)) +
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖rQ c J u (x, s)‖ ^ 2) := by
  set h := c * (t - s) with hh
  have h0 : 0 ≤ h := mul_nonneg hc.le (sub_nonneg.2 hst)
  set G : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖rP c J u (y, s)‖ ^ 2)
  set H : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖rQ c J u (y, s)‖ ^ 2)
  -- `P` is translated
  have hPt : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖rP c J u (x, t)‖ ^ 2) =
      ∫⁻ y in Ioi h, G y := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ G (x + h)) fun x hx ↦ by
      simp only [G]
      rw [rP_transport hc hJo hJ hu2 hu1 hwave (le_of_lt hx) hs ht hst]]
    rw [(measurePreserving_add_right volume h).setLIntegral_comp_emb
      (MeasurableEquiv.addRight h).measurableEmbedding G (Ioi 0), image_add_const_Ioi, zero_add]
  -- `Q` splits at `h`: reflected on `(0, h]`, translated on `(h, ∞)`
  have hQt : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖rQ c J u (x, t)‖ ^ 2) =
      (∫⁻ y in Ico 0 h, G y) + ∫⁻ y in Ioi 0, H y := by
    have hsplit : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (‖rQ c J u (x, t)‖ ^ 2) =
        (∫⁻ x in Ioc 0 h, ENNReal.ofReal (‖rQ c J u (x, t)‖ ^ 2)) +
          ∫⁻ x in Ioi h, ENNReal.ofReal (‖rQ c J u (x, t)‖ ^ 2) := by
      rw [← lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, Ioc_union_Ioi_eq_Ioi h0]
    rw [hsplit]
    congr 1
    · rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ G (h - x)) fun x hx ↦ by
        simp only [G]
        rw [norm_rQ_reflect hc hJo hJ hu2 hu1 hwave hbc hs ht hx.1 hx.2]]
      rw [(Measure.measurePreserving_sub_left volume h).setLIntegral_comp_emb
        (MeasurableEquiv.subLeft h).measurableEmbedding G (Ioc 0 h), image_const_sub_Ioc,
        sub_self, sub_zero]
    · rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ H (x + -h)) fun x hx ↦ by
        simp only [H]
        have hy : 0 ≤ x + -h := by linarith [mem_Ioi.1 hx]
        have := rQ_transport hc hJo hJ hu2 hu1 hwave hy hs ht hst
        have e : x + -h + c * (t - s) = x := by rw [hh]; ring
        rw [e] at this
        rw [this]]
      rw [(measurePreserving_add_right volume (-h)).setLIntegral_comp_emb
        (MeasurableEquiv.addRight (-h)).measurableEmbedding H (Ioi h), image_add_const_Ioi,
        add_neg_cancel]
  rw [hPt, hQt, ← add_assoc, add_comm (∫⁻ y in Ioi h, G y),
    setLIntegral_congr (Ioi_ae_eq_Ici (a := h)),
    ← lintegral_union measurableSet_Ici
      (Set.disjoint_left.2 fun x (hx : x ∈ Ico 0 h) (hx' : x ∈ Ici h) ↦ absurd hx' (not_le.2 hx.2)),
    Ico_union_Ici_eq_Ici h0, setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm]

/-- **The half-line wave energy is constant.** Let $c > 0$ and $\alpha \in \mathbb{R}$, let
$J \subseteq \mathbb{R}$ be an open interval, and let $u : \mathbb{R} \times \mathbb{R} \to
\mathbb{C}$, $(x, t) \mapsto u(x, t)$, be twice continuously differentiable on
$(0, \infty) \times J$ and continuously differentiable on $[0, \infty) \times J$, with
$u_{tt} = c^2 u_{xx}$ at every $(x, t)$ with $x > 0$ and $t \in J$, and
$u_x(0, t) = i\alpha\, u_t(0, t)$ for every $t \in J$, where $u_x(0, t)$ is the one-sided
derivative at $0$ of $y \mapsto u(y, t)$ on $[0, \infty)$. Then the wave energy
$E(t) = \frac12 \int_0^\infty (|u_t|^2 + c^2 |u_x|^2)\, dx \in [0, \infty]$
(`halfLineWaveEnergy`) satisfies $E(t) = E(s)$ for all $s, t \in J$, finite or not.

Source: derived here. -/
theorem halfLineWaveEnergy_eq_of_mem (hc : 0 < c) (hJo : IsOpen J) (hJ : J.OrdConnected)
    (hu2 : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ J)) (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J))
    (hwave : ∀ x > 0, ∀ t ∈ J, deriv (fun s ↦ deriv (fun s' ↦ u (x, s')) s) t =
      c ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ u (y', t)) y) x)
    (hbc : ∀ t ∈ J, derivWithin (fun y ↦ u (y, t)) (Ici 0) 0 =
      Complex.I * α * deriv (fun s ↦ u (0, s)) t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : halfLineWaveEnergy c u t = halfLineWaveEnergy c u s := by
  have key : ∀ {a b : ℝ}, a ∈ J → b ∈ J → a ≤ b →
      halfLineWaveEnergy c u b = halfLineWaveEnergy c u a := by
    intro a b ha hb hab
    rw [halfLineWaveEnergy, halfLineWaveEnergy, energy_eq_rP_rQ hJo hu2 hu1 hb,
      energy_eq_rP_rQ hJo hu2 hu1 ha, masses_eq hc hJo hJ hu2 hu1 hwave hbc ha hb hab]
  rcases le_total s t with hst | hts
  · exact key hs ht hst
  · exact (key ht hs hts).symm

/-- **Energy conservation for a half-line wave with an imaginary boundary coefficient.** Let
$c > 0$ and $\alpha \in \mathbb{R}$, let $J \subseteq \mathbb{R}$ be an open interval, and let
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$, $(x, t) \mapsto u(x, t)$, be a classical
solution of $u_{tt} = c^2 u_{xx}$ on the half-line $x > 0$ over $J$: twice continuously
differentiable on $(0, \infty) \times J$, with $u_{tt}(x, t) = c^2 u_{xx}(x, t)$ for $x > 0$ and
$t \in J$. Let its first derivatives be continuous up to $x = 0$: $u$ is continuously
differentiable on $[0, \infty) \times J$. Impose $u_x(0, t) = i\alpha\, u_t(0, t)$ for $t \in J$,
where $u_x(0, t)$ is the one-sided derivative at $0$ of $y \mapsto u(y, t)$ on $[0, \infty)$. If
the wave energy $E(t) = \frac12 \int_0^\infty (|u_t|^2 + c^2 |u_x|^2)\, dx$
(`halfLineWaveEnergy`) is finite at one time $t_0 \in J$, then for every $t \in J$,
$E(t) = E(t_0)$ and $E(t)$ is finite. For $\alpha = 0$ the boundary law is the Neumann condition
$u_x(0, t) = 0$.

This follows from `halfLineWaveEnergy_eq_of_mem`.

Source: [V. Ivrii, *Partial Differential Equations* (Problems to Section 2.7, Problem 4, printed
p. 91) (not read; unverified)][ivrii2021pde]. -/
theorem halfLineWaveEnergy_eq_of_lt_top (hc : 0 < c) (hJo : IsOpen J) (hJ : J.OrdConnected)
    (hu2 : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ J)) (hu1 : ContDiffOn ℝ 1 u (Ici 0 ×ˢ J))
    (hwave : ∀ x > 0, ∀ t ∈ J, deriv (fun s ↦ deriv (fun s' ↦ u (x, s')) s) t =
      c ^ 2 * deriv (fun y ↦ deriv (fun y' ↦ u (y', t)) y) x)
    (hbc : ∀ t ∈ J, derivWithin (fun y ↦ u (y, t)) (Ici 0) 0 =
      Complex.I * α * deriv (fun s ↦ u (0, s)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hfin : halfLineWaveEnergy c u t₀ < ⊤) :
    ∀ t ∈ J, halfLineWaveEnergy c u t = halfLineWaveEnergy c u t₀ ∧
      halfLineWaveEnergy c u t < ⊤ := fun t ht ↦ by
  have h := halfLineWaveEnergy_eq_of_mem hc hJo hJ hu2 hu1 hwave hbc ht₀ ht
  exact ⟨h, h ▸ hfin⟩

end MathlibExt.Analysis.PDE.HalfLineWaveImaginaryBoundary
