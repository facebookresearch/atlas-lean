/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Physlib.SpaceAndTime.Space.Derivatives.Curl

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Exponential magnetic screening in the London model

## i. Overview

Let `μ₀`, `n` and `m` be positive, `q` nonzero and `λ = √(m / (μ₀ n q²))`.
Suppose the magnetic profile `b` is continuous and bounded on `[0, ∞)`, twice continuously
differentiable on `(0, ∞)` and satisfies `b 0 = B₀`. On the half-space `p 0 > 0`, suppose
`B p = (0, 0, b (p 0))` and the fields `B` and `J` satisfy Ampère's law `curl B = μ₀ • J`
and London's equation `curl J = -(n q² / m) • B`. Then `b x = B₀ exp (-x / λ)` for `x ≥ 0`
and `J p = (0, B₀ / (μ₀ λ) exp (-(p 0) / λ), 0)` for `p 0 > 0`.

The same curl calculation applies to both fields. Ampère's law determines
`J p = (0, -(b′ (p 0)) / μ₀, 0)` on the half-space, so no separate smoothness
assumption on `J` is needed. London's equation then gives `b″ = k² b` on `(0, ∞)`,
where `k = 1 / λ`. Solving first for `b′ + k b` identifies the growing exponential
in `b`. Subtracting it leaves a decaying exponential. Boundedness of `b` rules out
the growing term, and continuity fixes the value at the surface.

## ii. Key results

- `exponential_magnetic_screening` : the London-model profile is `b x = B₀ exp (-x / λ)` for
  `x ≥ 0`, with current `J p = (0, B₀ / (μ₀ λ) exp (-(p 0) / λ), 0)` for `p 0 > 0`.

## iii. Table of contents

- A. Exponential magnetic screening

## iv. References

* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
  Volume III, New Millennium Edition, online edition, California Institute of Technology,
  Sections 21-5 and 21-6: https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S6.
-/

open Topology Filter

namespace PhyslibExt.CondensedMatter

/-! ## A. Exponential magnetic screening -/

/-- Suppose `F q = (0, u (q 0), v (q 0))` whenever `q 0 > 0`. At a point `p` with `p 0 > 0`,
if `u` and `v` have derivatives `u'` and `v'` at `p 0`, then `curl F p = (0, -v', u')`. -/
private lemma curl_of_profile {F : Space → EuclideanSpace ℝ (Fin 3)} {u v : ℝ → ℝ} {u' v' : ℝ}
    (hF : ∀ q : Space, 0 < q 0 → F q = WithLp.toLp 2 ![0, u (q 0), v (q 0)])
    {p : Space} (hp : 0 < p 0) (hu : HasDerivAt u u' (p 0)) (hv : HasDerivAt v v' (p 0)) :
    Space.curl F p = WithLp.toLp 2 ![0, -v', u'] := by
  have hderiv {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (p 0)) {i : Fin 3}
      (hi : ∀ q : Space, 0 < q 0 → F q i = g (q 0)) (μ : Fin 3) :
      Space.deriv μ (fun q => F q i) p = g' * (if μ = 0 then 1 else 0) := by
    have he : (fun q => F q i) =ᶠ[𝓝 p] g ∘ Space.coordCLM 0 := by
      filter_upwards [(Space.eval_continuous 0).continuousAt.eventually (eventually_gt_nhds hp)]
        with q hq
      simp [hi q hq, Space.coordCLM_apply, Space.coord_apply]
    have hd := hg.comp_hasFDerivAt_of_eq p (Space.coordCLM 0).hasFDerivAt
      (by simp [Space.coordCLM_apply, Space.coord_apply])
    rw [Space.deriv_eq, he.fderiv_eq, hd.fderiv]
    simp [Space.coordCLM_apply, Space.coord_apply, Space.basis_apply]
  have h0 := hderiv (i := 0) (hasDerivAt_const _ 0) fun q hq => by simp [hF q hq]
  have h1 := hderiv (i := 1) hu fun q hq => by simp [hF q hq]
  have h2 := hderiv (i := 2) hv fun q hq => by simp [hF q hq]
  ext i
  fin_cases i <;> simp [Space.curl, h0, h1, h2]

private lemma linear_ode {c : ℝ} {w : ℝ → ℝ} (hw : ∀ x ∈ Set.Ioi 0, HasDerivAt w (c * w x) x) :
    ∀ x ∈ Set.Ioi 0, w x = w 1 * Real.exp (c * (x - 1)) := by
  have h (x : ℝ) (hx : x ∈ Set.Ioi 0) :
      HasDerivAt (fun x => w x * Real.exp (-(c * (x - 1)))) 0 x := by
    have he := (((hasDerivAt_id' x).sub_const 1).const_mul c).neg.exp
    exact ((hw x hx).mul he).congr_deriv (by ring)
  intro x hx
  have hc := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) (fun y hy => (h y hy).deriv)
    hx (Set.mem_Ioi.2 one_pos)
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma exp_growing_coeff_eq_zero {c C M : ℝ} (hc : 0 < c)
    (hM : ∀ x ∈ Set.Ioi 0, |C * Real.exp (c * (x - 1))| ≤ M) : C = 0 := by
  by_contra hC
  have hx : Tendsto (fun x : ℝ => x - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  have hlim : Tendsto (fun x : ℝ => |C| * Real.exp (c * (x - 1))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (hx.const_mul_atTop hc)).const_mul_atTop (abs_pos.mpr hC)
  obtain ⟨x, hx0, hxM⟩ :=
    ((eventually_gt_atTop 0).and (hlim.eventually (eventually_gt_atTop M))).exists
  exact hxM.not_ge (by simpa [abs_mul] using hM x hx0)

/-- In the London model, let `μ₀, n, m > 0`, `q ≠ 0`, and let the penetration depth be
`λ = √(m / (μ₀ n q²))`. A real profile `b`, continuous and bounded on `[0, ∞)` and twice
continuously differentiable on `(0, ∞)`, has surface value `b 0 = B₀`, for arbitrary real `B₀`.
On the open half-space `p 0 > 0`, let `B p = (0, 0, b (p 0))`, and let `J` be a continuously
differentiable spatial current field. If Ampère's law without displacement current gives
`curl B = μ₀ • J` and the London model assumption gives `curl J = -(n q² / m) • B`, then
`b x = B₀ exp (-x / λ)` for every `x ≥ 0`, and
`J p = (0, B₀ / (μ₀ λ) exp (-(p 0) / λ), 0)` whenever `p 0 > 0`.

The functions are extended to all real or spatial arguments, with hypotheses imposed only on
the stated domains. No differentiability or current formula is required at the surface,
and no separate `C¹`
assumption on `J` is needed beyond `hb_smooth` and the two curl equations.
London's equation is a hypothesis of the model; boundedness excludes the growing exponential.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III,
New Millennium Edition, online edition, California Institute of Technology, Sections 21-5 and 21-6:
https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S6. -/
public theorem exponential_magnetic_screening
    (μ₀ n m q B₀ lambda : ℝ) (hμ₀ : 0 < μ₀) (hn : 0 < n) (hm : 0 < m) (hq : q ≠ 0)
    (hLambda : lambda = Real.sqrt (m / (μ₀ * n * q ^ 2)))
    (b : ℝ → ℝ) (hb_continuous : ContinuousOn b (Set.Ici 0))
    (hb_smooth : ContDiffOn ℝ 2 b (Set.Ioi 0))
    (hb_bounded : Bornology.IsBounded (b '' Set.Ici 0)) (hb_surface : b 0 = B₀)
    (B J : Space → EuclideanSpace ℝ (Fin 3))
    (hB : ∀ p : Space, 0 < p 0 → B p = WithLp.toLp 2 ![0, 0, b (p 0)])
    (hAmpere : ∀ p : Space, 0 < p 0 → Space.curl B p = μ₀ • J p)
    (hLondon : ∀ p : Space, 0 < p 0 →
      Space.curl J p = -(n * q ^ 2 / m) • B p) :
    (∀ x : ℝ, 0 ≤ x → b x = B₀ * Real.exp (-x / lambda)) ∧
      ∀ p : Space, 0 < p 0 →
        J p = WithLp.toLp 2 ![0, B₀ / (μ₀ * lambda) * Real.exp (-(p 0) / lambda), 0] := by
  have hinner : 0 < m / (μ₀ * n * q ^ 2) := by positivity
  have hlam_pos : 0 < lambda := by rw [hLambda]; exact Real.sqrt_pos.mpr hinner
  set k : ℝ := lambda⁻¹ with hk_def
  have hk_pos : 0 < k := inv_pos.mpr hlam_pos
  have hk2 : k ^ 2 = μ₀ * n * q ^ 2 / m := by
    rw [hk_def, inv_pow, hLambda, Real.sq_sqrt hinner.le, inv_div]
  have hb_at : ∀ x ∈ Set.Ioi 0, HasDerivAt b (deriv b x) x := fun x hx =>
    ((hb_smooth.differentiableOn (by decide)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have hdb_at : ∀ x ∈ Set.Ioi 0, HasDerivAt (deriv b) (deriv (deriv b) x) x := fun x hx =>
    (((hb_smooth.deriv_of_isOpen (m := 1) isOpen_Ioi (by decide)).differentiableOn
      one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  -- Ampère's law determines the current, and London's equation then gives `b'' = k² b`.
  have hJ (p : Space) (hp : 0 < p 0) : J p = WithLp.toLp 2 ![0, -deriv b (p 0) / μ₀, 0] := by
    rw [← inv_smul_smul₀ hμ₀.ne' (J p), ← hAmpere p hp,
      curl_of_profile (u := 0) hB hp (hasDerivAt_const _ 0) (hb_at _ hp)]
    ext i
    fin_cases i <;> simp [div_eq_inv_mul]
  have hODE (x : ℝ) (hx : x ∈ Set.Ioi 0) : deriv (deriv b) x = k ^ 2 * b x := by
    let p : Space := ⟨fun _ => x⟩
    have hL := congrArg (fun v => v 2) (hLondon p hx)
    rw [curl_of_profile (p := p) (v := 0) hJ hx ((hdb_at x hx).neg.div_const μ₀)
      (hasDerivAt_const _ 0), hB p hx] at hL
    change -deriv (deriv b) x / μ₀ = -(n * q ^ 2 / m) * b x at hL
    rw [hk2]
    field_simp at hL ⊢
    linarith
  -- The operator `d/dx + k` kills the decaying term and multiplies the growing term by `2k`.
  have hplus := linear_ode (c := k) (w := fun x => deriv b x + k * b x) fun x hx =>
    ((hdb_at x hx).add ((hb_at x hx).const_mul k)).congr_deriv (by rw [hODE x hx]; ring)
  set C : ℝ := (deriv b 1 + k * b 1) / (2 * k) with hC
  have hC' : deriv b 1 + k * b 1 = 2 * k * C := by rw [hC]; field_simp
  simp only [hC'] at hplus
  have hremainder := linear_ode (c := -k) (w := fun x => b x - C * Real.exp (k * (x - 1)))
    fun x hx => by
      have he := (((hasDerivAt_id' x).sub_const 1).const_mul k).exp.const_mul C
      exact ((hb_at x hx).sub he).congr_deriv (by linear_combination hplus x hx)
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hremainder
  -- The growing term is the difference of two bounded functions on the positive half-line.
  obtain ⟨M, hM⟩ := hb_bounded.exists_norm_le
  have hC0 : C = 0 := by
    apply exp_growing_coeff_eq_zero (M := M + |b 1 - C| * Real.exp k) hk_pos
    intro x hx
    rw [← sub_sub_cancel (b x) (C * _), hremainder x hx]
    refine (abs_sub _ _).trans (add_le_add (hM _ ⟨x, hx.le, rfl⟩) ?_)
    rw [abs_mul, Real.abs_exp]
    gcongr
    linarith [mul_pos hk_pos hx]
  simp only [hC0, zero_mul, sub_zero, mul_zero] at hremainder hplus
  have hb_form : Set.EqOn b (fun x => b 1 * Real.exp (-k * (x - 1))) (Set.Ici 0) :=
    Set.EqOn.of_subset_closure hremainder hb_continuous (by fun_prop) Set.Ioi_subset_Ici_self
      (closure_Ioi _).ge
  have hb_final (x : ℝ) (hx : 0 ≤ x) : b x = B₀ * Real.exp (-x / lambda) := by
    rw [← hb_surface, hb_form hx, hb_form Set.self_mem_Ici, mul_assoc, ← Real.exp_add]
    rw [hk_def]
    ring_nf
  refine ⟨hb_final, fun p hp => ?_⟩
  have hd : deriv b (p 0) = -(k * b (p 0)) := eq_neg_of_add_eq_zero_left (hplus _ hp)
  rw [hJ p hp, hd, hb_final _ hp.le, neg_neg, hk_def]
  congr 3
  field_simp

end PhyslibExt.CondensedMatter
