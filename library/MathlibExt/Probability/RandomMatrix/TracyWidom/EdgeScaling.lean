/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Rescaling the equations at the end point

The differential equations of `EdgeVariables` after the substitution `t = t0 + sg s`.

## Main definitions

* `ScaleRel` : the relations between the centre `t0`, the scale `sg` and the small parameters.

## Main results

* `scaled_q`, `scaled_p`, `scaled_u`, `scaled_K`, `scaled_F` : the rescaled equations.
-/

@[expose] public section

open Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

/-- The relations between a geometric mean `a0`, an edge `t0`, a scale `sg` and the small parameters
`ε`, `δ`, `l`: the numbers `ε`, `δ` and `l` are positive, `a0 ε δ = 1`, `t0 δ² = ε`, `sg δ = ε` and
`l² = δ`. -/
structure ScaleRel (a0 t0 sg ε δ l : ℝ) : Prop where
  hε : 0 < ε
  hδ : 0 < δ
  hl : 0 < l
  ha : a0 * (ε * δ) = 1
  ht : t0 * δ ^ 2 = ε
  hs : sg * δ = ε
  hl2 : l ^ 2 = δ

namespace ScaleRel

variable {a0 t0 sg ε δ l : ℝ} (h : ScaleRel a0 t0 sg ε δ l)
include h

/-- If the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, then
`a0 = 1 / (ε δ)`. -/
lemma a0_eq : a0 = 1 / (ε * δ) := by
  have := h.hε; have := h.hδ
  rw [eq_div_iff (by positivity)]; exact h.ha

/-- If the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, then
`t0 = ε / δ²`. -/
lemma t0_eq : t0 = ε / δ ^ 2 := by
  have := h.hδ
  rw [eq_div_iff (by positivity)]; exact h.ht

/-- If the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, then
`sg = ε / δ`. -/
lemma sg_eq : sg = ε / δ := by
  have := h.hδ
  rw [eq_div_iff (by positivity)]; exact h.hs

/-- If the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, then the number
`a0` is positive. -/
lemma a0_pos : 0 < a0 := by rw [h.a0_eq]; have := h.hε; have := h.hδ; positivity

/-- If the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, then the number
`t0` is positive. -/
lemma t0_pos : 0 < t0 := by rw [h.t0_eq]; have := h.hε; have := h.hδ; positivity

/-- If the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, then the number
`sg` is positive. -/
lemma sg_pos : 0 < sg := by rw [h.sg_eq]; have := h.hε; have := h.hδ; positivity

/-- If the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, then
`t0 + sg s = t0 (1 + δ s)` for every real `s`. -/
lemma t_eq (s : ℝ) : t0 + sg * s = t0 * (1 + δ * s) := by
  have := h.hδ
  rw [h.t0_eq, h.sg_eq]; field_simp

/-- If the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, then
`t0 + sg s > 0` for every real `s` with `1 + δ s > 0`. -/
lemma t_pos {s : ℝ} (hs : 0 < 1 + δ * s) : 0 < t0 + sg * s := by
  rw [h.t_eq]; exact mul_pos h.t0_pos hs

end ScaleRel

/-- The function `s ↦ t0 + sg s` has the derivative `sg` at every real `s`. -/
lemma hasDerivAt_affine (t0 sg s : ℝ) : HasDerivAt (fun s => t0 + sg * s) sg s := by
  simpa using ((hasDerivAt_id s).const_mul sg).const_add t0

section Scaled

variable {a0 t0 sg ε δ l : ℝ} (h : ScaleRel a0 t0 sg ε δ l) {Q P R C F : ℝ → ℝ}
include h

/-- Let the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, let
`1 + δ s > 0` and put `t = t0 + sg s`. Suppose that `Q` has at `t` the derivative
`((t0/2 - a0 - t/2) Q(t) + P(t) - t Q(t)³ / 2) / t`. Then the functions `q(x) = Q(t0 + sg x) / l`
and `p(x) = δ (P(t0 + sg x) - a0 Q(t0 + sg x)) / l` satisfy
`q'(s) = (p(s) - ε s q(s) / 2) / (1 + δ s) - ε q(s)³ / 2`. -/
lemma scaled_q {s : ℝ} (hs : 0 < 1 + δ * s)
    (hQ : HasDerivAt Q (((t0 / 2 - a0 - (t0 + sg * s) / 2) * Q (t0 + sg * s) + P (t0 + sg * s)
      - (t0 + sg * s) * Q (t0 + sg * s) ^ 3 / 2) / (t0 + sg * s)) (t0 + sg * s)) :
    HasDerivAt (fun s => Q (t0 + sg * s) / l)
      ((δ * (P (t0 + sg * s) - a0 * Q (t0 + sg * s)) / l - ε * s * (Q (t0 + sg * s) / l) / 2)
        / (1 + δ * s) - ε * (Q (t0 + sg * s) / l) ^ 3 / 2) s := by
  have h1 := (HasDerivAt.comp s hQ (hasDerivAt_affine t0 sg s)).div_const l
  refine h1.congr_deriv ?_
  have hε := h.hε; have hδ := h.hδ; have hl := h.hl
  rw [h.t_eq] at *
  generalize Q (t0 * (1 + δ * s)) = q
  generalize P (t0 * (1 + δ * s)) = p
  have h2 : (l : ℝ) ^ 3 = l * δ := by rw [pow_succ, h.hl2]; ring
  rw [div_pow, h2, h.a0_eq, h.t0_eq, h.sg_eq]
  have h3 : δ * s + 1 ≠ 0 := by linarith
  have h4 : 1 + δ * s ≠ 0 := hs.ne'
  field_simp
  ring

/-- Let the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, let
`1 + δ s > 0` and put `t = t0 + sg s`. Suppose that `Q` has at `t` the derivative
`((t0/2 - a0 - t/2) Q(t) + P(t) - t Q(t)³ / 2) / t` and that `P` has at `t` the derivative
`((t/2 - (t0/2 - a0)) P(t) - a0² Q(t) + t R(t) Q(t) + (3/2) t Q(t)² P(t)) / t`. Then the functions
`q(x) = Q(t0 + sg x) / l`, `p(x) = δ (P(t0 + sg x) - a0 Q(t0 + sg x)) / l` and
`u(x) = sg R(t0 + sg x)` satisfy
`p'(s) = (s q(s) + ε s p(s) / 2) / (1 + δ s) + 2 q(s)³ + (3/2) ε p(s) q(s)² + δ u(s) q(s)`. -/
lemma scaled_p {s : ℝ} (hs : 0 < 1 + δ * s)
    (hQ : HasDerivAt Q (((t0 / 2 - a0 - (t0 + sg * s) / 2) * Q (t0 + sg * s) + P (t0 + sg * s)
      - (t0 + sg * s) * Q (t0 + sg * s) ^ 3 / 2) / (t0 + sg * s)) (t0 + sg * s))
    (hP : HasDerivAt P ((((t0 + sg * s) / 2 - (t0 / 2 - a0)) * P (t0 + sg * s)
      - a0 ^ 2 * Q (t0 + sg * s) + (t0 + sg * s) * R (t0 + sg * s) * Q (t0 + sg * s)
      + 3 / 2 * (t0 + sg * s) * Q (t0 + sg * s) ^ 2 * P (t0 + sg * s)) / (t0 + sg * s))
      (t0 + sg * s)) :
    HasDerivAt (fun s => δ * (P (t0 + sg * s) - a0 * Q (t0 + sg * s)) / l)
      ((s * (Q (t0 + sg * s) / l) + ε * s * (δ * (P (t0 + sg * s) - a0 * Q (t0 + sg * s)) / l) / 2)
        / (1 + δ * s) + 2 * (Q (t0 + sg * s) / l) ^ 3
        + 3 / 2 * ε * (δ * (P (t0 + sg * s) - a0 * Q (t0 + sg * s)) / l) * (Q (t0 + sg * s) / l) ^ 2
        + δ * (sg * R (t0 + sg * s)) * (Q (t0 + sg * s) / l)) s := by
  have h0 := hasDerivAt_affine t0 sg s
  have h1 := (((HasDerivAt.comp s hP h0).sub ((HasDerivAt.comp s hQ h0).const_mul a0)).const_mul
    δ).div_const l
  refine h1.congr_deriv ?_
  have hε := h.hε; have hδ := h.hδ; have hl := h.hl
  rw [h.t_eq] at *
  generalize Q (t0 * (1 + δ * s)) = q
  generalize P (t0 * (1 + δ * s)) = p
  generalize R (t0 * (1 + δ * s)) = r
  have h2 : (l : ℝ) ^ 3 = l * δ := by rw [pow_succ, h.hl2]; ring
  rw [div_pow, div_pow, h2, h.hl2, h.a0_eq, h.t0_eq, h.sg_eq]
  have h4 : 1 + δ * s ≠ 0 := hs.ne'
  field_simp
  ring

/-- Let the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, let
`1 + δ s > 0` and put `t = t0 + sg s`. Suppose that the function `x ↦ x R(x)` has at `t` the
derivative `-Q(t) P(t)`. Then the functions `q(x) = Q(t0 + sg x) / l`,
`p(x) = δ (P(t0 + sg x) - a0 Q(t0 + sg x)) / l` and `u(x) = sg R(t0 + sg x)` satisfy
`u'(s) = -(q(s)² + ε p(s) q(s) + δ u(s)) / (1 + δ s)`. -/
lemma scaled_u {s : ℝ} (hs : 0 < 1 + δ * s)
    (hR : HasDerivAt (fun t => t * R t) (-(Q (t0 + sg * s) * P (t0 + sg * s))) (t0 + sg * s)) :
    HasDerivAt (fun s => sg * R (t0 + sg * s))
      (-((Q (t0 + sg * s) / l) ^ 2 + ε * (δ * (P (t0 + sg * s) - a0 * Q (t0 + sg * s)) / l)
        * (Q (t0 + sg * s) / l) + δ * (sg * R (t0 + sg * s))) / (1 + δ * s)) s := by
  have h0 := hasDerivAt_affine t0 sg s
  have ht := h.t_pos hs
  have h1 := ((HasDerivAt.comp s hR h0).fun_div h0 ht.ne').const_mul sg
  have h3 : (fun s => sg * R (t0 + sg * s)) =ᶠ[𝓝 s] fun y => sg *
      (((fun t => t * R t) ∘ fun s => t0 + sg * s) y / (t0 + sg * y)) := by
    have hc : ContinuousAt (fun s => 1 + δ * s) s := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds hs)] with x hx
    have := (h.t_pos hx).ne'
    simp only [Function.comp]
    field_simp
  refine (h1.congr_of_eventuallyEq h3).congr_deriv ?_
  have hε := h.hε; have hδ := h.hδ; have hl := h.hl
  simp only [Function.comp]
  rw [h.t_eq] at *
  generalize Q (t0 * (1 + δ * s)) = q
  generalize P (t0 * (1 + δ * s)) = p
  generalize R (t0 * (1 + δ * s)) = r
  have e1 : (q / l) ^ 2 = q ^ 2 / δ := by rw [div_pow, h.hl2]
  have e2 : ε * (δ * (p - a0 * q) / l) * (q / l) = ε * (p - a0 * q) * q := by
    have : δ / l / l = 1 := by rw [div_div, ← sq, h.hl2, div_self hδ.ne']
    calc _ = ε * (p - a0 * q) * q * (δ / l / l) := by ring
      _ = _ := by rw [this, mul_one]
  rw [e1, e2, h.a0_eq, h.t0_eq, h.sg_eq]
  have h4 : 1 + δ * s ≠ 0 := hs.ne'
  field_simp
  ring

/-- Let the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, let
`1 + δ s > 0` and put `t = t0 + sg s`. Suppose that `C` has at `t` the derivative
`(P(t) - Q(t) C(t)²) / (2 √t) + Q(t)² C(t) / 2`. Then the functions `q(x) = Q(t0 + sg x) / l`,
`p(x) = δ (P(t0 + sg x) - a0 Q(t0 + sg x)) / l` and `K(x) = C(t0 + sg x) / √a0` satisfy
`K'(s) = (q(s) + ε p(s) - q(s) K(s)²) / (2 √(1 + δ s)) + ε q(s)² K(s) / 2`. -/
lemma scaled_K {s : ℝ} (hs : 0 < 1 + δ * s)
    (hC : HasDerivAt C ((P (t0 + sg * s) - Q (t0 + sg * s) * C (t0 + sg * s) ^ 2)
      / (2 * √(t0 + sg * s)) + Q (t0 + sg * s) ^ 2 * C (t0 + sg * s) / 2) (t0 + sg * s)) :
    HasDerivAt (fun s => C (t0 + sg * s) / √a0)
      ((Q (t0 + sg * s) / l + ε * (δ * (P (t0 + sg * s) - a0 * Q (t0 + sg * s)) / l)
        - Q (t0 + sg * s) / l * (C (t0 + sg * s) / √a0) ^ 2) / (2 * √(1 + δ * s))
        + ε * (Q (t0 + sg * s) / l) ^ 2 * (C (t0 + sg * s) / √a0) / 2) s := by
  have h0 := hasDerivAt_affine t0 sg s
  have h1 := (HasDerivAt.comp s hC h0).div_const (√a0)
  refine h1.congr_deriv ?_
  have hε := h.hε; have hδ := h.hδ; have hl := h.hl
  have ha := h.a0_pos
  have ht0 := h.t0_pos
  rw [h.t_eq] at *
  generalize Q (t0 * (1 + δ * s)) = q
  generalize P (t0 * (1 + δ * s)) = p
  generalize C (t0 * (1 + δ * s)) = c
  have e0 : 0 < √a0 := Real.sqrt_pos.2 ha
  have e1 : √a0 ^ 2 = a0 := Real.sq_sqrt ha.le
  have e2 : 0 < √(1 + δ * s) := Real.sqrt_pos.2 hs
  have e3 : 0 < √t0 := Real.sqrt_pos.2 ht0
  -- the key relation between the square roots
  have e4 : sg * l * √a0 = √t0 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq ht0.le (by have := h.sg_pos; positivity)]
    have : sg * l * √a0 * (sg * l * √a0) = sg ^ 2 * l ^ 2 * √a0 ^ 2 := by ring
    rw [this, e1, h.hl2, h.a0_eq, h.t0_eq, h.sg_eq]
    field_simp
  rw [Real.sqrt_mul ht0.le, div_pow, div_pow, h.hl2, e1, ← e4]
  have e5 : ε * δ * a0 = 1 := by have := h.ha; linarith
  have e6 : sg = ε / δ := h.sg_eq
  have e7 : ε * δ = 1 / a0 := by rw [eq_div_iff ha.ne', e5]
  have hR : q / l + ε * (δ * (p - a0 * q) / l) - q / l * (c ^ 2 / a0)
      = (p - q * c ^ 2) / (l * a0) := by
    have e8 : ε * (δ * (p - a0 * q) / l) = (p * (ε * δ) - q * (ε * δ * a0)) / l := by ring
    rw [e8, e5, e7]; field_simp; ring
  rw [hR, e6]
  clear hC h1 h0 e4 e5 e7 hR e3
  generalize √(1 + δ * s) = T at *
  generalize √a0 = r at *
  subst e1
  field_simp

/-- Let the numbers `a0`, `t0`, `sg`, `ε`, `δ`, `l` satisfy the relations `ScaleRel`, let
`1 + δ s > 0` and put `t = t0 + sg s`. Suppose that `F` has at `t` the derivative
`(R(t) + C(t) Q(t) / √t) F(t) / 2`. Then the functions `q(x) = Q(t0 + sg x) / l`,
`u(x) = sg R(t0 + sg x)`, `K(x) = C(t0 + sg x) / √a0` and `f(x) = F(t0 + sg x)` satisfy
`f'(s) = (u(s) + K(s) q(s) / √(1 + δ s)) f(s) / 2`. -/
lemma scaled_F {s : ℝ} (hs : 0 < 1 + δ * s)
    (hF : HasDerivAt F (1 / 2 * (R (t0 + sg * s) + C (t0 + sg * s) * Q (t0 + sg * s)
      / √(t0 + sg * s)) * F (t0 + sg * s)) (t0 + sg * s)) :
    HasDerivAt (fun s => F (t0 + sg * s))
      ((sg * R (t0 + sg * s) + C (t0 + sg * s) / √a0 * (Q (t0 + sg * s) / l) / √(1 + δ * s))
        * F (t0 + sg * s) / 2) s := by
  have h0 := hasDerivAt_affine t0 sg s
  have h1 := HasDerivAt.comp s hF h0
  refine h1.congr_deriv ?_
  have hε := h.hε; have hδ := h.hδ; have hl := h.hl
  have ha := h.a0_pos
  have ht0 := h.t0_pos
  rw [h.t_eq] at *
  generalize Q (t0 * (1 + δ * s)) = q
  generalize R (t0 * (1 + δ * s)) = r
  generalize C (t0 * (1 + δ * s)) = c
  generalize F (t0 * (1 + δ * s)) = f
  have e0 : 0 < √a0 := Real.sqrt_pos.2 ha
  have e1 : √a0 ^ 2 = a0 := Real.sq_sqrt ha.le
  have e2 : 0 < √(1 + δ * s) := Real.sqrt_pos.2 hs
  have e4 : sg * l * √a0 = √t0 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq ht0.le (by have := h.sg_pos; positivity)]
    have : sg * l * √a0 * (sg * l * √a0) = sg ^ 2 * l ^ 2 * √a0 ^ 2 := by ring
    rw [this, e1, h.hl2, h.a0_eq, h.t0_eq, h.sg_eq]
    field_simp
  have hsg := h.sg_pos
  rw [Real.sqrt_mul ht0.le, ← e4]
  field_simp

end Scaled

end

end MathlibExt.Probability.TracyWidom
