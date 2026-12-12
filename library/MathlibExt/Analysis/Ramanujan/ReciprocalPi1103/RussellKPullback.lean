/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.PullbackExtension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellKData

/-!
# The differential polynomial of the Gauss pullback

Let `S = α + β` and `U = αβ`. Evaluated on `S`, `U`, and their first three derivatives,
the Russell polynomial `K` equals `−(α − β)⁵` times the difference of the two Schwarzian
invariants. Its vanishing gives the Gauss differential equation for the degree-29 multiplier.
-/

@[expose] public section

open Filter Topology Finset Real
noncomputable section
namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Legendre14


/-! ## From the Schwarzian identity to the pulled-back Gauss equation (generic calculus) -/

/- The Schwarzian-difference polynomial in the 3-jets of `α, β`:
`E = 4 w_α² w_β² α'² β'² [(2 I(α) α'² + {α,t}) − (2 I(β) β'² + {β,t})]`, with
`I(x) = 1/(4w²) − 3/(16 w)`, `w = x(1-x)` (the invariant of the normal form of the Gauss
equation for `₂F₁(1/4,3/4;1;x)`). -/
def SchwarzE (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) : ℝ :=
  (4 - 3 * (a0 * (1 - a0))) * (b0 * (1 - b0)) ^ 2 * a1 ^ 4 * b1 ^ 2
    + 4 * (a0 * (1 - a0)) ^ 2 * (b0 * (1 - b0)) ^ 2 * (2 * a3 * a1 * b1 ^ 2 - 3 * a2 ^ 2 * b1 ^ 2)
    - (4 - 3 * (b0 * (1 - b0))) * (a0 * (1 - a0)) ^ 2 * b1 ^ 4 * a1 ^ 2
    - 4 * (a0 * (1 - a0)) ^ 2 * (b0 * (1 - b0)) ^ 2 * (2 * b3 * b1 * a1 ^ 2 - 3 * b2 ^ 2 * a1 ^ 2)

/- `Q = N² = d α(1-α) β' / (β(1-β) α')`. -/
def Qf (d : ℝ) (α α1 β β1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  d * (α t * (1 - α t)) * β1 t / (β t * (1 - β t) * α1 t)

/- The `t`-derivative of `Qf`. -/
def Q1f (d : ℝ) (α α1 α2 β β1 β2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  d * (((1 - 2 * α t) * α1 t * β1 t + α t * (1 - α t) * β2 t) * (β t * (1 - β t) * α1 t)
      - α t * (1 - α t) * β1 t * ((1 - 2 * β t) * β1 t * α1 t + β t * (1 - β t) * α2 t))
    / (β t * (1 - β t) * α1 t) ^ 2

theorem node_of_schwarz {t₀ t₁ d : ℝ} (hd : 0 < d) (α α1 α2 α3 β β1 β2 β3 : ℝ → ℝ)
    (hα : ∀ t ∈ Set.Ioo t₀ t₁, α t ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : ∀ t ∈ Set.Ioo t₀ t₁, β t ∈ Set.Ioo (0 : ℝ) 1)
    (hα0d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α (α1 t) t)
    (hα1d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α1 (α2 t) t)
    (hα2d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α2 (α3 t) t)
    (hβ0d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β (β1 t) t)
    (hβ1d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β1 (β2 t) t)
    (hβ2d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β2 (β3 t) t)
    (hβ1 : ∀ t ∈ Set.Ioo t₀ t₁, β1 t ≠ 0)
    (hsgn : ∀ t ∈ Set.Ioo t₀ t₁, 0 < α1 t * β1 t)
    (hE : ∀ t ∈ Set.Ioo t₀ t₁,
      SchwarzE (α t) (α1 t) (α2 t) (α3 t) (β t) (β1 t) (β2 t) (β3 t) = 0) :
    ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt (fun s => √(Qf d α α1 β β1 s))
          (Q1f d α α1 α2 β β1 β2 t / (2 * √(Qf d α α1 β β1 t))) t ∧
      √(Qf d α α1 β β1 t) ^ 2 * (β t * (1 - β t) * α1 t) = d * (α t * (1 - α t)) * β1 t ∧
      HasDerivAt (fun s => β s * (1 - β s) *
          (Q1f d α α1 α2 β β1 β2 s / (2 * √(Qf d α α1 β β1 s))) / β1 s)
        (3 / 16 * (β1 t * √(Qf d α α1 β β1 t) - d * α1 t / √(Qf d α α1 β β1 t))) t := by
  intro t ht
  have hα1 : α1 t ≠ 0 := by
    intro h; have := hsgn t ht; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hwa : 0 < α t * (1 - α t) := mul_pos (hα t ht).1 (by linarith [(hα t ht).2])
  have hwb : 0 < β t * (1 - β t) := mul_pos (hβ t ht).1 (by linarith [(hβ t ht).2])
  have hQpos : 0 < Qf d α α1 β β1 t := by
    unfold Qf
    have : d * (α t * (1 - α t)) * β1 t / (β t * (1 - β t) * α1 t)
        = d * (α t * (1 - α t)) * (α1 t * β1 t) / (β t * (1 - β t) * α1 t ^ 2) := by
      field_simp
    rw [this]
    have := hsgn t ht
    positivity
  -- derivative of Q
  have hden : β t * (1 - β t) * α1 t ≠ 0 := mul_ne_zero hwb.ne' hα1
  have hQd : HasDerivAt (Qf d α α1 β β1) (Q1f d α α1 α2 β β1 β2 t) t := by
    have hn := ((((hα0d t ht).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hα0d t ht))).const_mul d)).fun_mul
      (hβ1d t ht)
    have hm := ((hβ0d t ht).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub (hβ0d t ht))).fun_mul
      (hα1d t ht)
    have hq := hn.fun_div hm hden
    refine (hq : HasDerivAt (Qf d α α1 β β1) _ t).congr_deriv ?_
    unfold Q1f
    field_simp
    ring
  have hNd := hQd.sqrt hQpos.ne'
  have hsq : √(Qf d α α1 β β1 t) ^ 2 = Qf d α α1 β β1 t := Real.sq_sqrt hQpos.le
  have hb0 : β t ≠ 0 := (hβ t ht).1.ne'
  have hb1 : 1 - β t ≠ 0 := by linarith [(hβ t ht).2]
  have ha0 : α t ≠ 0 := (hα t ht).1.ne'
  have ha1 : 1 - α t ≠ 0 := by linarith [(hα t ht).2]
  have hn0 : √(Qf d α α1 β β1 t) ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  refine ⟨hNd, ?_, ?_⟩
  · rw [hsq]; unfold Qf; field_simp
  · have A0 := hα0d t ht; have A1 := hα1d t ht; have A2 := hα2d t ht
    have B0 := hβ0d t ht; have B1 := hβ1d t ht; have B2 := hβ2d t ht
    have oA := (hasDerivAt_const t (1 : ℝ)).fun_sub A0
    have oB := (hasDerivAt_const t (1 : ℝ)).fun_sub B0
    have tA := (hasDerivAt_const t (1 : ℝ)).fun_sub (A0.const_mul 2)
    have tB := (hasDerivAt_const t (1 : ℝ)).fun_sub (B0.const_mul 2)
    have T1 := ((tA.fun_mul A1).fun_mul B1).fun_add ((A0.fun_mul oA).fun_mul B2)
    have T2 := (B0.fun_mul oB).fun_mul A1
    have T3 := ((A0.fun_mul oA).fun_mul B1).fun_mul (((tB.fun_mul B1).fun_mul A1).fun_add
      ((B0.fun_mul oB).fun_mul A2))
    have hQ1d := (((T1.fun_mul T2).fun_sub T3).const_mul d).fun_div (T2.fun_pow 2)
      (pow_ne_zero 2 hden)
    have hq2 : deriv (Q1f d α α1 α2 β β1 β2) t = _ := hQ1d.deriv
    have hQ1d' : HasDerivAt (Q1f d α α1 α2 β β1 β2) (deriv (Q1f d α α1 α2 β β1 β2) t) t :=
      hQ1d.differentiableAt.hasDerivAt
    have hR := ((B0.fun_mul oB).fun_mul hQ1d').fun_div B1 (hβ1 t ht)
    have key : 2 * Qf d α α1 β β1 t *
          (((β1 t * (1 - β t) + β t * (0 - β1 t)) * Q1f d α α1 α2 β β1 β2 t +
            β t * (1 - β t) * deriv (Q1f d α α1 α2 β β1 β2) t) * β1 t
                - β t * (1 - β t) * Q1f d α α1 α2 β β1 β2 t * β2 t) / β1 t ^ 2
        - β t * (1 - β t) * Q1f d α α1 α2 β β1 β2 t / β1 t * Q1f d α α1 α2 β β1 β2 t
        - 3 / 4 * (β1 t * Qf d α α1 β β1 t ^ 2 - d * α1 t * Qf d α α1 β β1 t) = 0 := by
      rw [hq2]
      unfold Qf Q1f
      have hE' := hE t ht
      unfold SchwarzE at hE'
      field_simp
      push_cast
      linear_combination (α1 t * β t * d ^ 2 * (β t - 1) / β1 t) * hE'
    have hM := ((B0.fun_mul oB).fun_mul (hQ1d'.fun_div (hNd.const_mul 2)
        (mul_ne_zero two_ne_zero hn0))).fun_div B1 (hβ1 t ht)
    refine hM.congr_deriv ?_
    field_simp
    have hb1' := hβ1 t ht
    linear_combination (norm := skip) 16 * key
        + (-4*(3*(Qf d α α1 β β1 t)*β1 t^3 - 8*(Q1f d α α1 α2 β β1 β2 t)*β t^2*β2 t
        + 16*(Q1f d α α1 α2 β β1 β2 t)*β t*β1 t^2 + 8*(Q1f d α α1 α2 β β1 β2 t)*β t*β2 t
        - 8*(Q1f d α α1 α2 β β1 β2 t)*β1 t^2 - 3*α1 t*β1 t^2*d
        + 8*β t^2*β1 t*(deriv (Q1f d α α1 α2 β β1 β2) t)
        - 8*β t*β1 t*(deriv (Q1f d α α1 α2 β β1 β2) t)
        + 3*β1 t^3*(√(Qf d α α1 β β1 t))^2)/β1 t^2) * hsq
    field_simp
    ring

set_option maxRecDepth 10000 in -- unfolding the 249-entry `K` table
/- `K` on the jets of `S = α+β`, `U = αβ` is `-(α-β)⁵` times the Schwarzian difference. -/
private theorem RussellK_jets (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    RussellK (a0 + b0) (a0 * b0) (a1 + b1) (a2 + b2) (a3 + b3) (a1 * b0 + a0 * b1)
      (a2 * b0 + 2 * a1 * b1 + a0 * b2) (a3 * b0 + 3 * a2 * b1 + 3 * a1 * b2 + a0 * b3)
      = -(a0 - b0) ^ 5 * SchwarzE a0 a1 a2 a3 b0 b1 b2 b3 := by
  simp only [RussellK, russellKTerms, PolyCert.mEval, PolyCert.monoVal, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  unfold SchwarzE
  push_cast
  ring

theorem schwarzE_of_K {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ} (hab : a0 ≠ b0)
    (hK : RussellK (a0 + b0) (a0 * b0) (a1 + b1) (a2 + b2) (a3 + b3) (a1 * b0 + a0 * b1)
      (a2 * b0 + 2 * a1 * b1 + a0 * b2) (a3 * b0 + 3 * a2 * b1 + 3 * a1 * b2 + a0 * b3) = 0) :
    SchwarzE a0 a1 a2 a3 b0 b1 b2 b3 = 0 := by
  rw [RussellK_jets] at hK
  have h5 : (a0 - b0) ^ 5 ≠ 0 := pow_ne_zero 5 (sub_ne_zero.mpr hab)
  rcases mul_eq_zero.mp hK with h | h
  · exact absurd (neg_eq_zero.mp h) h5
  · exact h

set_option maxRecDepth 10000 in -- unfolding the 249-entry `K` table
/- The same covariance for `K` in the `(S, U)`-jets: `K = 0` along one parametrisation of a branch
iff along any other with `h1 ≠ 0` (e.g. the flow of the tangent field `P_v ∂_u - P_u ∂_v` versus
the graph parameter `v`). -/
theorem RussellK_reparam (S U S1 S2 S3 U1 U2 U3 h1 h2 h3 : ℝ) :
    RussellK S U (h1 * S1) (h2 * S1 + h1 ^ 2 * S2) (h3 * S1 + 3 * h1 * h2 * S2 + h1 ^ 3 * S3)
      (h1 * U1) (h2 * U1 + h1 ^ 2 * U2) (h3 * U1 + 3 * h1 * h2 * U2 + h1 ^ 3 * U3)
      = h1 ^ 6 * RussellK S U S1 S2 S3 U1 U2 U3 := by
  simp only [RussellK, russellKTerms, PolyCert.mEval, PolyCert.monoVal, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

end Legendre14

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
