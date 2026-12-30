/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unique sheet resistance from two van der Pauw resistances

For positive four-probe resistances $R_A$ and $R_B$, the van der Pauw function
$x \mapsto \exp(-\pi R_A / x) + \exp(-\pi R_B / x)$ is continuous and strictly increasing on
$(0, \infty)$, with limits $0$ at $0^+$ and $2$ at $\infty$, so it takes the value $1$ at exactly
one positive point, the sheet resistance; that point lies between $\pi \min(R_A, R_B) / \log 2$
and $\pi (R_A + R_B) / (2 \log 2)$, with either bound attained exactly when $R_A = R_B$
(`vanDerPauw_sheetResistance`).

## Implementation notes

The theorem keeps the full name, statement and docstring under which it was stated as a wanted
result, so its page stays linked. The value $1$ is attained by the intermediate value theorem
between a point near $0$ where the function is below $1$ and a large point where it is above $1$,
and only once by strict monotonicity. The upper bound comes from the convexity of $\exp$ at the
weights $1/2$ and $1/2$ (`convexOn_exp`), and its equality case from strict convexity
(`strictConvexOn_exp`); the lower bound from bounding both terms by the term of the smaller
resistance.
-/

open Filter Topology Set

namespace WantedExt.Physics

open Real

/-- Let `R_A, R_B > 0` be the two four-probe resistances of the van der Pauw method for a thin
sample with four contacts in cyclic order, and let `F x = exp (-π * R_A / x) + exp (-π * R_B / x)`
for `x > 0`. Then:

1. `F` is continuous and strictly increasing on `(0, ∞)`, `F x → 0` as `x → 0⁺` and `F x → 2` as
   `x → ∞`, and there is exactly one `R_s > 0` with `F R_s = 1`, the sheet resistance of the van
   der Pauw equation;
2. every such `R_s` satisfies `R_s ≤ π * (R_A + R_B) / (2 * log 2)`, with equality if and only if
   `R_A = R_B`, and then `R_s = π * R_A / log 2`;
3. `R_s ≥ π * min R_A R_B / log 2`, with equality if and only if `R_A = R_B`.

Source: K. R. Szymański, C. J. Walczyk and J. L. Cieśliński, *Determination of topological
properties of thin samples by the van der Pauw method*, arXiv:1905.09775v1 (2019), Eq. (2) and the
definition of sheet resistance beside it. -/
public theorem vanDerPauw_sheetResistance {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) :
    let F : ℝ → ℝ := fun x => exp (-π * R_A / x) + exp (-π * R_B / x)
    (ContinuousOn F (Ioi 0) ∧ StrictMonoOn F (Ioi 0) ∧ Tendsto F (𝓝[>] 0) (𝓝 0) ∧
      Tendsto F atTop (𝓝 2) ∧ ∃! Rs : ℝ, 0 < Rs ∧ F Rs = 1) ∧
    (∀ Rs : ℝ, 0 < Rs → F Rs = 1 →
      Rs ≤ π * (R_A + R_B) / (2 * log 2) ∧ (Rs = π * (R_A + R_B) / (2 * log 2) ↔ R_A = R_B) ∧
        (R_A = R_B → Rs = π * R_A / log 2)) ∧
    ∀ Rs : ℝ, 0 < Rs → F Rs = 1 →
      π * min R_A R_B / log 2 ≤ Rs ∧ (Rs = π * min R_A R_B / log 2 ↔ R_A = R_B) := by
  intro F
  have hπ : 0 < π := Real.pi_pos
  have hlog : 0 < log 2 := Real.log_pos one_lt_two
  have hexp_log : exp (-log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  -- Each term `exp (-π * R / x)` written with the positive ratio `π * R / x`.
  have hterm : ∀ R x : ℝ, -π * R / x = -(π * R / x) := fun R x ↦ by ring
  have hcont : ContinuousOn F (Ioi 0) := by
    have h : ∀ R : ℝ, ContinuousOn (fun x : ℝ ↦ exp (-π * R / x)) (Ioi 0) := fun R ↦
      (continuousOn_const.div continuousOn_id fun x hx ↦ (mem_Ioi.1 hx).ne').rexp
    exact (h R_A).add (h R_B)
  have hmono : StrictMonoOn F (Ioi 0) := by
    intro x hx y hy hxy
    have h : ∀ R : ℝ, 0 < R → exp (-π * R / x) < exp (-π * R / y) := by
      intro R hR
      rw [Real.exp_lt_exp, hterm, hterm, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left (mul_pos hπ hR) hx hxy
    exact add_lt_add (h R_A hA) (h R_B hB)
  have hzero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h : ∀ R : ℝ, 0 < R → Tendsto (fun x : ℝ ↦ exp (-π * R / x)) (𝓝[>] 0) (𝓝 0) := by
      intro R hR
      have hneg : -π * R < 0 := by nlinarith
      have hbot : Tendsto (fun x : ℝ ↦ -π * R / x) (𝓝[>] 0) atBot := by
        simpa only [div_eq_mul_inv] using
          (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg hneg
      exact Real.tendsto_exp_atBot.comp hbot
    have h2 := (h R_A hA).add (h R_B hB)
    rw [add_zero] at h2
    exact h2
  have htop : Tendsto F atTop (𝓝 2) := by
    have h : ∀ R : ℝ, Tendsto (fun x : ℝ ↦ exp (-π * R / x)) atTop (𝓝 1) := by
      intro R
      have h0 : Tendsto (fun x : ℝ ↦ -π * R / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h1 := (Real.continuous_exp.tendsto 0).comp h0
      rw [Real.exp_zero] at h1
      exact h1
    have h2 := (h R_A).add (h R_B)
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h2
    exact h2
  have hexu : ∃! Rs : ℝ, 0 < Rs ∧ F Rs = 1 := by
    obtain ⟨a, ha1, ha0⟩ :=
      ((hzero.eventually (gt_mem_nhds one_pos)).and self_mem_nhdsWithin).exists
    obtain ⟨b, hb1, hab⟩ := ((htop.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
      (eventually_gt_atTop a)).exists
    have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha0 hx.1
    obtain ⟨c, hc, hFc⟩ := intermediate_value_Icc hab.le (hcont.mono hsub) ⟨ha1.le, hb1.le⟩
    exact ⟨c, ⟨hsub hc, hFc⟩, fun y hy ↦ hmono.injOn hy.1 (hsub hc) (hy.2.trans hFc.symm)⟩
  refine ⟨⟨hcont, hmono, hzero, htop, hexu⟩, ?_⟩
  simp only [← forall_and]
  intro Rs hRs hF
  change exp (-π * R_A / Rs) + exp (-π * R_B / Rs) = 1 at hF
  by_cases hAB : R_A = R_B
  · subst R_B
    have he : -π * R_A / Rs = -log 2 := by
      apply Real.exp_injective
      rw [hexp_log]
      linarith only [hF]
    rw [hterm, neg_inj, div_eq_iff hRs.ne'] at he
    have hval : Rs = π * R_A / log 2 := by rw [eq_div_iff hlog.ne', he, mul_comm]
    have hsum : π * (R_A + R_A) / (2 * log 2) = π * R_A / log 2 := by ring
    simp [hval, hsum]
  have hanti : StrictAnti (fun R : ℝ ↦ -π * R / Rs) := fun _ _ h ↦
    div_lt_div_of_pos_right (mul_lt_mul_of_neg_left h (neg_neg_of_pos hπ)) hRs
  -- At the midpoint of the distinct exponents, the exponential is strictly below 1/2.
  have hup : Rs < π * (R_A + R_B) / (2 * log 2) := by
    have hmid := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) (hanti.injective.ne hAB)
      one_half_pos one_half_pos (add_halves _)
    simp only [smul_eq_mul, ← mul_add, hF, mul_one] at hmid
    have hlt := Real.exp_lt_exp.mp (hmid.trans_eq hexp_log.symm)
    field_simp at hlt ⊢
    linarith only [hlt]
  -- The smaller resistance gives the larger of two terms summing to 1.
  have hlow : π * min R_A R_B / log 2 < Rs := by
    have hhalf : exp (-log 2) < exp (-π * min R_A R_B / Rs) := by
      rw [hexp_log]
      rcases Ne.lt_or_gt hAB with h | h
      · rw [min_eq_left h.le]
        linarith only [hF, Real.exp_lt_exp.mpr (hanti h)]
      · rw [min_eq_right h.le]
        linarith only [hF, Real.exp_lt_exp.mpr (hanti h)]
    rw [Real.exp_lt_exp, hterm, neg_lt_neg_iff, div_lt_iff₀ hRs] at hhalf
    rwa [div_lt_iff₀ hlog, mul_comm Rs]
  simp [hAB, hup.le, hup.ne, hlow.le, hlow.ne']

end WantedExt.Physics
