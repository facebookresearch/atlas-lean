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
  -- The value of a root when the two resistances are equal.
  have hequal : ∀ Rs : ℝ, 0 < Rs → F Rs = 1 → R_A = R_B → Rs = π * R_A / log 2 := by
    intro Rs hRs hF hAB
    have h2 : exp (-π * R_A / Rs) = exp (-log 2) := by
      have : F Rs = 2 * exp (-π * R_A / Rs) := by
        change exp (-π * R_A / Rs) + exp (-π * R_B / Rs) = _
        rw [← hAB]
        ring
      rw [hexp_log]
      linarith
    have h3 : π * R_A / Rs = log 2 := by
      have := Real.exp_injective h2
      rw [hterm] at this
      linarith
    rw [div_eq_iff hRs.ne'] at h3
    rw [eq_div_iff hlog.ne']
    linarith
  refine ⟨⟨hcont, hmono, hzero, htop, hexu⟩, ?_, ?_⟩
  · intro Rs hRs hF
    have hF' : exp (-π * R_A / Rs) + exp (-π * R_B / Rs) = 1 := hF
    have hmid : (-π * R_A / Rs + -π * R_B / Rs) / 2 = -(π * (R_A + R_B) / (2 * Rs)) := by
      field_simp
      ring
    have hamgm : 2 * exp ((-π * R_A / Rs + -π * R_B / Rs) / 2) ≤
        exp (-π * R_A / Rs) + exp (-π * R_B / Rs) := by
      have h := convexOn_exp.2 (mem_univ (-π * R_A / Rs)) (mem_univ (-π * R_B / Rs))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h
      have e : (1 / 2 : ℝ) * (-π * R_A / Rs) + 1 / 2 * (-π * R_B / Rs) =
          (-π * R_A / Rs + -π * R_B / Rs) / 2 := by ring
      rw [e] at h
      linarith
    rw [hmid, hF'] at hamgm
    have hle : exp (-(π * (R_A + R_B) / (2 * Rs))) ≤ exp (-log 2) := by
      rw [hexp_log]
      linarith
    have hlog_le : log 2 ≤ π * (R_A + R_B) / (2 * Rs) := by
      have := Real.exp_le_exp.1 hle
      linarith
    have hRs2 : 0 < 2 * Rs := by positivity
    rw [le_div_iff₀ hRs2] at hlog_le
    refine ⟨?_, ⟨fun heq ↦ ?_, fun hAB ↦ ?_⟩, hequal Rs hRs hF⟩
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · -- At the upper bound the two exponents agree, so the resistances agree.
      have ht : π * (R_A + R_B) / (2 * Rs) = log 2 := by
        rw [heq]
        field_simp
      have hsum : exp (-π * R_A / Rs) + exp (-π * R_B / Rs) =
          2 * exp ((-π * R_A / Rs + -π * R_B / Rs) / 2) := by
        rw [hmid, ht, hexp_log, hF']
        norm_num
      have huv : -π * R_A / Rs = -π * R_B / Rs := by
        by_contra hne
        have hs := strictConvexOn_exp.2 (mem_univ (-π * R_A / Rs)) (mem_univ (-π * R_B / Rs)) hne
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hs
        have e : (1 / 2 : ℝ) * (-π * R_A / Rs) + 1 / 2 * (-π * R_B / Rs) =
            (-π * R_A / Rs + -π * R_B / Rs) / 2 := by ring
        rw [e] at hs
        linarith
      rw [div_left_inj₀ hRs.ne'] at huv
      have : -π * (R_A - R_B) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    · rw [hequal Rs hRs hF hAB, hAB]
      field_simp
      ring
  · intro Rs hRs hF
    have hF' : exp (-π * R_A / Rs) + exp (-π * R_B / Rs) = 1 := hF
    set m := min R_A R_B with hm
    have hm0 : 0 < m := lt_min hA hB
    -- Each term is at most the term of the smaller resistance.
    have hbound : ∀ R : ℝ, m ≤ R → exp (-π * R / Rs) ≤ exp (-π * m / Rs) := by
      intro R hR
      rw [Real.exp_le_exp, hterm, hterm, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hπ.le) hRs.le
    have hAm := hbound R_A (min_le_left _ _)
    have hBm := hbound R_B (min_le_right _ _)
    have hhalf : exp (-log 2) ≤ exp (-π * m / Rs) := by
      rw [hexp_log]
      linarith
    have hlog_ge : π * m / Rs ≤ log 2 := by
      have := Real.exp_le_exp.1 hhalf
      rw [hterm] at this
      linarith
    rw [div_le_iff₀ hRs] at hlog_ge
    refine ⟨?_, fun heq ↦ ?_, fun hAB ↦ ?_⟩
    · rw [div_le_iff₀ hlog]
      linarith
    · -- At the lower bound both terms equal the term of the smaller resistance.
      have hval : exp (-π * m / Rs) = 1 / 2 := by
        have : π * m / Rs = log 2 := by
          rw [heq]
          field_simp
        rw [hterm, this, hexp_log]
      have hA' : exp (-π * R_A / Rs) = exp (-π * m / Rs) := by linarith
      have hB' : exp (-π * R_B / Rs) = exp (-π * m / Rs) := by linarith
      have hAeq := Real.exp_injective hA'
      have hBeq := Real.exp_injective hB'
      rw [div_left_inj₀ hRs.ne'] at hAeq hBeq
      have hA2 : R_A = m := by nlinarith
      have hB2 : R_B = m := by nlinarith
      rw [hA2, hB2]
    · rw [hequal Rs hRs hF hAB, hm, hAB, min_self]

end WantedExt.Physics
