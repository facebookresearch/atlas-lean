/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.PlugFlow
public import PhyslibExt.Engineering.Process.CSTR

import PhyslibExt.Chemistry.Kinetics.RateLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# First-order conversion at equal residence time

For the irreversible first-order reaction `A → B` in a constant-density liquid, assume positive
reactor volumes, constant positive volumetric flows and a positive common feed concentration,
a nonnegative rate constant, and a plug-flow profile that satisfies the steady balance on its
closed volume interval with the given feed. If the volume-to-flow ratios are equal, plug flow
achieves at least the steady stirred-tank conversion, with equality exactly at zero rate constant.

## References

- James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd ed., paperback, seventh printing, Nob Hill Publishing (November 2026), §4.7,
  Example 4.8 (p. 159), the two first-order conversions without separation.
  <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/>
-/

public section

namespace Chemistry.PlugFlow

open Set
open Chemistry.Kinetics
open Engineering.Process

-- Extend the batch trajectory past both ends by first-order solutions so that the
-- half-line uniqueness theorem applies without assuming two-sided derivatives at the ends.
private lemma batch_outlet_eq {τ k feed : ℝ} (hτ : 0 ≤ τ) {C : ℝ → ℝ}
    (h0 : C 0 = feed) (hC : ∀ t ∈ Icc 0 τ, HasDerivWithinAt C (-k * C t) (Icc 0 τ) t) :
    C τ = feed * Real.exp (-(k * τ)) := by
  let g (t : ℝ) := if t < 0 then firstOrderSol feed k t else
    if τ < t then firstOrderSol (C τ) k (t - τ) else C t
  have hleft : EqOn g (firstOrderSol feed k) (Iic 0) := by
    intro t ht
    rcases lt_or_eq_of_le ht with h | rfl
    · simp [g, h]
    · simp [g, hτ.not_gt, h0, firstOrderSol_zero]
  have hmid : EqOn g C (Icc 0 τ) := by
    intro t ht
    simp [g, ht.1.not_gt, ht.2.not_gt]
  have hright : EqOn g (fun t ↦ firstOrderSol (C τ) k (t - τ)) (Ici τ) := by
    intro t ht
    have ht0 := hτ.trans ht
    rcases lt_or_eq_of_le ht with h | rfl
    · simp [g, ht0.not_gt, h]
    · simp [g, hτ.not_gt, firstOrderSol_zero]
  have hcover : Iic (0 : ℝ) ∪ Icc 0 τ ∪ Ici τ = univ := by
    ext t
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases ht : t ≤ 0
    · exact Or.inl (Or.inl ht)
    by_cases htτ : t ≤ τ
    · exact Or.inl (Or.inr ⟨le_of_not_ge ht, htτ⟩)
    · exact Or.inr (le_of_not_ge htτ)
  have hg (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (-k * g t) t := by
    have hl : HasDerivWithinAt g (-k * g t) (Iic 0) t := by
      by_cases hm : t ∈ Iic (0 : ℝ)
      · rw [hleft hm]
        exact (hasDerivAt_firstOrderSol feed k t).hasDerivWithinAt.congr_of_mem hleft hm
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Iic.closure_eq])
    have hm : HasDerivWithinAt g (-k * g t) (Icc 0 τ) t := by
      by_cases htτ : t ≤ τ
      · rw [hmid ⟨ht, htτ⟩]
        exact (hC t ⟨ht, htτ⟩).congr_of_mem hmid ⟨ht, htτ⟩
      · exact HasFDerivWithinAt.of_notMem_closure (by
          simpa only [isClosed_Icc.closure_eq, mem_Icc, ht, true_and] using htτ)
    have hr : HasDerivWithinAt g (-k * g t) (Ici τ) t := by
      by_cases htτ : t ∈ Ici τ
      · rw [hright htτ]
        have hd := (hasDerivAt_firstOrderSol (C τ) k (t - τ)).scomp t
          ((hasDerivAt_id' t).sub_const τ)
        simp only [one_smul] at hd
        exact hd.hasDerivWithinAt.congr_of_mem hright htτ
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Ici.closure_eq])
    have hu := (hl.union hm).union hr
    rw [hcover] at hu
    exact hu.hasDerivAt Filter.univ_mem
  have hg0 : g 0 = feed := (hmid ⟨le_rfl, hτ⟩).trans h0
  have hout := (hmid ⟨hτ, le_rfl⟩).symm.trans (firstOrderSol_unique feed k g hg hg0 τ hτ)
  rwa [firstOrderSol_rateGroup, rateGroup_one] at hout

-- Recover the steady concentration from the stationary trajectory through the public CSTR API.
private lemma steady_eq {V Q k feed : ℝ} (hV : 0 < V) (hQ : 0 < Q) (hk : 0 ≤ k) :
    CSTR.steady V Q k feed = Q * feed / (Q + k * V) := by
  let s := CSTR.steady V Q k feed
  have hs : CSTR.solution V Q k feed s 1 = s := by
    apply sub_eq_zero.mp ∘ abs_eq_zero.mp
    simpa only [s, sub_self, abs_zero, zero_mul] using CSTR.abs_sub_steady_eq V Q k feed s 1
  rw [CSTR.solution_eq] at hs
  have he : Real.exp (-(Q / V + k) * 1) < 1 :=
    Real.exp_lt_one_iff.mpr (by
      simpa only [mul_one, neg_lt_zero] using add_pos_of_pos_of_nonneg (div_pos hQ hV) hk)
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (s - Q * feed / (Q + k * V)) *
      (1 - Real.exp (-(Q / V + k) * 1)) = 0 by linear_combination -hs)).resolve_right
    (sub_ne_zero.mpr he.ne')

/-- **First-order conversion in a plug-flow reactor versus a stirred tank.** For irreversible
`A → B` in a constant-density liquid, assume the respective volumes `V_R`, `V_T` and constant
volumetric flows `Q`, `Q_T` are positive, the common feed concentration `cAf` is positive, and the
first-order rate constant `k` is nonnegative. Assume `c 0 = cAf` and `c` has derivative
`Q⁻¹ • (-k * c v)` with respect to volume `v` within `[0, V_R]`, including one-sided derivatives
at both endpoints. At equal residence times `τ = V_R / Q = V_T / Q_T`, set `Da = k * τ`,
`xPFR = 1 - c V_R / cAf` and `xCSTR = 1 - CSTR.steady V_T Q_T k cAf / cAf`. Then
`xPFR = 1 - exp (-Da)` and `xCSTR = Da / (1 + Da)`, with `xCSTR ≤ xPFR` and equality if and
only if `k = 0` (equivalently `Da = 0`, since `τ > 0`). The positive denominators exclude
division by zero.

Source: James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd ed., paperback, seventh printing (November 2026), §4.7, Example 4.8 (p. 159). -/
theorem first_order_conversion_comparison {V_R Q V_T Q_T k cAf : ℝ} {c : ℝ → ℝ}
    (hV : 0 < V_R) (hQ : 0 < Q) (hV_T : 0 < V_T) (hQ_T : 0 < Q_T)
    (hτeq : V_T / Q_T = V_R / Q) (hk : 0 ≤ k) (hc : 0 < cAf) (h0 : c 0 = cAf)
    (hd : ∀ v ∈ Icc 0 V_R, HasDerivWithinAt c (Q⁻¹ • (-k * c v)) (Icc 0 V_R) v) :
    let τ := V_R / Q
    let Da := k * τ
    let xPFR := 1 - c V_R / cAf
    let xCSTR := 1 - CSTR.steady V_T Q_T k cAf / cAf
    xPFR = 1 - Real.exp (-Da) ∧ xCSTR = Da / (1 + Da) ∧
      xCSTR ≤ xPFR ∧ (xPFR = xCSTR ↔ k = 0) := by
  intro τ Da xPFR xCSTR
  have hτ : 0 < τ := div_pos hV hQ
  have hDa : 0 ≤ Da := mul_nonneg hk hτ.le
  have hden : 0 < 1 + Da := add_pos_of_pos_of_nonneg one_pos hDa
  obtain ⟨hbatch, ⟨_, hout⟩, _, _⟩ :=
    batch_in_residence_time hQ hV.le (fun a : ℝ ↦ -k * a) cAf
  obtain ⟨hb0, hbd⟩ := (hbatch c).mp ⟨h0, hd⟩
  have hpfr : xPFR = 1 - Real.exp (-Da) := by
    dsimp only [xPFR]
    rw [← hout c, batch_outlet_eq hτ.le hb0 hbd, mul_comm cAf, mul_div_cancel_right₀ _ hc.ne']
  have hcstr : xCSTR = Da / (1 + Da) := by
    dsimp only [xCSTR, Da, τ]
    rw [steady_eq hV_T hQ_T hk, ← hτeq]
    have hQkV : 0 < Q_T + k * V_T := add_pos_of_pos_of_nonneg hQ_T (mul_nonneg hk hV_T.le)
    have hden_T : 0 < 1 + k * (V_T / Q_T) := by rw [hτeq]; exact hden
    field_simp [hc.ne', hQ_T.ne', hQkV.ne', hden_T.ne']
    ring
  have hcomplement : Da / (1 + Da) = 1 - 1 / (1 + Da) := by
    field_simp [hden.ne']
    ring
  refine ⟨hpfr, hcstr, ?_, ?_⟩
  · rw [hcstr, hpfr, hcomplement, Real.exp_neg, ← one_div]
    exact sub_le_sub_left (one_div_le_one_div_of_le hden (by
      rw [add_comm]
      exact Real.add_one_le_exp Da)) 1
  · by_cases hk0 : k = 0
    · simp [hpfr, hcstr, Da, hk0]
    · have hlt : xCSTR < xPFR := by
        rw [hcstr, hpfr, hcomplement, Real.exp_neg, ← one_div]
        exact sub_lt_sub_left (one_div_lt_one_div_of_lt hden (by
          rw [add_comm]
          exact Real.add_one_lt_exp (mul_ne_zero hk0 hτ.ne'))) 1
      exact iff_of_false hlt.ne' hk0

end Chemistry.PlugFlow
