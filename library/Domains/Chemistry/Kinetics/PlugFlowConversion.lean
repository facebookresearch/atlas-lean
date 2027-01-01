/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.PlugFlow
public import PhyslibExt.Engineering.Process.CSTR
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PhyslibExt.Chemistry.Kinetics.RateLaws
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First-order conversion at equal residence time

For the irreversible first-order reaction `A → B` in a constant-density liquid, assume positive
reactor volumes, constant positive volumetric flows and a positive common feed concentration,
a nonnegative rate constant, and a plug-flow profile that satisfies the steady balance on its
closed volume interval with the given feed. If the volume-to-flow ratios are equal, plug flow
achieves at least the steady stirred-tank conversion, with equality exactly at zero rate constant.
The ordering belongs to first-order kinetics: for the order `-1` rate `k / c` at feed `1` and
`k τ = 1 / 4`, the stirred tank converts more.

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

/-- **First-order conversion: plug flow beats a stirred tank of the same residence time.**
The whole planned page in one statement, in three parts.

1. For every Damköhler number `Da ≥ 0`, `Da / (1 + Da) ≤ 1 - exp (-Da)`, with equality if and
   only if `Da = 0`.
2. For irreversible first-order `A → B` in a constant-density liquid, with positive volumes `V_R`,
   `V_T`, positive constant flows `Q`, `Q_T`, equal residence times `τ = V_R / Q = V_T / Q_T`,
   rate constant `k ≥ 0`, positive feed `cAf`, a plug-flow profile `c` solving the
   volume-coordinate balance from `cAf` (as in `first_order_conversion_comparison`) and the steady
   stirred-tank concentration `CSTR.steady`, the conversions `x = 1 - c_A / cAf` are
   `xPFR = 1 - exp (-k τ)` and `xCSTR = k τ / (1 + k τ)`, with `xCSTR ≤ xPFR` and equality if and
   only if `k τ = 0`.
3. The ordering is a property of the kinetics. Take the order `-1` rate `r(c) = k / c`, feed
   `1` and `k τ = 1 / 4`, with concentrations positive (the domain on which `k / c` is the rate).
   The plug-flow balance `dc/ds = -k / c` on `[0, τ]` with `c 0 = 1` has a positive solution,
   and every positive solution has outlet `c τ = 1 / √2`. The stirred-tank balance
   `1 - c = τ k / c` holds at `c = 1 / 2` and at no other positive `c`. So the stirred tank
   converts more: `1 - 1 / √2 < 1 - 1 / 2`.

Reference (as cited by the page, not read for this statement): James B. Rawlings and John G.
Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*, 2nd ed., paperback, seventh printing
(November 2026), §4.7, pp. 156–159, Figures 4.24–4.25 and Example 4.8 (p. 159).
<https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/> -/
theorem first_order_conversion_ordering_and_order_neg_one_reversal :
    (∀ Da : ℝ, 0 ≤ Da →
      Da / (1 + Da) ≤ 1 - Real.exp (-Da) ∧ (1 - Real.exp (-Da) = Da / (1 + Da) ↔ Da = 0)) ∧
    (∀ (V_R Q V_T Q_T k cAf : ℝ) (c : ℝ → ℝ),
      0 < V_R → 0 < Q → 0 < V_T → 0 < Q_T → V_T / Q_T = V_R / Q → 0 ≤ k → 0 < cAf →
      c 0 = cAf →
      (∀ v ∈ Icc 0 V_R, HasDerivWithinAt c (Q⁻¹ • (-k * c v)) (Icc 0 V_R) v) →
      1 - c V_R / cAf = 1 - Real.exp (-(k * (V_R / Q))) ∧
      1 - CSTR.steady V_T Q_T k cAf / cAf = k * (V_R / Q) / (1 + k * (V_R / Q)) ∧
      1 - CSTR.steady V_T Q_T k cAf / cAf ≤ 1 - c V_R / cAf ∧
      (1 - c V_R / cAf = 1 - CSTR.steady V_T Q_T k cAf / cAf ↔ k * (V_R / Q) = 0)) ∧
    (∀ k τ : ℝ, 0 < τ → k * τ = 1 / 4 →
      (∃ c : ℝ → ℝ, c 0 = 1 ∧ (∀ s ∈ Icc 0 τ, 0 < c s) ∧
        ∀ s ∈ Icc 0 τ, HasDerivWithinAt c (-(k / c s)) (Icc 0 τ) s) ∧
      (∀ c : ℝ → ℝ, c 0 = 1 → (∀ s ∈ Icc 0 τ, 0 < c s) →
        (∀ s ∈ Icc 0 τ, HasDerivWithinAt c (-(k / c s)) (Icc 0 τ) s) →
        c τ = 1 / Real.sqrt 2) ∧
      (1 - (1 / 2 : ℝ) = τ * (k / (1 / 2)) ∧
        ∀ c : ℝ, 0 < c → 1 - c = τ * (k / c) → c = 1 / 2) ∧
      1 - 1 / Real.sqrt 2 < 1 - (1 / 2 : ℝ)) := by
  refine ⟨fun Da hDa ↦ ?_, fun V_R Q V_T Q_T k cAf c hV hQ hV_T hQ_T hτeq hk hc h0 hd ↦ ?_,
    fun k τ hτ hkτ ↦ ?_⟩
  · have hden : 0 < 1 + Da := by linarith
    have hcomp : Da / (1 + Da) = 1 - 1 / (1 + Da) := by
      field_simp
      ring
    have hle : Da / (1 + Da) ≤ 1 - Real.exp (-Da) := by
      rw [hcomp, Real.exp_neg, ← one_div]
      exact sub_le_sub_left (one_div_le_one_div_of_le hden (by
        rw [add_comm]
        exact Real.add_one_le_exp Da)) 1
    refine ⟨hle, ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩⟩
    by_contra hne
    have hlt : Da / (1 + Da) < 1 - Real.exp (-Da) := by
      rw [hcomp, Real.exp_neg, ← one_div]
      exact sub_lt_sub_left (one_div_lt_one_div_of_lt hden (by
        rw [add_comm]
        exact Real.add_one_lt_exp hne)) 1
    exact hlt.ne' h
  · obtain ⟨h1, h2, h3, h4⟩ :=
      first_order_conversion_comparison hV hQ hV_T hQ_T hτeq hk hc h0 hd
    refine ⟨h1, h2, h3, h4.trans ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩⟩
    exact (mul_eq_zero.mp h).resolve_right (div_pos hV hQ).ne'
  · have hk : 0 < k := by
      by_contra hk
      nlinarith
    refine ⟨?_, ?_, ⟨?_, fun c hc hbal ↦ ?_⟩, ?_⟩
    · refine ⟨fun s ↦ Real.sqrt (1 - 2 * k * s), by simp, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · exact Real.sqrt_pos.2 (by nlinarith [hs.2])
      · have hpos : 0 < 1 - 2 * k * s := by nlinarith [hs.2]
        have hd := (((hasDerivAt_id' s).const_mul (2 * k)).const_sub 1).sqrt hpos.ne'
        apply hd.hasDerivWithinAt.congr_deriv
        have hsq : 0 < Real.sqrt (1 - 2 * k * s) := Real.sqrt_pos.2 hpos
        field_simp
    · intro c h0 hpos hd
      -- `c ^ 2 + 2 k s` has zero right derivative on `[0, τ)`, so it keeps its value `1`.
      let g : ℝ → ℝ := fun s ↦ c s * c s + 2 * k * s
      have hcont : ContinuousOn g (Icc 0 τ) := by
        intro s hs
        have hcs := (hd s hs).continuousWithinAt
        exact (hcs.mul hcs).add (continuousWithinAt_const.mul continuousWithinAt_id)
      have hder : ∀ x ∈ Ico 0 τ, HasDerivWithinAt g 0 (Ici x) x := by
        intro x hx
        have hxI : x ∈ Icc 0 τ := Ico_subset_Icc_self hx
        have hcx : HasDerivWithinAt c (-(k / c x)) (Icc x τ) x :=
          (hd x hxI).mono (Icc_subset_Icc_left hx.1)
        have hgx : HasDerivWithinAt g
            (-(k / c x) * c x + c x * -(k / c x) + 2 * k * 1) (Icc x τ) x :=
          (hcx.mul hcx).add ((hasDerivWithinAt_id x _).const_mul (2 * k))
        have hzero : -(k / c x) * c x + c x * -(k / c x) + 2 * k * 1 = 0 := by
          field_simp [(hpos x hxI).ne']
          ring
        rw [hzero] at hgx
        exact hgx.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hx.2)
      have hconst := constant_of_has_deriv_right_zero hcont hder τ ⟨hτ.le, le_rfl⟩
      have hsq : c τ * c τ = 1 / 2 := by
        simp only [g, h0] at hconst
        linarith
      have hcτ : 0 < c τ := hpos τ ⟨hτ.le, le_rfl⟩
      have hs : c τ = Real.sqrt (1 / 2) := by
        rw [← hsq, Real.sqrt_mul_self hcτ.le]
      rw [hs, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    · field_simp
      linarith
    · have h2 : c * c - c + τ * k = 0 := by
        field_simp at hbal
        nlinarith [hbal]
      nlinarith [sq_nonneg (2 * c - 1)]
    · apply sub_lt_sub_left
      rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end Chemistry.PlugFlow
