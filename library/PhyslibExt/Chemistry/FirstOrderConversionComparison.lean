/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.Kinetics.RateLaws
public import PhyslibExt.Engineering.Process.CSTR
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed
import PhyslibExt.Chemistry.PlugFlow


/-!
# First-order conversion: plug flow versus a stirred tank

For an irreversible first-order reaction in a constant-density liquid, the plug-flow
outlet is the batch endpoint `Chemistry.Kinetics.firstOrderSol`, so its conversion is
`1 - exp (-k * τ)` against the stirred tank's `k * τ / (1 + k * τ)` at the same residence
time `τ = V_R / Q_f`. The former dominates the latter for every nonnegative Damköhler
number, with equality exactly at zero.

## i. Overview

The volume-coordinate profile converts to residence-time coordinates by
`Chemistry.PlugFlow.batch_in_residence_time` and agrees with the batch solution by
Lipschitz uniqueness on the interval; the Damköhler inequality with its equality case
follows from `x + 1 ≤ exp x`. These are private proof steps: the outlet identity, the
Damköhler bound, and the restriction of a derivative within `Set.Icc a b` to `Set.Ici t`.

## ii. Key results

- `Chemistry.FirstOrderConversionComparisonWanted.firstOrder_conversion_comparison`: the
  outlet identity, both conversion formulas, the Damköhler inequality with its equality
  case, and the resulting weak, if-and-only-if and strict comparisons.

## iii. References

- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd edition, seventh printing (November 2026), §4.7, pp. 156–159, especially Example 4.8,
  p. 159. https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/.
-/

@[expose] public section

namespace Chemistry.FirstOrderConversionComparisonWanted

/-- A derivative within `Set.Icc a b` restricts to the right half-line `Set.Ici t` at any
`t ∈ Set.Ico a b`, since the interval is a right neighborhood there. -/
private lemma hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {d a b t : ℝ}
    (h : HasDerivWithinAt f d (Set.Icc a b) t) (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt f d (Set.Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- For every nonnegative Damköhler number `d`, `d / (1 + d) ≤ 1 - exp (-d)`, with equality
exactly at `d = 0`: both claims clear denominators to `(1 + d) * exp (-d) ≤ 1`, which is
`d + 1 ≤ exp d`, strict for `d ≠ 0`. -/
private lemma damkohler_conversion_le (d : ℝ) (hd : 0 ≤ d) :
    d / (1 + d) ≤ 1 - Real.exp (-d) ∧
      (1 - Real.exp (-d) = d / (1 + d) ↔ d = 0) := by
  have hd1 : (0:ℝ) < 1 + d := by linarith
  have hd1ne : (1:ℝ) + d ≠ 0 := ne_of_gt hd1
  have hmul_le : (1 + d) * Real.exp (-d) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp d) (Real.exp_pos (-d)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    calc (1 + d) * Real.exp (-d) = (d + 1) * Real.exp (-d) := by ring
      _ ≤ 1 := h
  have hle : d / (1 + d) ≤ 1 - Real.exp (-d) := by
    rw [div_le_iff₀ hd1]
    have hexpand : (1 - Real.exp (-d)) * (1 + d) = (1 + d) - (1 + d) * Real.exp (-d) := by ring
    rw [hexpand]
    linarith [hmul_le]
  have hiff : 1 - Real.exp (-d) = d / (1 + d) ↔ d = 0 := by
    constructor
    · intro heq
      have hmul : (1 - Real.exp (-d)) * (1 + d) = d := by
        rw [heq]
        field_simp
      have hprod : (1 + d) * Real.exp (-d) = 1 := by linarith [hmul]
      have hexp_eq : Real.exp d = d + 1 := by
        have hed : Real.exp d ≠ 0 := Real.exp_ne_zero _
        rw [Real.exp_neg] at hprod
        field_simp at hprod
        linarith
      by_contra hd0
      have hlt := Real.add_one_lt_exp (x := d) hd0
      linarith
    · intro hd0
      subst hd0
      simp
  exact ⟨hle, hiff⟩

/-- The plug-flow outlet is the batch endpoint: under the volume-coordinate balance `hc`
with production law `fun a ↦ -k * a` and feed condition `hc0`, `c V_R` equals
`Chemistry.Kinetics.firstOrderSol c_Af k (V_R / Q_f)`. The profile in residence-time
coordinates satisfies the batch balance by `Chemistry.PlugFlow.batch_in_residence_time`,
hence agrees with the batch solution by Lipschitz uniqueness on the interval. -/
private lemma outlet_eq_firstOrderSol
    (k c_Af V_R Q_f : ℝ) (hk : 0 ≤ k)
    (hV : 0 < V_R) (hQ : 0 < Q_f) (c : ℝ → ℝ) (hc0 : c 0 = c_Af)
    (hc : ∀ v ∈ Set.Icc 0 V_R,
      HasDerivWithinAt c (Q_f⁻¹ • (-k * c v)) (Set.Icc 0 V_R) v) :
    c V_R = Chemistry.Kinetics.firstOrderSol c_Af k (V_R / Q_f) := by
  obtain ⟨hiff, hmem, -, -⟩ :=
    Chemistry.PlugFlow.batch_in_residence_time hQ hV.le (fun a : ℝ ↦ -k * a) c_Af
  obtain ⟨hC0, hC⟩ := (hiff c).mp ⟨hc0, hc⟩
  have hL : ∀ t ∈ Set.Ico (0:ℝ) (V_R / Q_f),
      LipschitzOnWith ⟨k, hk⟩ ((fun _ : ℝ => fun x : ℝ => -k * x) t)
        ((fun _ : ℝ => Set.univ) t) := by
    intro t _
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simp only []
    rw [Real.dist_eq, Real.dist_eq]
    have heq : (-k * x) - (-k * y) = -k * (x - y) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg hk]
    exact le_rfl
  have hf : ContinuousOn (fun τ ↦ c (Q_f * τ)) (Set.Icc 0 (V_R / Q_f)) := by
    intro t ht
    exact (hC t ht).continuousWithinAt
  have hf' : ∀ t ∈ Set.Ico (0:ℝ) (V_R / Q_f),
      HasDerivWithinAt (fun τ ↦ c (Q_f * τ))
        (((fun _ : ℝ => fun x : ℝ => -k * x) t) ((fun τ ↦ c (Q_f * τ)) t))
        (Set.Ici t) t := by
    intro t ht
    exact hasDerivWithinAt_Ici_of_Icc (hC t (Set.Ico_subset_Icc_self ht)) ht
  have hg : ContinuousOn (Chemistry.Kinetics.firstOrderSol c_Af k)
      (Set.Icc 0 (V_R / Q_f)) := by
    intro t _
    exact (Chemistry.Kinetics.hasDerivAt_firstOrderSol c_Af k t).continuousAt.continuousWithinAt
  have hg' : ∀ t ∈ Set.Ico (0:ℝ) (V_R / Q_f),
      HasDerivWithinAt (Chemistry.Kinetics.firstOrderSol c_Af k)
        (((fun _ : ℝ => fun x : ℝ => -k * x) t)
          (Chemistry.Kinetics.firstOrderSol c_Af k t))
        (Set.Ici t) t := by
    intro t _
    exact (Chemistry.Kinetics.hasDerivAt_firstOrderSol c_Af k t).hasDerivWithinAt
  have ha : (fun τ ↦ c (Q_f * τ)) 0 =
      Chemistry.Kinetics.firstOrderSol c_Af k 0 :=
    hC0.trans (Chemistry.Kinetics.firstOrderSol_zero c_Af k).symm
  have hEq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ : ℝ => fun x : ℝ => -k * x) (s := fun _ : ℝ => Set.univ)
    (K := ⟨k, hk⟩) (f := fun τ ↦ c (Q_f * τ))
    (g := Chemistry.Kinetics.firstOrderSol c_Af k) (a := 0) (b := V_R / Q_f)
    hL hf hf' (fun t _ ↦ Set.mem_univ _) hg hg' (fun t _ ↦ Set.mem_univ _) ha
  have hEqPt : c (Q_f * (V_R / Q_f)) =
      Chemistry.Kinetics.firstOrderSol c_Af k (V_R / Q_f) := hEq hmem.1
  have hout : c (Q_f * (V_R / Q_f)) = c V_R := hmem.2 c
  rw [hout] at hEqPt
  exact hEqPt

/-- **First-order conversion: plug flow versus a stirred tank.** For an irreversible
first-order reaction in a constant-density liquid, let the rate constant be nonnegative,
the feed concentration, reactor volume and constant volumetric flow be positive, and
`τ = V_R / Q_f` be the common residence time. The hypothesis `hc` is the volume-coordinate
plug-flow balance from `Chemistry.PlugFlow.batch_in_residence_time`, with production law
`fun a ↦ -k * a`. The outlet is the endpoint of `Chemistry.Kinetics.firstOrderSol`, the
batch solution characterized by `Chemistry.Kinetics.firstOrderSol_unique`.

With conversion defined as `1 - c_A / c_Af` and the stirred-tank concentration given by
`Engineering.Process.CSTR.steady`, the conversions are `1 - exp (-k * τ)` and
`k * τ / (1 + k * τ)`. For every nonnegative Damköhler number, the former expression is
at least the latter, with equality exactly at zero. Thus plug flow has at least the
stirred tank's conversion at the same residence time, strictly more when `k * τ > 0`.

Source: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, seventh printing (November 2026), §4.7, pp. 156–159, especially Example 4.8,
p. 159. https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/. -/
public theorem firstOrder_conversion_comparison
    (k c_Af V_R Q_f : ℝ) (hk : 0 ≤ k) (hfeed : 0 < c_Af)
    (hV : 0 < V_R) (hQ : 0 < Q_f) (c : ℝ → ℝ) (hc0 : c 0 = c_Af)
    (hc : ∀ v ∈ Set.Icc 0 V_R,
      HasDerivWithinAt c (Q_f⁻¹ • (-k * c v)) (Set.Icc 0 V_R) v) :
    let τ := V_R / Q_f
    let Da := k * τ
    let xPFR := 1 - c V_R / c_Af
    let xCSTR := 1 - Engineering.Process.CSTR.steady V_R Q_f k c_Af / c_Af
    c V_R = Chemistry.Kinetics.firstOrderSol c_Af k τ ∧
    xPFR = 1 - Real.exp (-Da) ∧
    xCSTR = Da / (1 + Da) ∧
    (∀ d : ℝ, 0 ≤ d →
      d / (1 + d) ≤ 1 - Real.exp (-d) ∧
      (1 - Real.exp (-d) = d / (1 + d) ↔ d = 0)) ∧
    xCSTR ≤ xPFR ∧
    (xPFR = xCSTR ↔ Da = 0) ∧
    (0 < Da → xCSTR < xPFR) := by
  intro τ Da xPFR xCSTR
  have hQf : Q_f ≠ 0 := ne_of_gt hQ
  have hAf : c_Af ≠ 0 := ne_of_gt hfeed
  have hτpos : 0 < τ := div_pos hV hQ
  have hDa0 : 0 ≤ Da := mul_nonneg hk hτpos.le
  have hsol : c V_R = Chemistry.Kinetics.firstOrderSol c_Af k τ :=
    outlet_eq_firstOrderSol k c_Af V_R Q_f hk hV hQ c hc0 hc
  have hP : xPFR = 1 - Real.exp (-Da) := by
    change 1 - c V_R / c_Af = 1 - Real.exp (-(k * (V_R / Q_f)))
    have hdiv : c V_R / c_Af = Real.exp (-(k * (V_R / Q_f))) := by
      rw [hsol]
      change c_Af * Real.exp (-k * (V_R / Q_f)) / c_Af = Real.exp (-(k * (V_R / Q_f)))
      rw [mul_div_cancel_left₀ _ hAf, neg_mul]
    rw [hdiv]
  have hC : xCSTR = Da / (1 + Da) := by
    change 1 - Engineering.Process.CSTR.steady V_R Q_f k c_Af / c_Af =
      (k * (V_R / Q_f)) / (1 + k * (V_R / Q_f))
    have hQkV : Q_f + k * V_R ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le hQ (le_add_of_nonneg_right (mul_nonneg hk hV.le)))
    have hD1 : (1:ℝ) + k * (V_R / Q_f) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one
        (le_add_of_nonneg_right (mul_nonneg hk (div_pos hV hQ).le)))
    change 1 - (Q_f * c_Af / (Q_f + k * V_R)) / c_Af =
      (k * (V_R / Q_f)) / (1 + k * (V_R / Q_f))
    field_simp
    ring
  obtain ⟨hle, heq⟩ := damkohler_conversion_le Da hDa0
  refine ⟨hsol, hP, hC, damkohler_conversion_le, ?_, ?_, ?_⟩
  · rw [hC, hP]
    exact hle
  · rw [hP, hC]
    exact heq
  · intro hpos
    rw [hC, hP]
    exact lt_of_le_of_ne hle (fun h => hpos.ne' (heq.mp h.symm))

end Chemistry.FirstOrderConversionComparisonWanted
