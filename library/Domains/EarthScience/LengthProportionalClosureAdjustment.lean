/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.EarthScience.DifferentialLevelingRun
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic

import Mathlib.Tactic.Ring

/-!
# Closing a leveling run by distance

The correction at a point uses the length traveled so far, not the number of setups.
The profile includes turning points as well as benchmarks.
-/

namespace Domains.EarthScience

open Finset WantedExt.EarthScience

/-- Given a differential leveling run of `n ≥ 1` setups, return the adjusted elevations in
point order. The known elevations `H₀` and `Hstar` use one datum and coincide for a loop.
Rod readings and elevations share a unit; the nonnegative sight distances may use a different
common unit. Setup `i : Fin n` goes from `P i.castSucc` to `P i.succ` and has length
`ℓ i = sB i + sF i`. The total `L` must be positive, though individual lengths may vanish.

Let `H` be the observed elevations, `E = H (Fin.last n) - Hstar` and `D k` the sum of the
first `k.val` lengths, including travel through turning points. Point `k` receives the
correction `c k = -E * (D k / L)`. The adjusted profile starts at `H₀` and ends at `Hstar`.
Each increment is `b i - f i` less `E * ℓ i / L`; the increment corrections sum to `-E`.
A positive error gives nonpositive corrections and a negative one gives nonnegative
corrections. Zero error leaves the profile unchanged.

Weighting by setup count instead, `H k - E * (k.val / n)`, also closes the run and agrees
at every point for equal setup lengths. Using the opposite sign with distance weights gives
`Hstar + 2 * E` at the end.

Source: [U.S. Navy, *Engineering Aid 2*, NAVEDTRA 14071 (1994, ch. 7, pp. 7-5–7-6,
Fig. 7-4 and the BM 16 calculation)][navy1994engineeringaid2] for the distance fraction and
subtraction when the run closes high. The signed extension to every point is introduced
here; its checks and the comparison with setup weights are derived here. -/
@[expose] public noncomputable def lengthProportionalClosureAdjustment
    {Point : Type*} (n : ℕ) (hn : 1 ≤ n) (P : Fin (n + 1) → Point)
    (H₀ Hstar : ℝ) (hloop : P (Fin.last n) = P 0 → Hstar = H₀)
    (b f sB sF : Fin n → ℝ) (hsB : ∀ i, 0 ≤ sB i) (hsF : ∀ i, 0 ≤ sF i)
    (hpos : 0 < ∑ i, (sB i + sF i)) :
    let run := differential_leveling_run n hn P H₀ Hstar hloop b f sB sF hsB hsF
    let H := run.val.2.1
    let E := run.val.2.2.1
    let ℓ := run.val.2.2.2.1
    let L := run.val.2.2.2.2
    let D := fun k : Fin (n + 1) => ∑ i ∈ range k.val, if h : i < n then ℓ ⟨i, h⟩ else 0
    let c := fun k => -E * (D k / L)
    let byCount := fun k : Fin (n + 1) => H k - E * (k.val / (n : ℝ))
    {adj : Fin (n + 1) → ℝ //
      (∀ k, adj k = H k + c k) ∧
      adj 0 = H₀ ∧ adj (Fin.last n) = Hstar ∧
      (∀ i : Fin n, adj i.succ - adj i.castSucc = (b i - f i) - E * ℓ i / L) ∧
      (∑ i, -E * ℓ i / L) = -E ∧
      (0 < E → ∀ k, c k ≤ 0 ∧ adj k ≤ H k) ∧
      (E < 0 → ∀ k, 0 ≤ c k ∧ H k ≤ adj k) ∧
      (E = 0 → ∀ k, adj k = H k) ∧
      byCount (Fin.last n) = Hstar ∧
      (∀ d, (∀ i, ℓ i = d) → ∀ k, adj k = byCount k) ∧
      H (Fin.last n) + E * (D (Fin.last n) / L) = Hstar + 2 * E} := by
  intro run H E ℓ L D c byCount
  obtain ⟨h0, hstep, hE, hℓ, hL, -⟩ := run.property
  change H 0 = H₀ at h0
  change E = H (Fin.last n) - Hstar at hE
  change ∀ i, ℓ i = sB i + sF i at hℓ
  change L = ∑ i, ℓ i at hL
  have hLpos : 0 < L := by simpa only [hL, hℓ] using hpos
  have hlast : D (Fin.last n) = L := by rw [hL, sum_fin_eq_sum_range]; rfl
  have hfrac (k) : 0 ≤ D k / L := by
    apply div_nonneg _ hLpos.le
    refine sum_nonneg fun i hi => ?_
    rw [dite_eq_left ((mem_range.mp hi).trans_le (Nat.le_of_lt_succ k.isLt)), hℓ]
    exact add_nonneg (hsB _) (hsF _)
  refine ⟨fun k => H k + c k, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c, D, h0]
  · simp [c, hlast, hLpos.ne', hE]
  · intro i
    have hD : D i.succ = D i.castSucc + ℓ i := by
      simp [D, sum_range_succ, i.isLt]
    have hH : H i.succ = H i.castSucc + b i - f i :=
      (hstep i).2.trans (congrArg (· - f i) (hstep i).1)
    simp only [c, hD, hH]
    ring
  · rw [← sum_div, ← mul_sum, ← hL, mul_div_cancel_right₀ _ hLpos.ne']
  · intro h k
    have hc : c k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le) (hfrac k)
    exact ⟨hc, add_le_of_nonpos_right hc⟩
  · intro h k
    have hc : 0 ≤ c k := mul_nonneg (neg_nonneg.mpr h.le) (hfrac k)
    exact ⟨hc, le_add_of_nonneg_right hc⟩
  · intro h k
    simp [c, h]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp [byCount, hn', hE]
  · intro d hd k
    have hLd : L = n * d := by simp [hL, hd]
    have hd0 : d ≠ 0 := fun h => hLpos.ne' (by rw [hLd, h, mul_zero])
    have hD : D k = k.val * d := by
      calc
        _ = ∑ _i ∈ range k.val, d := by
          refine sum_congr rfl fun i hi => ?_
          rw [dite_eq_left ((mem_range.mp hi).trans_le (Nat.le_of_lt_succ k.isLt)), hd]
        _ = _ := by simp
    simp only [c, byCount, hD, hLd, mul_div_mul_right _ _ hd0, neg_mul, sub_eq_add_neg]
  · rw [hlast, div_self hLpos.ne', hE]
    ring

end Domains.EarthScience
