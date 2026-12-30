/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ThermalBalances.HeatCascade
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Temperature intervals from sensible heat streams

Finitely many sensible hot and cold streams induce shifted-temperature intervals: merged
shifted endpoints sorted in descending order give positive-width intervals, each stream's
sensible duty sums width times its capacity rate over its active intervals, and these widths
and active capacity rates supply a heat cascade whose hot and cold utility targets apply.

## References

- Dr. B. Mohanty, *Process Integration*, NPTEL course 103107094, Module 4, Lecture 13,
  *Problem Table Algorithm – 2nd Part*, shifted-temperature intervals and hot and cold utility
  targets.
  <https://archive.nptel.ac.in/content/storage2/courses/103107094/module4/lecture4/lecture4.pdf>
-/

open scoped BigOperators

namespace Domains.Physics

open Chemistry.HeatIntegration

-- A stream duty telescopes over its active shifted-temperature intervals.
open Classical in
private theorem duty_eq_sum (levels : List ℝ) (hgt : levels.SortedGT)
    (a b C : ℝ) (hab : a < b) (ha : a ∈ levels) (hb : b ∈ levels) :
    C * (b - a) = ∑ i ∈ Finset.univ.filter
        (fun i : Fin (levels.length - 1) =>
          a ≤ levels.getD (i.val + 1) 0 ∧ levels.getD i.val 0 ≤ b),
      (levels.getD i.val 0 - levels.getD (i.val + 1) 0) * C := by
  obtain ⟨qa, hqa⟩ := List.mem_iff_get.mp ha
  obtain ⟨qb, hqb⟩ := List.mem_iff_get.mp hb
  have hlt : qb.val < qa.val := by
    rw [← hqa, ← hqb, List.get_eq_getElem, List.get_eq_getElem] at hab
    exact hgt.getElem_lt_getElem_iff.mp hab
  let active (i : ℕ) := a ≤ levels.getD (i + 1) 0 ∧ levels.getD i 0 ≤ b
  have hactive : (Finset.range (levels.length - 1)).filter active = Finset.Ico qb.val qa.val := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    by_cases hi : i < levels.length - 1
    · have hi0 : i < levels.length := by omega
      have hi1 : i + 1 < levels.length := by omega
      unfold active
      rw [and_iff_right hi, ← hqa, ← hqb, List.get_eq_getElem, List.get_eq_getElem,
        List.getD_eq_getElem levels 0 hi0, List.getD_eq_getElem levels 0 hi1,
        hgt.getElem_le_getElem_iff, hgt.getElem_le_getElem_iff]
      exact and_comm
    · omega
  rw [mul_comm C, ← Finset.sum_mul, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i =>
      if active i then levels.getD i 0 - levels.getD (i + 1) 0 else 0),
    ← Finset.sum_filter, hactive]
  apply congrArg (· * C)
  simpa only [neg_sub_neg, List.getD_eq_get, hqa, hqb] using
    (Finset.sum_Ico_sub (fun i => -levels.getD i 0) hlt.le).symm

open Classical in
/-- Finitely many sensible hot and cold streams have positive constant capacity-flow rates,
hot supply above target, and cold target above supply. Temperatures use one common scale and
capacity-flow rates use compatible units. For a positive minimum approach `ΔTmin`, shift both
hot endpoints down and both cold endpoints up by `ΔTmin / 2`. Collect exactly these shifted
endpoints in a finite set, merging repetitions, and sort them in descending order. Consecutive
levels give positive-width intervals; a stream is active when the entire interval lies in its
shifted temperature range. Its original sensible duty is the sum of width times its capacity
rate over all its active intervals.

These widths and sums of active hot and cold capacity rates supply `HeatCascade`, with interval
surplus equal to width times hot minus cold capacity rate. Its `minimumHotUtility` is the least
nonnegative input keeping every boundary residual nonnegative, as in
`HeatCascade.isLeast_feasible_hot_utility`; its `coldUtility` is the nonnegative bottom residual
at that input. This model includes neither latent heat nor losses. Cascade feasibility does
not assert existence of a synthesized exchanger network.

Either stream family may be empty. If both are empty, there are no levels or intervals and the
existing empty cascade applies. The default in `getD` is never used for an interval endpoint.

Mohanty assumes `0 < ΔTmin`; the shifted-interval construction and energy-balance identities for
any real `ΔTmin` are derived here.

Source: Dr. B. Mohanty, *Process Integration*, NPTEL course 103107094, Module 4, Lecture 13,
*Problem Table Algorithm – 2nd Part*, shifted-temperature intervals and hot and cold utility
targets.
<https://archive.nptel.ac.in/content/storage2/courses/103107094/module4/lecture4/lecture4.pdf> -/
public theorem heatStreams_temperatureIntervals
    (h c : ℕ) (hotSupply hotTarget hotCapacity : Fin h → ℝ)
    (coldSupply coldTarget coldCapacity : Fin c → ℝ) (ΔTmin : ℝ)
    (hHotTemperatures : ∀ j, hotTarget j < hotSupply j)
    (hColdTemperatures : ∀ j, coldSupply j < coldTarget j)
    (hHotCapacity : ∀ j, 0 < hotCapacity j)
    (hColdCapacity : ∀ j, 0 < coldCapacity j) :
    let endpoints : Finset ℝ :=
      (Finset.univ.image fun j => hotSupply j - ΔTmin / 2) ∪
      (Finset.univ.image fun j => hotTarget j - ΔTmin / 2) ∪
      (Finset.univ.image fun j => coldSupply j + ΔTmin / 2) ∪
      (Finset.univ.image fun j => coldTarget j + ΔTmin / 2)
    let levels : List ℝ := endpoints.sort (· ≥ ·)
    let n : ℕ := levels.length - 1
    let upper : Fin n → ℝ := fun i => levels.getD i.val 0
    let lower : Fin n → ℝ := fun i => levels.getD (i.val + 1) 0
    let width : Fin n → ℝ := fun i => upper i - lower i
    let hotActive : Fin n → Fin h → Prop := fun i j =>
      hotTarget j - ΔTmin / 2 ≤ lower i ∧ upper i ≤ hotSupply j - ΔTmin / 2
    let coldActive : Fin n → Fin c → Prop := fun i j =>
      coldSupply j + ΔTmin / 2 ≤ lower i ∧ upper i ≤ coldTarget j + ΔTmin / 2
    let hotRate : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (hotActive i), hotCapacity j
    let coldRate : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (coldActive i), coldCapacity j
    levels.toFinset = endpoints ∧ levels.SortedGT ∧
    (∀ i : Fin n, 0 < width i) ∧
    (∀ j : Fin h, hotCapacity j * (hotSupply j - hotTarget j) =
      ∑ i ∈ Finset.univ.filter (fun i => hotActive i j), width i * hotCapacity j) ∧
    (∀ j : Fin c, coldCapacity j * (coldTarget j - coldSupply j) =
      ∑ i ∈ Finset.univ.filter (fun i => coldActive i j), width i * coldCapacity j) ∧
    ∃ cascade : HeatCascade n,
      cascade.width = width ∧ cascade.hotCapacityFlow = hotRate ∧
      cascade.coldCapacityFlow = coldRate ∧
      (∀ (Q : ℝ) (k : Fin (n + 1)), cascade.residual Q k =
        Q + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
          width i * (hotRate i - coldRate i)) ∧
      IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k : Fin (n + 1), 0 ≤ cascade.residual Q k}
        cascade.minimumHotUtility ∧
      cascade.coldUtility = cascade.residual cascade.minimumHotUtility (Fin.last n) ∧
      0 ≤ cascade.coldUtility := by
  intro endpoints levels n upper lower width hotActive coldActive hotRate coldRate
  have hlevels : levels = endpoints.sort (· ≥ ·) := rfl
  have hmem : levels.toFinset = endpoints := by
    rw [hlevels]
    exact Finset.sort_toFinset endpoints (· ≥ ·)
  have hgt : levels.SortedGT := Finset.sortedGT_sort endpoints
  have hwidth : ∀ i : Fin n, 0 < width i := by
    intro i
    have hilt : i.val < levels.length - 1 := i.isLt
    have hi0 : i.val < levels.length := by omega
    have hi1 : i.val + 1 < levels.length := by omega
    have hlt : levels.getD (i.val + 1) 0 < levels.getD i.val 0 := by
      rw [List.getD_eq_getElem levels 0 hi0, List.getD_eq_getElem levels 0 hi1]
      exact hgt.getElem_lt_getElem_iff.mpr (Nat.lt_succ_self _)
    exact sub_pos.mpr hlt
  have hduty : ∀ lo hi C d : ℝ, lo < hi → lo ∈ endpoints → hi ∈ endpoints → hi - lo = d →
      C * d = ∑ i ∈ Finset.univ.filter (fun i : Fin n => lo ≤ lower i ∧ upper i ≤ hi),
        width i * C := by
    intro lo hi C d hab ha hb hd
    rw [← hd]
    exact duty_eq_sum levels hgt lo hi C hab ((Finset.mem_sort _).mpr ha)
      ((Finset.mem_sort _).mpr hb)
  have hdutyH : ∀ j : Fin h, hotCapacity j * (hotSupply j - hotTarget j) =
      ∑ i ∈ Finset.univ.filter (fun i => hotActive i j), width i * hotCapacity j := fun j =>
    hduty (hotTarget j - ΔTmin / 2) (hotSupply j - ΔTmin / 2) (hotCapacity j)
      (hotSupply j - hotTarget j) (sub_lt_sub_right (hHotTemperatures j) _)
      (by simp [endpoints]) (by simp [endpoints]) (by ring)
  have hdutyC : ∀ j : Fin c, coldCapacity j * (coldTarget j - coldSupply j) =
      ∑ i ∈ Finset.univ.filter (fun i => coldActive i j), width i * coldCapacity j := fun j =>
    hduty (coldSupply j + ΔTmin / 2) (coldTarget j + ΔTmin / 2) (coldCapacity j)
      (coldTarget j - coldSupply j) (add_lt_add_left (hColdTemperatures j) _)
      (by simp [endpoints]) (by simp [endpoints]) (by ring)
  have hhot_nonneg : ∀ i, 0 ≤ hotRate i :=
    fun i => Finset.sum_nonneg fun j _ => (hHotCapacity j).le
  have hcold_nonneg : ∀ i, 0 ≤ coldRate i :=
    fun i => Finset.sum_nonneg fun j _ => (hColdCapacity j).le
  let cascade : HeatCascade n := ⟨width, hotRate, coldRate, hwidth, hhot_nonneg, hcold_nonneg⟩
  have hleast : IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k : Fin (n + 1), 0 ≤ cascade.residual Q k}
      cascade.minimumHotUtility :=
    cascade.isLeast_feasible_hot_utility
  exact ⟨hmem, hgt, hwidth, hdutyH, hdutyC, cascade, rfl, rfl, rfl, fun Q k => rfl, hleast, rfl,
    hleast.1.2 (Fin.last n)⟩

end Domains.Physics
