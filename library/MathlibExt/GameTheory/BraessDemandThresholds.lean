/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfishRouting
import Mathlib.Tactic

/-!
# Demand thresholds for the Braess shortcut

The two outer routes each have one constant-delay edge and one edge with delay equal to load.
A free directed shortcut introduces a third route using both load-dependent edges. Demand can
vary here without renormalizing those delays. Costs are total travel times.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §8.1, Example 8.1.1 and Figures 8.1–8.2, pp. 148–149 (one unit of demand). The classifications for arbitrary demand, strict paradox interval, and equality conditions for the cost ratio are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting.BraessDemand

open Finset RoutingInstance

private abbrev old := braessBefore
private abbrev aug := braessAfter

private lemma feasible₂ (r : ℝ) (f : Fin 2 → ℝ) : old.IsFeasible (fun _ => r) f ↔
    (0 ≤ f 0 ∧ 0 ≤ f 1) ∧ f 0 + f 1 = r := by
  simp [IsFeasible, braessBefore, Fin.forall_fin_two, Fin.sum_univ_two]

private lemma feasible₃ (r : ℝ) (f : Fin 3 → ℝ) : aug.IsFeasible (fun _ => r) f ↔
    (0 ≤ f 0 ∧ 0 ≤ f 1 ∧ 0 ≤ f 2) ∧ f 0 + f 1 + f 2 = r := by
  simp [IsFeasible, braessAfter, Fin.forall_fin_succ, Fin.sum_univ_three, add_assoc]

private lemma cost₂ (f : Fin 2 → ℝ) : old.cost f = (f 0) ^ 2 + (f 1) ^ 2 + f 0 + f 1 := by
  rw [cost, braessBefore_edgeFlow]; simp [braessBefore, braessLatency, Fin.sum_univ_five]; ring

private lemma cost₃ (f : Fin 3 → ℝ) : aug.cost f =
    (f 0 + f 2) ^ 2 + (f 1 + f 2) ^ 2 + f 0 + f 1 := by
  rw [cost, braessAfter_edgeFlow]; simp [braessAfter, braessLatency, Fin.sum_univ_five]; ring

private lemma ward₂ (f : Fin 2 → ℝ) : old.IsWardrop f ↔
    (0 < f 0 → f 0 ≤ f 1) ∧ (0 < f 1 → f 1 ≤ f 0) := by
  simp only [IsWardrop, pathLatency, braessBefore_edgeFlow, Fin.forall_fin_two]
  simp [braessBefore, braessLatency, add_comm]

private lemma ward₃ (f : Fin 3 → ℝ) : aug.IsWardrop f ↔
    ((0 < f 0 → f 0 ≤ f 1 ∧ 1 ≤ f 1 + f 2) ∧
     (0 < f 1 → f 1 ≤ f 0 ∧ 1 ≤ f 0 + f 2) ∧
     (0 < f 2 → f 1 + f 2 ≤ 1 ∧ f 0 + f 2 ≤ 1)) := by
  have h (p : Fin 3) : aug.pathLatency f p =
      ![f 0 + f 2 + 1, f 1 + f 2 + 1, f 0 + f 2 + (f 1 + f 2)] p := by
    rw [pathLatency, braessAfter_edgeFlow]; fin_cases p <;> simp [braessAfter, braessLatency]; ring
  simp only [IsWardrop, h, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ]; norm_num; constructor <;> intro hh <;> grind

/-- **Before the shortcut, the equal split is the unique equilibrium and optimum.**
For any nonnegative real demand $r$ between the terminals of the two-route Braess network,
let $f$ be a feasible nonatomic path flow. The outer routes each have one edge of delay equal
to its load and one of delay one. Both the Wardrop condition and minimization of total travel
time are equivalent to $f=(r/2,r/2)$, whose total travel time is $r+r^2/2$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §8.1, Example 8.1.1 and Figure 8.1, p. 148 (equal split and optimality at unit demand). The arbitrary-demand equivalences and cost formula are proved here. -/
theorem before_split {r : ℝ} (hr : 0 ≤ r) {f : Fin 2 → ℝ}
    (hf : braessBefore.IsFeasible (fun _ => r) f) :
    (braessBefore.IsWardrop f ↔ f = ![r / 2, r / 2]) ∧
    ((∀ g, braessBefore.IsFeasible (fun _ => r) g → braessBefore.cost f ≤ braessBefore.cost g) ↔
      f = ![r / 2, r / 2]) ∧ braessBefore.cost ![r / 2, r / 2] = r + r ^ 2 / 2 := by
  obtain ⟨⟨ha, hb⟩, sum⟩ := (feasible₂ _ _).mp hf
  have ident : f 0 = f 1 → f = ![r / 2, r / 2] := by
    intro e; funext i; fin_cases i <;> simp <;> linarith
  have can : old.IsFeasible (fun _ => r) ![r / 2, r / 2] := (feasible₂ ..).mpr (by simp; linarith)
  have val : old.cost ![r / 2, r / 2] = r + r ^ 2 / 2 := by rw [cost₂]; simp; ring
  have lb (g : Fin 2 → ℝ) (hg : old.IsFeasible (fun _ => r) g) :
      old.cost g = r + r ^ 2 / 2 + (g 0 - g 1) ^ 2 / 2 := by
    rw [cost₂, ← ((feasible₂ ..).mp hg).2]; ring
  refine ⟨?_, ?_, val⟩
  · rw [ward₂]; exact ⟨fun h => ident (by grind), fun h => by simp [h]⟩
  · constructor
    · intro h; have hh := h _ can; rw [val, lb f hf] at hh
      exact ident (by nlinarith [sq_nonneg (f 0 - f 1)])
    · rintro rfl g hg; rw [val, lb g hg]; nlinarith [sq_nonneg (g 0 - g 1)]

private noncomputable def flow (r z : ℝ) : Fin 3 → ℝ := ![(r - z) / 2, (r - z) / 2, z]
private def clamp (r x : ℝ) := min r (max 0 x)

private lemma clip {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    0 ≤ clamp r x ∧ clamp r x ≤ r := ⟨le_min hr (le_max_left ..), min_le_left ..⟩

private lemma balanced {r z : ℝ} (hz : 0 ≤ z) (hrz : z ≤ r) :
    aug.IsFeasible (fun _ => r) (flow r z) := by
  apply (feasible₃ ..).mpr; simp [flow]; grind

private lemma path_eq {r z : ℝ} {f : Fin 3 → ℝ} (hf : aug.IsFeasible (fun _ => r) f)
    (ab : f 0 = f 1) (hz : f 2 = z) : f = flow r z := by
  have sum := ((feasible₃ ..).mp hf).2
  funext i; fin_cases i <;> simp [flow] <;> linarith

private lemma equilibrium {r : ℝ} (f : Fin 3 → ℝ)
    (hf : aug.IsFeasible (fun _ => r) f) : aug.IsWardrop f ↔ f = flow r (clamp r (2 - r)) := by
  obtain ⟨⟨ha, hb, hz⟩, sum⟩ := (feasible₃ ..).mp hf
  rw [ward₃]; constructor
  · intro h; have ab : f 0 = f 1 := by grind
    apply path_eq hf ab
    simp only [clamp, min_def, max_def]; split_ifs <;> grind
  · rintro rfl; simp [flow, clamp, min_def, max_def]; split_ifs <;> grind

private lemma decomposition {r : ℝ} {f : Fin 3 → ℝ} (hf : aug.IsFeasible (fun _ => r) f) :
    2 * aug.cost f = (r + f 2 - 1) ^ 2 + (f 0 - f 1) ^ 2 + 4 * r - 1 := by
  rw [cost₃, ← ((feasible₃ ..).mp hf).2]; ring

private lemma optimum {r : ℝ} (hr : 0 ≤ r) (f : Fin 3 → ℝ)
    (hf : aug.IsFeasible (fun _ => r) f) :
    (∀ g, aug.IsFeasible (fun _ => r) g → aug.cost f ≤ aug.cost g) ↔
      f = flow r (clamp r (1 - r)) := by
  let z := clamp r (1 - r)
  obtain ⟨hz, hzr⟩ := clip hr (1 - r)
  have can := balanced hz hzr
  have delta (g : Fin 3 → ℝ) (hg : aug.IsFeasible (fun _ => r) g) :
      2 * (aug.cost g - aug.cost (flow r z)) ≥ (g 0 - g 1) ^ 2 + (g 2 - z) ^ 2 := by
    have h := decomposition hg
    have b := decomposition can
    change 2 * aug.cost (flow r z) =
      (r + z - 1) ^ 2 + ((r - z) / 2 - (r - z) / 2) ^ 2 + 4 * r - 1 at b
    obtain ⟨⟨a, c, d⟩, hs⟩ := (feasible₃ ..).mp hg
    have sign : 0 ≤ (g 2 - z) * (r + z - 1) := by
      dsimp [z, clamp]; rcases le_total (1 - r) 0 with l | l
      · rw [max_eq_left l, min_eq_right hr]; exact mul_nonneg (by linarith) (by linarith)
      · rw [max_eq_right l]; by_cases hi : r ≤ 1 - r
        · rw [min_eq_left hi]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · rw [min_eq_right (by linarith)]; ring_nf; simp
    nlinarith only [h, b, sign]
  constructor
  · intro h; have gap := delta f hf; have le := h _ can
    apply path_eq hf
    · nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 2 - z)]
    · change f 2 = z; nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 2 - z)]
  · rintro rfl g hg; have h := delta g hg; nlinarith [sq_nonneg (g 0 - g 1), sq_nonneg (g 2 - z)]

/-- **Unique equilibrium and optimum after adding the Braess shortcut.**
At nonnegative real demand $r$, add a free directed link joining the two load-dependent edges
into a third route. For $h=1,2$, put $z_h=\min(r,\max(0,h-r))$. Among feasible nonatomic
allocations the unique Wardrop flow puts $z_2$ on the shortcut route; the unique flow of least
total travel time puts $z_1$ there. In either case the remaining flow divides equally between
the original two routes. Both stated allocations meet demand, including at $r=0$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §8.1, Example 8.1.1 and Figure 8.2, p. 149 (unit-demand equilibrium and optimal routing). The clipped formulas, feasibility and uniqueness of both solutions for all nonnegative demands are proved here. -/
theorem after_splits {r : ℝ} (hr : 0 ≤ r) : let route := fun z : ℝ => ![(r - z) / 2, (r - z) / 2, z]
    let ze := min r (max 0 (2 - r)); let zo := min r (max 0 (1 - r))
    braessAfter.IsFeasible (fun _ => r) (route ze) ∧
    braessAfter.IsFeasible (fun _ => r) (route zo) ∧
      ∀ f, braessAfter.IsFeasible (fun _ => r) f →
        (braessAfter.IsWardrop f ↔ f = route ze) ∧
        ((∀ g, braessAfter.IsFeasible (fun _ => r) g → braessAfter.cost f ≤ braessAfter.cost g) ↔
          f = route zo) :=
  ⟨balanced (clip hr _).1 (clip hr _).2, balanced (clip hr _).1 (clip hr _).2,
    fun f hf => ⟨equilibrium f hf, optimum hr f hf⟩⟩

private lemma cost_flow (r z : ℝ) : aug.cost (flow r z) = (r + z) ^ 2 / 2 + r - z := by
  rw [cost₃]; simp [flow]; ring

private lemma costs (r : ℝ) :
    aug.cost (flow r (clamp r (2 - r))) =
      (if r ≤ 1 then 2 * r ^ 2 else if r ≤ 2 then 2 * r else r + r ^ 2 / 2) ∧
    aug.cost (flow r (clamp r (1 - r))) =
      (if r ≤ 1 / 2 then 2 * r ^ 2 else if r ≤ 1 then 2 * r - 1 / 2 else r + r ^ 2 / 2) := by
  simp only [cost_flow, clamp, min_def, max_def]; constructor <;> split_ifs <;> linarith

/-- **Exactly when the Braess shortcut raises equilibrium travel time.**
On the Braess network with load-dependent edge delays equal to load, constant edge delays one,
and a free directed shortcut, fix a positive real demand $r$. Compare any feasible Wardrop
flows before and after opening the shortcut at that same demand. Total equilibrium travel time
increases strictly exactly for $2/3<r<2$. After opening, equilibrium cost is at most $4/3$ times
the least attainable total travel time; it equals that multiple exactly at $r=1$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §8.1, Example 8.1.1 and Figures 8.1–8.2, pp. 148–149, for the unit-demand increase and ratio $4/3$. The exact demand interval, comparison in total rather than average time, and equality classification over all positive demands are proved here. -/
theorem paradox_interval {r : ℝ} (hr : 0 < r) {f : Fin 2 → ℝ} {g h : Fin 3 → ℝ}
    (hf : braessBefore.IsFeasible (fun _ => r) f) (wf : braessBefore.IsWardrop f)
    (hg : braessAfter.IsFeasible (fun _ => r) g) (wg : braessAfter.IsWardrop g)
    (hh : braessAfter.IsFeasible (fun _ => r) h)
    (oh : ∀ x, braessAfter.IsFeasible (fun _ => r) x → braessAfter.cost h ≤ braessAfter.cost x) :
    (braessBefore.cost f < braessAfter.cost g ↔ 2 / 3 < r ∧ r < 2) ∧
      braessAfter.cost g ≤ 4 / 3 * braessAfter.cost h ∧
      (braessAfter.cost g = 4 / 3 * braessAfter.cost h ↔ r = 1) := by
  have hb := before_split hr.le hf
  have ge := (equilibrium g hg).mp wg
  have ho := (optimum hr.le h hh).mp oh
  rw [hb.1.mp wf, hb.2.2, ge, ho, (costs r).1, (costs r).2]
  have p : 0 < r + r ^ 2 / 2 := by positivity
  by_cases lo : r ≤ 1 / 2
  · have mid : r ≤ 1 := by linarith
    simp only [ite_eq_left lo, ite_eq_left mid]
    have neg := mul_nonneg hr.le (show 0 ≤ 2 - 3 * r by linarith)
    have strict : 0 < r ^ 2 := sq_pos_of_pos hr
    refine ⟨⟨fun h => by exfalso; nlinarith, fun h => by linarith [h.1]⟩, by nlinarith, ?_⟩
    constructor <;> intro h <;> nlinarith
  by_cases mid : r ≤ 1
  · simp only [ite_eq_right lo, ite_eq_left mid]
    have pos : 0 < 3 * r - 1 := by linarith
    have bound := mul_nonneg (sub_nonneg.mpr mid) pos.le
    have sign : 0 < r * (3 * r - 2) ↔ 0 < 3 * r - 2 := mul_pos_iff_of_pos_left hr
    have zero := mul_eq_zero (a := 1 - r) (b := 3 * r - 1)
    constructor
    · constructor <;> intro h
      · have := sign.mp (by nlinarith); constructor <;> linarith
      · have := sign.mpr (by linarith [h.1]); nlinarith
    · refine ⟨by nlinarith, ?_⟩; constructor
      · intro h; rcases zero.mp (by nlinarith only [h]) with he | he <;> linarith
      · rintro rfl; norm_num
  by_cases hi : r ≤ 2
  · simp only [ite_eq_right (by linarith : ¬r ≤ 1 / 2), ite_eq_right mid, ite_eq_left hi]
    have sign := mul_pos_iff_of_pos_left hr (b := 2 - r)
    have strict := mul_pos hr (show 0 < r - 1 by linarith)
    constructor
    · constructor <;> intro h
      · have := sign.mp (by nlinarith); constructor <;> linarith
      · have := sign.mpr (by linarith [h.2]); nlinarith
    · constructor <;> first | nlinarith | constructor <;> intro h <;> nlinarith
  · simp only [ite_eq_right (by linarith : ¬r ≤ 1 / 2), ite_eq_right mid, ite_eq_right hi]
    refine ⟨⟨fun h => False.elim (lt_irrefl _ h), fun h => by linarith [h.2]⟩, by linarith, ?_⟩
    constructor <;> intro h <;> linarith

end MathlibExt.GameTheory.SelfishRouting.BraessDemand
