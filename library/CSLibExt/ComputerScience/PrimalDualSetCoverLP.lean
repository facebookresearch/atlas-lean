/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.PrimalDualSetCover
public import MathlibExt.Geometry.LinearProgramming
public import MathlibExt.Analysis.Convex.LagrangeDuality
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Primal–dual set cover with linear-programming certificates

The indexed ground set and family use `Fin n` and `Fin m`. The covering minimization
is represented by maximizing its negated objective and negating its constraints.

## Main results

* `Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover.Problem.relaxationProgram`
  represents the fractional covering program.
* `Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover.Problem.coveringConstraints`
  gives its covering residuals.
* `Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover.Problem.primalDual_lp_guarantee`
  identifies the LP values, proves dual feasibility, tightness, continuation and the
  `n`-step bound for every admissible run, the existence of a completed run, and the
  frequency bound for every completed run, on a nonempty ground set (`n ≥ 1`) with
  a covering family and nonnegative weights.

Sources: Williamson and Shmoys, *The Design of Approximation Algorithms* (2011),
§§1.4–1.5 and §7.1, Algorithm 7.1 and Theorem 7.1; Bar-Yehuda and Even,
“A linear-time approximation algorithm for the weighted vertex cover problem”,
*Journal of Algorithms* 2 (1981), 198–203.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover

open scoped BigOperators
open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry

/-- The fractional covering program in maximization form with negated cost: maximize
`-∑ j, weight j * x j` over `x ≥ 0` subject to `-∑ j with i ∈ family j, x j ≤ -1` for each
element `i`. -/
noncomputable def Problem.relaxationProgram {n m : ℕ} (p : Problem (Fin n) (Fin m)) :
    LinearProgram m n where
  c j := -p.weight j
  b _ := -1
  A i j := if i ∈ p.family j then -1 else 0

/-- The covering residual `1 - ∑ j with i ∈ family j, x j` of element `i`; the covering
constraint of `i` asks that it be nonpositive. -/
noncomputable def Problem.coveringConstraints {n m : ℕ}
    (p : Problem (Fin n) (Fin m)) (i : Fin n) (x : Fin m → ℝ) : ℝ :=
  1 - ∑ j with i ∈ p.family j, x j

open Problem

private theorem objective_eq {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (x : Fin m → ℝ) : -p.relaxationProgram.objective x = ∑ j, p.weight j * x j := by
  simp [relaxationProgram, LinearProgram.objective, dotProduct, Finset.sum_neg_distrib]

private theorem residual_iff {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (x : Fin m → ℝ) : (∀ i, p.coveringConstraints i x ≤ 0) ↔
      ∀ i, 1 ≤ ∑ j with i ∈ p.family j, x j := by
  simp [coveringConstraints]

private theorem feasible_eq {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (x : Fin m → ℝ) : x ∈ p.relaxationProgram.feasible ↔ p.FractionalCover x := by
  classical
  simp only [LinearProgram.feasible, Set.mem_ofPred_eq, relaxationProgram,
    Matrix.mulVec, dotProduct, FractionalCover, Pi.le_def, Pi.zero_apply]
  simp only [ite_mul, neg_one_mul, zero_mul, ← Finset.sum_filter, Finset.sum_neg_distrib,
    neg_le_neg_iff]
  exact and_comm

private theorem transpose_load {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (∑ i, y i * ∑ j with i ∈ p.family j, x j) =
      ∑ j, x j * ∑ i ∈ p.family j, y i := by
  classical
  simp only [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_ite, mul_zero, mul_comm (x j)]
  rw [← Finset.sum_filter]
  simp

private theorem lagrangian_eq {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    MathlibExt.Analysis.Convex.LagrangeDuality.lagrangian
      (fun x => -p.relaxationProgram.objective x) p.coveringConstraints x y =
      Problem.dualValue y + ∑ j, x j * p.slack y j := by
  classical
  rw [MathlibExt.Analysis.Convex.LagrangeDuality.lagrangian, objective_eq]
  simp only [coveringConstraints, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [transpose_load]
  simp only [slack, mul_sub, Finset.sum_sub_distrib, Problem.dualValue]
  rw [Finset.sum_congr rfl (fun j _ => mul_comm (p.weight j) (x j))]
  ring

private theorem dual_function_eq {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (y : Fin n → ℝ) (hy : p.DualFeasible y) :
    MathlibExt.Analysis.Convex.LagrangeDuality.dualFunction
      {x : Fin m → ℝ | 0 ≤ x} (fun x => -p.relaxationProgram.objective x)
      p.coveringConstraints y = (Problem.dualValue y : EReal) := by
  apply le_antisymm
  · apply (iInf₂_le (fun _ => 0) (by intro i; exact le_rfl)).trans
    simp [lagrangian_eq]
  · apply le_iInf₂
    intro x hx
    apply EReal.coe_le_coe_iff.mpr
    rw [lagrangian_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (hy.2 j))

private theorem fractional_one {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (hcover : ∀ i, ∃ j, i ∈ p.family j) : p.FractionalCover (fun _ => 1) := by
  classical
  refine ⟨fun _ => zero_le_one, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hcover i
  have hcard : 1 ≤ (Finset.univ.filter fun j => i ∈ p.family j).card :=
    Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  simpa using (Nat.cast_le (α := ℝ)).mpr hcard

private theorem fractional_cost_nonneg {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (hw : ∀ j, 0 ≤ p.weight j) (x : Fin m → ℝ) (hx : p.FractionalCover x) :
    0 ≤ ∑ j, p.weight j * x j :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hx.1 j)

private theorem primal_value_eq {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (hcover : ∀ i, ∃ j, i ∈ p.family j) (hw : ∀ j, 0 ≤ p.weight j) :
    MathlibExt.Analysis.Convex.LagrangeDuality.primalValue
      {x : Fin m → ℝ | 0 ≤ x} (fun x => -p.relaxationProgram.objective x)
      p.coveringConstraints = (p.relaxationValue : EReal) := by
  let S : Set ℝ := {v | ∃ x, p.FractionalCover x ∧ v = ∑ j, p.weight j * x j}
  have hS : S.Nonempty := ⟨_, fun _ => 1, fractional_one p hcover, rfl⟩
  have hb : BddBelow S := ⟨0, by
    rintro v ⟨x, hx, rfl⟩
    exact fractional_cost_nonneg p hw x hx⟩
  have hfeas (x : Fin m → ℝ) :
      (0 ≤ x ∧ ∀ i, p.coveringConstraints i x ≤ 0) ↔ p.FractionalCover x := by
    rw [residual_iff]
    rfl
  apply le_antisymm
  · by_contra! h
    obtain ⟨v, hv, hv'⟩ := EReal.exists_between_coe_real h
    have hvS : v ≤ sInf S := by
      apply le_csInf hS
      rintro z ⟨x, hx, rfl⟩
      apply EReal.coe_le_coe_iff.mp
      apply hv'.le.trans
      exact (iInf₂_le x ((hfeas x).mpr hx)).trans_eq (by simp only [objective_eq])
    exact (not_le_of_gt (EReal.coe_lt_coe_iff.mp hv)) hvS
  · apply le_iInf₂
    intro x hx
    simp only [objective_eq]
    exact EReal.coe_le_coe_iff.mpr (csInf_le hb ⟨x, (hfeas x).mp hx, rfl⟩)

private theorem fractional_le_integral {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (hcover : ∀ i, ∃ j, i ∈ p.family j) (hw : ∀ j, 0 ≤ p.weight j) :
    p.relaxationValue ≤ p.optimum := by
  classical
  apply csInf_le_csInf
  · exact ⟨0, by
      rintro v ⟨x, hx, rfl⟩
      exact fractional_cost_nonneg p hw x hx⟩
  · refine ⟨p.cost Finset.univ, Finset.univ, ?_, rfl⟩
    intro i
    obtain ⟨j, hj⟩ := hcover i
    exact ⟨j, Finset.mem_univ j, hj⟩
  · rintro v ⟨I, hI, rfl⟩
    refine ⟨fun j => if j ∈ I then 1 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro j
      dsimp only
      split <;> norm_num
    · intro i
      obtain ⟨j, hj, hij⟩ := hI i
      have hone : (1 : ℝ) ≤ ∑ l ∈ Finset.univ.filter (fun l => i ∈ p.family l),
          if l ∈ I then (1 : ℝ) else 0 := by
        calc
          1 = (if j ∈ I then (1 : ℝ) else 0) := by simp [hj]
          _ ≤ _ := Finset.single_le_sum (f := fun l => if l ∈ I then (1 : ℝ) else 0)
            (fun l (_ : l ∈ Finset.univ.filter (fun l => i ∈ p.family l)) =>
              by split <;> norm_num) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      exact hone
    · simp [cost, mul_ite]

private theorem slack_advance {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (s : State (Fin n) (Fin m)) (i : Fin n) (j l : Fin m) :
    p.slack (p.advance s i j).dual l =
      p.slack s.dual l - if i ∈ p.family l then p.slack s.dual j else 0 := by
  classical
  have hu (e : Fin n) : (p.advance s i j).dual e =
      s.dual e + if e = i then p.slack s.dual j else 0 := by
    by_cases he : e = i <;> simp [advance, he]
  simp only [slack, hu, Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

private theorem advance_invariants {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (s : State (Fin n) (Fin m)) (i : Fin n) (j : Fin m)
    (ha : p.Admissible s i j) (hy : p.DualFeasible s.dual)
    (ht : ∀ l ∈ s.chosen, p.slack s.dual l = 0) :
    p.DualFeasible (p.advance s i j).dual ∧
      ∀ l ∈ (p.advance s i j).chosen, p.slack (p.advance s i j).dual l = 0 := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e
    by_cases he : e = i
    · simpa [advance, he] using add_nonneg (hy.1 i) (hy.2 j)
    · simpa [advance, Function.update_apply, he] using hy.1 e
  · intro l
    rw [slack_advance]
    by_cases hil : i ∈ p.family l
    · simp only [ite_eq_left hil]
      exact sub_nonneg.mpr (ha.2.2 l hil)
    · simpa [hil] using hy.2 l
  · intro l hl
    change l ∈ insert j s.chosen at hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simp [slack_advance, ha.2.1]
    · have hil : i ∉ p.family l := fun hi => ha.1 ⟨l, hl, hi⟩
      simpa [slack_advance, hil] using ht l hl

private theorem continuation {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (hcover : ∀ i, ∃ j, i ∈ p.family j) (s : State (Fin n) (Fin m))
    (hc : ¬p.Covers s.chosen) : ∃ t, p.Step s t := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hc
  have hne : (Finset.univ.filter fun j => i ∈ p.family j).Nonempty := by
    obtain ⟨j, hj⟩ := hcover i
    exact ⟨j, by simp [hj]⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (p.slack s.dual) hne
  refine ⟨p.advance s i j, i, j, ⟨hi, (Finset.mem_filter.mp hj).2, ?_⟩, rfl⟩
  intro l hl
  exact hmin l (by simp [hl])

private noncomputable def coveredSet {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (s : State (Fin n) (Fin m)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => p.Covered s.chosen i

private theorem covered_strict {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (s : State (Fin n) (Fin m)) (i : Fin n) (j : Fin m)
    (ha : p.Admissible s i j) : coveredSet p s ⊂ coveredSet p (p.advance s i j) := by
  classical
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨l, hl, hel⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, l, Finset.mem_insert_of_mem hl, hel⟩
  · intro heq
    have hi : i ∈ coveredSet p (p.advance s i j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, Finset.mem_insert_self _ _, ha.2.1⟩
    exact ha.1 ((Finset.mem_filter.mp (heq.symm ▸ hi)).2)

private theorem run_invariants {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (hw : ∀ j, 0 ≤ p.weight j) (k : ℕ) (s : State (Fin n) (Fin m))
    (hr : p.Run k s) : k ≤ (coveredSet p s).card ∧ p.DualFeasible s.dual ∧
      ∀ j ∈ s.chosen, p.slack s.dual j = 0 := by
  induction hr with
  | initial =>
    refine ⟨Nat.zero_le _, ⟨fun _ => le_rfl, ?_⟩, ?_⟩
    · intro j
      simpa [State.initial, slack] using hw j
    · simp [State.initial]
  | @step k s t hr hs ih =>
    obtain ⟨i, j, ha, rfl⟩ := hs
    have hg := Finset.card_lt_card (covered_strict p s i j ha)
    have hinv := advance_invariants p s i j ha ih.2.1 ih.2.2
    exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt ih.1 hg), hinv⟩

private theorem run_length {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (hw : ∀ j, 0 ≤ p.weight j) (k : ℕ) (s : State (Fin n) (Fin m))
    (hr : p.Run k s) : k ≤ n := by
  have hc := Finset.card_le_card (Finset.subset_univ (coveredSet p s))
  simpa using (run_invariants p hw k s hr).1.trans hc

private theorem completed_run {n m : ℕ} (hn : 0 < n) (p : Problem (Fin n) (Fin m))
    (hcover : ∀ i, ∃ j, i ∈ p.family j) (hw : ∀ j, 0 ≤ p.weight j) :
    ∃ k s, p.Run k s ∧ p.Covers s.chosen := by
  classical
  have progress (r : ℕ) : ∃ k s, p.Run k s ∧ (p.Covers s.chosen ∨ r ≤ k) := by
    induction r with
    | zero => exact ⟨0, State.initial, Run.initial, Or.inr le_rfl⟩
    | succ r ih =>
      obtain ⟨k, s, hr, hc | hk⟩ := ih
      · exact ⟨k, s, hr, Or.inl hc⟩
      · by_cases hc : p.Covers s.chosen
        · exact ⟨k, s, hr, Or.inl hc⟩
        · obtain ⟨t, ht⟩ := continuation p hcover s hc
          exact ⟨k + 1, t, Run.step hr ht, Or.inr (Nat.succ_le_succ hk)⟩
  obtain ⟨k, s, hr, hc | hk⟩ := progress (n + n)
  · exact ⟨k, s, hr, hc⟩
  · exact False.elim ((not_lt_of_ge (hk.trans (run_length p hw k s hr)))
      (Nat.lt_add_of_pos_right hn))

private theorem tight_cost_bound {n m : ℕ} (p : Problem (Fin n) (Fin m))
    (s : State (Fin n) (Fin m)) (hy : p.DualFeasible s.dual)
    (ht : ∀ j ∈ s.chosen, p.slack s.dual j = 0) :
    p.cost s.chosen ≤ (p.frequency : ℝ) * Problem.dualValue s.dual := by
  classical
  have load (j : Fin m) : (∑ i ∈ p.family j, s.dual i) =
      ∑ i, if i ∈ p.family j then s.dual i else 0 := by
    rw [← Finset.sum_filter]
    simp
  have count (i : Fin n) : (s.chosen.filter fun j => i ∈ p.family j).card ≤ p.frequency := by
    have hsub : (s.chosen.filter fun j => i ∈ p.family j) ⊆
        Finset.univ.filter (fun j => i ∈ p.family j) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.le_sup (f := fun e : Fin n =>
        (Finset.univ.filter fun j => e ∈ p.family j).card) (Finset.mem_univ i))
  calc
    p.cost s.chosen = ∑ j ∈ s.chosen, ∑ i ∈ p.family j, s.dual i := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjt := ht j hj
      exact sub_eq_zero.mp hjt
    _ = ∑ i, ∑ j ∈ s.chosen, if i ∈ p.family j then s.dual i else 0 := by
      simp_rw [load]
      rw [Finset.sum_comm]
    _ = ∑ i, ((s.chosen.filter fun j => i ∈ p.family j).card : ℝ) * s.dual i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i, (p.frequency : ℝ) * s.dual i :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count i)) (hy.1 i)
    _ = (p.frequency : ℝ) * Problem.dualValue s.dual := (Finset.mul_sum _ _ _).symm

/-- For a dual-feasible `y` (nonnegative prices whose load on each set is at most its weight),
if the Lagrange dual function at `y` equals the sum of its prices and the Lagrange primal value
equals the fractional optimum, then the sum of those prices is at most the fractional optimum. -/
theorem Problem.dualValue_le_relaxationValue_of_lagrange {n m : ℕ}
    (p : Problem (Fin n) (Fin m)) (y : Fin n → ℝ) (hy : p.DualFeasible y)
    (hdual : MathlibExt.Analysis.Convex.LagrangeDuality.dualFunction
      {x : Fin m → ℝ | 0 ≤ x} (fun x => -p.relaxationProgram.objective x)
      p.coveringConstraints y = (Problem.dualValue y : EReal))
    (hprimal : MathlibExt.Analysis.Convex.LagrangeDuality.primalValue
      {x : Fin m → ℝ | 0 ≤ x} (fun x => -p.relaxationProgram.objective x)
      p.coveringConstraints = (p.relaxationValue : EReal)) :
    Problem.dualValue y ≤ p.relaxationValue := by
  apply EReal.coe_le_coe_iff.mp
  rw [← hdual, ← hprimal]
  exact (le_iSup₂_of_le y hy.1 le_rfl).trans
    (MathlibExt.Analysis.Convex.LagrangeDuality.dualValue_le_primalValue _ _ _)

/-- **Primal–dual frequency guarantee for weighted set cover.** For `n ≥ 1`, a
covering indexed family and nonnegative weights, the fractional program agrees with the
set-cover model, its Lagrange primal value is the fractional optimum, and at every dual-feasible
multiplier its Lagrange dual function is the sum of the prices. Every run starts with the empty
selection and zero dual vector, chooses any uncovered element and any containing
minimum-slack set, raises that coordinate by the slack, and selects the set.
Ties and zero-slack steps are allowed. All reachable dual vectors are feasible,
selected sets stay tight, and unfinished runs can continue. Every run takes at
most `n` steps; a completed run exists and every completed run costs at most the
frequency times the dual objective, the fractional optimum, and the integral
optimum. No LP solver is part of the run relation.

The Lagrange-value identities let
`Problem.dualValue_le_relaxationValue_of_lagrange` apply the prerequisite weak
duality theorem to the middle bound. Distinct indices may name identical sets.

Sources: Williamson and Shmoys, *The Design of Approximation Algorithms* (2011),
§§1.4–1.5 and §7.1, Algorithm 7.1 and Theorem 7.1; Bar-Yehuda and Even,
“A linear-time approximation algorithm for the weighted vertex cover problem”,
*Journal of Algorithms* 2 (1981), 198–203. -/
public theorem Problem.primalDual_lp_guarantee {n m : ℕ} (hn : 0 < n)
    (p : Problem (Fin n) (Fin m))
    (hcover : ∀ i, ∃ j, i ∈ p.family j) (hw : ∀ j, 0 ≤ p.weight j) :
    let D : Set (Fin m → ℝ) := {x | 0 ≤ x}
    let objective : (Fin m → ℝ) → ℝ := fun x => -p.relaxationProgram.objective x
    (∀ x, x ∈ p.relaxationProgram.feasible ↔ p.FractionalCover x) ∧
    (∀ x, objective x = ∑ j, p.weight j * x j) ∧
    (MathlibExt.Analysis.Convex.LagrangeDuality.primalValue D objective
      p.coveringConstraints = (p.relaxationValue : EReal)) ∧
    (∀ y, p.DualFeasible y →
      MathlibExt.Analysis.Convex.LagrangeDuality.dualFunction D objective
        p.coveringConstraints y = (Problem.dualValue y : EReal)) ∧
    (∃ k s, p.Run k s ∧ p.Covers s.chosen) ∧
    ∀ k s, p.Run k s →
      k ≤ n ∧ p.DualFeasible s.dual ∧
      (∀ j ∈ s.chosen, p.slack s.dual j = 0) ∧
      (¬p.Covers s.chosen → ∃ t, p.Step s t ∧ p.Run (k + 1) t) ∧
      (p.Covers s.chosen →
        p.cost s.chosen ≤ (p.frequency : ℝ) * Problem.dualValue s.dual ∧
        (p.frequency : ℝ) * Problem.dualValue s.dual ≤
          (p.frequency : ℝ) * p.relaxationValue ∧
        (p.frequency : ℝ) * p.relaxationValue ≤ (p.frequency : ℝ) * p.optimum)
    := by
  classical
  dsimp only
  have hp := primal_value_eq p hcover hw
  have hd := dual_function_eq p
  refine ⟨feasible_eq p, objective_eq p, hp, hd, completed_run hn p hcover hw, ?_⟩
  intro k s hr
  obtain ⟨_, hy, ht⟩ := run_invariants p hw k s hr
  refine ⟨run_length p hw k s hr, hy, ht, ?_, ?_⟩
  · intro hc
    obtain ⟨t, hstep⟩ := continuation p hcover s hc
    exact ⟨t, hstep, Run.step hr hstep⟩
  · intro _
    have hdual := p.dualValue_le_relaxationValue_of_lagrange s.dual hy (hd s.dual hy) hp
    exact ⟨tight_cost_bound p s hy ht,
      mul_le_mul_of_nonneg_left hdual (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (fractional_le_integral p hcover hw) (Nat.cast_nonneg _)⟩

end Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover
