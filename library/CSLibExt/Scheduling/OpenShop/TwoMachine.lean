/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.OpenShop.TwoMachine.Pivot
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange

/-!
# Exact optimum for two-machine nonpreemptive open shop

Choose the job with the largest shorter operation as the pivot, exchanging the machine
roles if necessary. Return start times for both original operations, never a split piece.
The proof compares their actual maximum completion time with every feasible schedule.
-/

public section

namespace Cslib.Scheduling.TwoMachineOpenShop
open Finset
variable {n : ℕ}

/-- **Exchange the two machine rows.** This only changes their names. Neither a job's
identity nor its processing times are altered when the rows are exchanged back.

Source: machine symmetry of the open shop in H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou, *An
FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability Interval*,
arXiv:2609.11693v1 (2026), [§1](https://arxiv.org/pdf/2609.11693v1#page=2). -/
@[expose] def Plan.flip (P : Plan n) : Plan n := ⟨P.right,P.left⟩

/-- **Flipping machine roles preserves feasibility.** The job constraints use both
possible operation orders, not a fixed flow-shop route.

Source: derived here for the open shop of Gonzalez and Sahni, described by H. Lu, Y. Yuan, X.
Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single
Unavailability Interval*, arXiv:2609.11693v1 (2026), [§1, p.
2](https://arxiv.org/pdf/2609.11693v1#page=2). Reference: T. Gonzalez and S. Sahni, *Open shop
scheduling to minimize finish time*, J. ACM 23 (1976), 665–679 (not read; unverified). -/
theorem Fits.flip {a b : Fin n → ℕ} {P T} (h : Fits b a P T) : Fits a b P.flip T := by
  obtain ⟨l,r,j,stop⟩ := h
  refine ⟨r,l,fun i => (apart_iff ..).mpr ((apart_iff ..).mp (j i)).symm,fun i => (stop i).symm⟩

private theorem same_horizon (a b : Fin n → ℕ) : horizon a b = horizon b a := by
  unfold horizon; rw [max_comm (∑ i, a i) (∑ i, b i)]; congr 2; funext i; exact Nat.add_comm ..

/-- **Optimal machine start times on original job indices.** If there are jobs, choose
a pivot maximizing `min (a i) (b i)`, put its longer operation first, and undo any
exchange of machine names after constructing the two rows. With no jobs both rows are empty.

Source: T. Gonzalez and S. Sahni, *Open shop scheduling to minimize finish time*, J. ACM 23
(1976), 665–679 (not read; unverified); classical result cited by H. Lu, Y. Yuan, X. Liu, X. Han
and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability
Interval*, arXiv:2609.11693v1 (2026), [§1, p. 2](https://arxiv.org/pdf/2609.11693v1#page=2). The
explicit pivot implementation and its proof are given here. -/
@[expose] def solve (a b : Fin n → ℕ) : Plan n :=
  match (List.finRange n).maxOn? (fun i => min (a i) (b i)) with
  | none => ⟨fun _ => 0,fun _ => 0⟩
  | some k => if a k ≤ b k then pivotPlan a b k (horizon a b)
    else (pivotPlan b a k (horizon a b)).flip

/-- **Actual maximum finish time.** Take the latest completion of any original
operation, with zero for no jobs.

Source: makespan objective in H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou, *An FPTAS for
Two-Machine Open-Shop Scheduling with a Single Unavailability Interval*, arXiv:2609.11693v1
(2026), [§1, p. 2](https://arxiv.org/pdf/2609.11693v1#page=2). -/
@[expose] def finish (a b : Fin n → ℕ) (P : Plan n) :=
  univ.sup fun i => max (P.left i + a i) (P.right i + b i)

/-- **Attainment of the sharp open-shop horizon.** On both machine rows the supplied
start times satisfy capacity, job nonoverlap and the common deadline. Each operation has
exactly its prescribed duration on its prescribed machine.

Source: Gonzalez–Sahni two-machine open-shop result referenced by H. Lu, Y. Yuan, X. Liu, X. Han
and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability
Interval*, arXiv:2609.11693v1 (2026), [§1](https://arxiv.org/pdf/2609.11693v1#page=2); verified
here by pivot and machine symmetry. Reference: T. Gonzalez and S. Sahni, *Open shop scheduling
to minimize finish time*, J. ACM 23 (1976), 665–679 (not read; unverified). -/
theorem solve_fits (a b : Fin n → ℕ) : Fits a b (solve a b) (horizon a b) := by
  cases n with
  | zero => refine ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n =>
    let f := fun i : Fin (n+1) => min (a i) (b i)
    let l := List.finRange (n+1); have ne : l ≠ [] := List.ne_nil_of_mem (List.mem_finRange 0)
    let k := l.maxOn f ne
    have largest (i) : f i ≤ f k := List.le_apply_maxOn_of_mem (f := f) (List.mem_finRange i)
    have pivot : (List.finRange (n+1)).maxOn? f = some k := List.maxOn?_eq_some_maxOn ne
    unfold solve; rw [pivot]; dsimp only; split
    next left =>
      apply pivot_fits _ _ _ _ left _ le_rfl; intro i
      simpa only [f,min_eq_left left] using largest i
    next right =>
      apply Fits.flip; apply pivot_fits _ _ _ _ (le_of_not_ge right) _ (same_horizon b a).le
      intro i; simpa only [f,min_comm (b i) (a i),min_eq_right (le_of_not_ge right)] using largest i

/-- **Least attainable makespan.** The returned schedule's actual finish equals the
maximum of both total loads and the largest combined job length. No other legal
nonpreemptive two-machine open shop schedule can finish earlier.

Source: classical optimum of T. Gonzalez and S. Sahni, *Open shop scheduling to minimize finish
time*, J. ACM 23 (1976), 665–679 (not read; unverified), cited by H. Lu, Y. Yuan, X. Liu, X. Han
and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single Unavailability
Interval*, arXiv:2609.11693v1 (2026), [§1, p. 2](https://arxiv.org/pdf/2609.11693v1#page=2). -/
theorem solve_spec (a b : Fin n → ℕ) : finish a b (solve a b) = horizon a b ∧
    IsLeast {t | ∃ P : Plan n, Fits a b P t ∧ finish a b P = t} (horizon a b) := by
  let P := solve a b; have good := solve_fits a b
  have top : finish a b P ≤ horizon a b :=
    Finset.sup_le fun i _ => max_le (good.2.2.2 i).1 (good.2.2.2 i).2
  have tighten : Fits a b P (finish a b P) := by
    refine ⟨good.1,good.2.1,good.2.2.1,?_⟩; intro i
    have bound : max (P.left i + a i) (P.right i + b i) ≤ finish a b P :=
      Finset.le_sup (f := fun j => max (P.left j + a j) (P.right j + b j)) (mem_univ i)
    exact ⟨(le_max_left ..).trans bound,(le_max_right ..).trans bound⟩
  have exactEnd := le_antisymm top (lower_bound tighten)
  exact ⟨exactEnd,⟨_,good,exactEnd⟩,fun _ ⟨_,v,_⟩ => lower_bound v⟩

/-- **Decision by a deadline.** The same witness meets any deadline at least the sharp
horizon; no legal schedule meets a smaller one.

Source: consequence of the classical optimum of Gonzalez and Sahni, as cited in H. Lu, Y. Yuan,
X. Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single
Unavailability Interval*, arXiv:2609.11693v1 (2026),
[§1](https://arxiv.org/pdf/2609.11693v1#page=2). Reference: T. Gonzalez and S. Sahni, *Open shop
scheduling to minimize finish time*, J. ACM 23 (1976), 665–679 (not read; unverified). -/
theorem deadline_iff (a b : Fin n → ℕ) (D : ℕ) : (∃ P, Fits a b P D) ↔ horizon a b ≤ D := by
  constructor
  · rintro ⟨P,h⟩; exact lower_bound h
  · intro h; have v := solve_fits a b
    exact ⟨_,v.1,v.2.1,v.2.2.1,fun i => ⟨(v.2.2.2 i).1.trans h,(v.2.2.2 i).2.trans h⟩⟩

end Cslib.Scheduling.TwoMachineOpenShop
