/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.Layers
public import Mathlib.Order.Bounds.Defs

/-!
# Exact minimum-sum set cover

Permute all *indexed* sets, minimizing the weighted first time each required element
is covered. Unit durations recover one-based first positions. Zero-weight elements do
not require a hit; an unhit nonzero-weight element makes the objective undefined. The
ordinary set-cover objective (the total price of a chosen subfamily) is different.
-/

public section

namespace Cslib.Algorithms.Lean.MinSumSetCover

open Finset
variable {ι α A : Type*} [DecidableEq ι] [DecidableEq α] [AddCommMonoid A] [LinearOrder A]

/-- **Coverage of the required support.** Every element of nonzero weight in the
universe must occur in a set indexed by `l`. With strictly positive weights this is
ordinary coverage of the whole universe. For signed weights, each negative-weight element
is required too: cancellation in the total residual weight is not a coverage test.

Source: the nonnegative weighted first-cover formulation in F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2). The
handling of zero-weight and infeasible inputs is explicit here. -/
@[expose] def Covered (F : ι → Finset α) (U : Finset α) (w : α → A) (l : List ι) : Prop :=
  ∀ x ∈ U, w x ≠ 0 → ∃ j ∈ l, x ∈ F j

private instance coverDec (F : ι → Finset α) (U : Finset α) (w : α → A) (l : List ι) :
    Decidable (Covered F U w l) := inferInstanceAs (Decidable (∀ x ∈ U, w x ≠ 0 → ∃ j ∈ l, x ∈ F j))

omit [DecidableEq ι] [DecidableEq α] [LinearOrder A] in
private theorem transfer {F : ι → Finset α} {U : Finset α} {w : α → A} {q l : List ι}
    (perm : q.Perm l) (cov : Covered F U w l) : Covered F U w q := by
  intro x hx positive; obtain ⟨j,m,incl⟩ := cov x hx positive; exact ⟨j,perm.mem_iff.mpr m,incl⟩

/-- **Literal weighted first-hit objective.** Each covered element is charged its weight
once per time unit up to and including the completion of its earliest covering set. A
missing nonzero-weight element yields `none`, never a spurious numeric minimum.

Source: F. Happach and A. S. Schulz, *Approximation Algorithms and LP Relaxations for Scheduling
Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1 (2020), [§1, p.
2](https://arxiv.org/pdf/2001.07011v1#page=2), for first covering costs and element weights; the
option distinguishes failure from a valid zero. -/
def objective (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (l : List ι) : Option A :=
  if Covered F U w l then some (∑ x ∈ U, ((firstHit F d x l).map Prod.snd).getD 0 • w x) else none

omit [DecidableEq ι] in
private theorem hit_exists (F : ι → Finset α) (d : ι → ℕ) (x : α) (l : List ι) :
    (firstHit F d x l).isSome ↔ ∃ j ∈ l, x ∈ F j := by
  induction l with
  | nil => simp [firstHit]
  | cons j l ih => by_cases h : x ∈ F j <;> simp [firstHit,h,ih]

omit [DecidableEq ι] in
/-- **The prefix accounting agrees with the original objective.** On a full cover the
fallback for an unhit element makes no contribution: such an element must have weight
zero. This relates the quantity optimized by the table to actual first hits.

Source: verified here for the weighted cover times in F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem objective_eq (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (l : List ι)
    (cov : Covered F U w l) : objective F U w d l = some (prefixCost F U w d l) := by
  rw [objective,ite_eq_left cov]; congr 1; apply sum_congr rfl; intro x hx; rw [elapsed_eq]
  by_cases z : w x = 0
  · simp [z]
  · obtain ⟨hit,eq⟩ := Option.isSome_iff_exists.mp ((hit_exists F d x l).mpr (cov x hx z))
    simp [eq]

omit [DecidableEq ι] in
/-- **When an order has a defined objective.** Failure means exactly that a required
nonzero-weight element has no covering ID in the order.

Source: explicit feasibility convention here for the first-cover model of F. Happach and A. S.
Schulz, *Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum
Set Cover*, arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem objective_defined (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (l : List ι) :
    (objective F U w d l).isSome ↔ Covered F U w l := by
  unfold objective; split
  next yes => exact ⟨fun _ => yes,fun _ => rfl⟩
  next no => exact ⟨fun h => Bool.noConfusion h,fun h => (no h).elim⟩

/-- **Minimum total weighted cover time and an attaining permutation.** All original
IDs appear once, even for duplicate sets and sets that add nothing after coverage. Reject
repeated IDs or uncovered nonzero weight. Distinct IDs with identical contents are valid.

Source: exact solver given here for the objective of F. Happach and A. S. Schulz, *Approximation
Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*,
arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2); no
approximation ratio is used. -/
def solve (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (ids : List ι) :
    Option (A × List ι) :=
  if ids.Nodup ∧ Covered F U w ids then
    ((layer F U w d ids ids.length).head?).map (fun z => (z.cost,z.order))
  else none

variable [IsOrderedAddMonoid A]

/-- **Exact acceptance and global optimality.** On a valid family the algorithm returns
a permutation, its literal weighted first-hit score equals the reported cost, and that
cost is least over *every* permutation of the supplied IDs. Failure occurs exactly on
invalid input or uncovered required weight.

Source: proved here for the weighted first-cover problem in F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem solve_spec (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (ids : List ι) :
    ((solve F U w d ids).isSome ↔ ids.Nodup ∧ Covered F U w ids) ∧
    ∀ z, solve F U w d ids = some z → z.2.Perm ids ∧ objective F U w d z.2 = some z.1 ∧
      IsLeast {a | ∃ l : List ι, l.Perm ids ∧ objective F U w d l = some a} z.1 := by
  by_cases valid : ids.Nodup ∧ Covered F U w ids
  · obtain ⟨r,m,_,nd,used,_,score,best⟩ := layer_spec F U w d valid.1 ids.toFinset Subset.rfl
    rw [List.toFinset_card_of_nodup valid.1] at m
    have len := length_layer F U w d ids ids.length
    have single : layer F U w d ids ids.length = [r] := by
      cases eq : layer F U w d ids ids.length with
      | nil => simp [eq] at m
      | cons s tail =>
        rw [eq] at len m; have empty : tail = [] := List.length_eq_zero_iff.mp (by simpa using len)
        subst tail; rw [(List.mem_singleton.mp m).symm]
    have ret : solve F U w d ids = some (r.cost,r.order) := by
      rw [solve,ite_eq_left valid,single]; rfl
    refine ⟨⟨fun _ => valid,fun _ => ret ▸ rfl⟩,?_⟩
    intro z result; rw [ret,Option.some.injEq] at result; subst z
    have perm := (List.perm_ext_iff_of_nodup nd valid.1).mpr
      (fun x => by simpa using Finset.ext_iff.mp used x)
    have att := (objective_eq F U w d r.order (transfer perm valid.2)).trans
      (congrArg some score.symm)
    refine ⟨perm,att,⟨_,perm,att⟩,?_⟩; rintro _ ⟨q,pq,hq⟩
    rw [objective_eq F U w d q (transfer pq valid.2),Option.some.injEq] at hq
    have same : q.toFinset = ids.toFinset := by ext x; simpa using (pq.mem_iff (a := x))
    exact (best q (pq.nodup_iff.mpr valid.1) same).trans_eq hq
  · have ret : solve F U w d ids = none := by rw [solve,ite_eq_right valid]
    simp only [ret,Option.isSome_none,Bool.false_eq_true,valid,reduceCtorEq,IsEmpty.forall_iff,
      forall_const,and_self]

/-- **Unit-duration minimum-sum set cover.** A positive-weight element pays its weight
times the one-based position of its earliest covering ID. This is not the number or price
of sets chosen to form an ordinary cover.

Source: the static MSSC objective in F. Happach and A. S. Schulz, *Approximation Algorithms and
LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1 (2020),
[§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2), crediting U. Feige, L. Lovász and P.
Tetali, *Approximating min sum set cover*, Algorithmica 40(4) (2004), 219–234 (not read;
unverified); this interface allows element weights. -/
@[expose] def minimumSum (F : ι → Finset α) (U : Finset α) (w : α → A) (ids : List ι) :=
  solve F U w (fun _ => 1) ids


/-- **Minimum weighted sum of one-based first positions.** On acceptance the output is
a permutation whose literal weighted sum of first indices plus one is the reported least
cost. Every required element has a genuine covering set at the stated time. An unhit
zero-weight element contributes nothing, independently of the default for a missing index.

Source: the static min-sum set-cover objective in F. Happach and A. S. Schulz, *Approximation
Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*,
arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2), with element
weights. -/
theorem minimumSum_spec (F : ι → Finset α) (U : Finset α) (w : α → A) {ids : List ι} {z}
    (ret : minimumSum F U w ids = some z) :
    let score := fun l : List ι => ∑ x ∈ U, (l.findIdx (fun j => decide (x ∈ F j)) + 1) • w x
    z.2.Perm ids ∧ score z.2 = z.1 ∧ IsLeast {v | ∃ q : List ι, q.Perm ids ∧ score q = v} z.1 := by
  let d := fun _ : ι => 1
  obtain ⟨accept,sound⟩ := solve_spec F U w d ids
  have valid := accept.mp (Option.isSome_iff_exists.mpr ⟨z,ret⟩)
  obtain ⟨perm,att,best⟩ := sound z ret
  have same {q : List ι} (pq : q.Perm ids) : objective F U w d q =
      some (∑ x ∈ U, (q.findIdx (fun j => decide (x ∈ F j)) + 1) • w x) := by
    have ok := transfer pq valid.2; unfold objective; rw [ite_eq_left ok]; congr 1
    apply sum_congr rfl; intro x m; by_cases zero : w x = 0
    · simp [zero]
    · obtain ⟨⟨j,t⟩,hit⟩ := Option.isSome_iff_exists.mp ((hit_exists F d x q).mpr (ok x m zero))
      simp [hit,unit_hit_time F x hit]
  have eq := Option.some.inj ((same perm).symm.trans att)
  refine ⟨perm,eq,⟨_,perm,eq⟩,?_⟩; rintro _ ⟨q,pq,rfl⟩; exact best.2 ⟨q,pq,same pq⟩

end Cslib.Algorithms.Lean.MinSumSetCover
