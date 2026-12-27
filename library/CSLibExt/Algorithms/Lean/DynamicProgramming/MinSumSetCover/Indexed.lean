/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover
public import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Indexed families and the original one-based first-cover positions

On a list of sets, take the positions themselves as IDs. This keeps equal subsets
distinct and makes it possible to replay a returned permutation on the original list.
The cost of a full permutation is the area under its uncovered-weight profile.
-/

public section

namespace Cslib.Algorithms.Lean.MinSumSetCover

open Finset
variable {ι α A : Type*} [DecidableEq ι] [DecidableEq α] [AddCommMonoid A]

/-- **Per-step charges after an arbitrary original prefix.** Before each next action,
charge its duration times the remaining uncovered weight. The state records the used
set IDs, not just the number of them.

Source: accounting form proved here for the weighted first-cover model of F. Happach and A. S.
Schulz, *Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum
Set Cover*, arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2). -/
@[expose] def charges (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) :
    Finset ι → List ι → List A
  | _,[] => []
  | S,j::l => (d j • residual F U w S) :: charges F U w d (insert j S) l

/-- **The prefix-cost difference is exactly the sum of subsequent charges.** Thus for
unit time steps the weighted sum of first positions is the sum of the weights still
waiting before each successive set. No subtraction or cancellation of weights is needed.

Source: derived here for the objective described by F. Happach and A. S. Schulz, *Approximation
Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*,
arXiv:2001.07011v1 (2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem charge_identity (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ)
    (L R : List ι) : prefixCost F U w d (L ++ R) = prefixCost F U w d L +
      (charges F U w d L.toFinset R).sum := by
  induction R generalizing L with
  | nil => simp [charges]
  | cons j R ih =>
    rw [show L ++ j::R = (L ++ [j]) ++ R by simp,ih,prefix_snoc]
    simp [charges,add_assoc]

/-- **Local exchange in a fixed order.** Swapping two adjacent IDs affects only their
two step charges. The common suffix contributes identically since the set of completed
IDs is the same. This formula does not assert that adjacent local improvements alone
find an optimum.

Source: exchange identity derived here for the objective of F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem exchange (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ)
    (L R : List ι) (a b : ι) :
    let r := residual F U w; let S := L.toFinset
    prefixCost F U w d (L ++ a::b::R) + (d b • r S + d a • r (insert b S)) =
    prefixCost F U w d (L ++ b::a::R) + (d a • r S + d b • r (insert a S)) := by
  simp only [charge_identity,charges,List.sum_cons,insert_comm b a]; ac_rfl


omit [DecidableEq ι] in
/-- **Once all nonzero weight is covered, further IDs add no cost.** In particular an
arbitrary suffix adds no cost to a covering prefix. To extend that prefix to a permutation
of an input family, its IDs must also be distinct and drawn from that family, as in
`early_stop_spec`. Coverage alone does not rule out repeated or foreign IDs.

Source: consequence of the first-hit objective of F. Happach and A. S. Schulz, *Approximation
Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*,
arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2); the stopping
equivalence is proved here. -/
theorem after_cover (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ)
    (q r : List ι) (cover : Covered F U w q) :
    prefixCost F U w d (q ++ r) = prefixCost F U w d q := by
  classical
  have zero (l : List ι) (sub : q ⊆ l) : residual F U w l.toFinset = 0 := by
    apply sum_eq_zero; intro x m
    obtain ⟨inU,absent⟩ := mem_filter.mp m
    by_contra nz; obtain ⟨i,mem,yes⟩ := cover x inU nz
    exact absent i (List.mem_toFinset.mpr (sub mem)) yes
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton l j ih =>
    rw [← List.append_assoc,prefix_snoc,ih,zero (q ++ l) (List.subset_append_left ..)]; simp

/-- **Optimality against early-stopping schedules.** Any nonrepeating sequence of input
IDs that has already covered the required weight can stop. Its literal cost still cannot
beat the minimum over full permutations. Conversely the solver itself gives such a
sequence; allowing early stopping does not improve the minimum.

Source: consequence proved here for the (weighted) first-cover objective in F. Happach and A. S.
Schulz, *Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum
Set Cover*, arXiv:2001.07011v1 (2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem early_stop_spec [LinearOrder A] [IsOrderedAddMonoid A] (F : ι → Finset α) (U : Finset α)
    (w : α → A) (d : ι → ℕ) (ids : List ι) {z} (ret : solve F U w d ids = some z) :
    IsLeast {c | ∃ l : List ι, l.Nodup ∧ l ⊆ ids ∧ objective F U w d l = some c} z.1 := by
  obtain ⟨valid,sound⟩ := solve_spec F U w d ids
  have accept := valid.mp (Option.isSome_iff_exists.mpr ⟨z,ret⟩)
  obtain ⟨perm,att,best⟩ := sound z ret
  refine ⟨⟨_,perm.nodup_iff.mpr accept.1,perm.subset,att⟩,?_⟩
  rintro c ⟨l,nd,sub,cost⟩
  let rest := ids.filter (fun j => decide (j ∉ l))
  have full : (l ++ rest).Perm ids := by
    apply (List.perm_ext_iff_of_nodup _ accept.1).mpr
    · intro x; simp only [List.mem_append,rest,List.mem_filter,decide_eq_true_eq]
      by_cases m : x ∈ l
      · simp [m,sub m]
      · simp [m]
    · refine List.nodup_append.mpr ⟨nd,accept.1.filter _,?_⟩
      intro a ma b mb eq; exact of_decide_eq_true (List.mem_filter.mp mb).2 (eq ▸ ma)
  have hit := (objective_defined F U w d l).mp (Option.isSome_iff_exists.mpr ⟨c,cost⟩)
  have both : Covered F U w (l ++ rest) := by
    intro x m nz; obtain ⟨j,h,e⟩ := hit x m nz; exact ⟨j,List.mem_append_left _ h,e⟩
  apply best.2; refine ⟨_,full,?_⟩
  rw [objective_eq _ _ _ _ _ both,after_cover _ _ _ _ _ _ hit,← objective_eq _ _ _ _ _ hit]
  exact cost

variable [LinearOrder A] [IsOrderedAddMonoid A]

/-- **Exact solution for an indexed list with unit action times.** Its output is an
order of `Fin sets.length`, not an order of distinct subset values. Thus identical sets
at different positions remain distinguishable in the certificate.

Source: static minimum-sum set cover in F. Happach and A. S. Schulz, *Approximation Algorithms
and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1
(2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2), with indexed sets as actions. -/
@[expose] def indexed (sets : List (Finset α)) (U : Finset α) (w : α → A) :=
  minimumSum (fun i : Fin sets.length => sets[i.val]) U w (List.finRange sets.length)

/-- **Sharp bound on the one-based first-cover objective.** The checked list solver
returns a value within the given budget exactly when some original index permutation
has a defined literal first-position objective within that budget. The equivalence also
applies to empty universes, duplicate sets and noncoverable inputs.

Source: verified here for the minimum-sum objective of F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem indexed_threshold (sets : List (Finset α)) (U : Finset α) (w : α → A) (bound : A) :
    let F := fun i : Fin sets.length => sets[i.val]; let ids := List.finRange sets.length
    (∃ z, indexed sets U w = some z ∧ z.1 ≤ bound) ↔
      ∃ q : List (Fin sets.length), q.Perm ids ∧
        ∃ c, objective F U w (fun _ => 1) q = some c ∧ c ≤ bound := by
  let ids := List.finRange sets.length; let F := fun i : Fin sets.length => sets[i.val]
  let d := fun _ : Fin sets.length => 1
  obtain ⟨accept,sound⟩ := solve_spec F U w d ids
  change (∃ z, solve F U w d ids = some z ∧ z.1 ≤ bound) ↔ _
  constructor
  · rintro ⟨z,ret,cmp⟩; obtain ⟨perm,att,_⟩ := sound _ ret; exact ⟨_,perm,_,att,cmp⟩
  · rintro ⟨q,perm,c,score,cmp⟩
    have covered := (objective_defined F U w d q).mp (Option.isSome_iff_exists.mpr ⟨c,score⟩)
    have full : Covered F U w ids := by
      intro x m pos; obtain ⟨j,h,yes⟩ := covered x m pos; exact ⟨j,perm.mem_iff.mp h,yes⟩
    obtain ⟨z,ret⟩ := Option.isSome_iff_exists.mp (accept.mpr ⟨List.nodup_finRange _,full⟩)
    exact ⟨z,ret,((sound z ret).2.2.2 ⟨q,perm,score⟩).trans cmp⟩

end Cslib.Algorithms.Lean.MinSumSetCover
