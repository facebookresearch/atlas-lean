/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.OneBlock
public import Mathlib.Data.Finset.Sort

/-!
# Boundary states for the consecutive-ones property

A row is its set of original column IDs. At a boundary with remaining columns `T`, a
row has started if some of its columns have already been used. If some of its columns
also remain, the next chosen column must belong to it. The history of the order inside
the prefix is otherwise irrelevant **if its choices obeyed the boundary rule at every step**.
The remaining set alone cannot certify an arbitrary supplied prefix. For a row marking 0 and 2,
`[0,1]` and `[1,0]` both leave `{2}`; appending 2 fails after the first but works after the second.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset List.OneBlock
variable {n : ℕ}

/-- **A row has a marked column outside the remaining set.** `Started T R` holds when some column of
`R` is not in `T`.

Source: defined here (subset boundary condition for a contiguous interval of ones). -/
def Started (T R : Finset (Fin n)) := ∃ z ∈ R, z ∉ T

-- Membership of the column in `T` is a separate condition in `valid_cons`; this predicate alone
-- does not ensure that the column is unused.
/-- **Row test for a proposed next column.** `Allows rows T x` holds when every row `R` that has a
column outside `T` and a column in `T` contains `x`.

Source: common contiguous-subset constraint; compare Wikipedia, *PQ tree*, introduction,
https://en.wikipedia.org/wiki/PQ_tree (model only). The boundary recurrence is proved here. -/
def Allows (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (x : Fin n) :=
  ∀ R ∈ rows, Started T R → (∃ y ∈ T, y ∈ R) → x ∈ R

instance (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (x : Fin n) :
    Decidable (Allows rows T x) := by unfold Allows Started; infer_instance

/-- **Suffix orders from a boundary.** `Valid rows T l` holds when `l` is an ordering of `T` and,
for each row `R`, the columns of `R` in `l` form an initial segment of `l` if `R` has a column
outside `T`, and form one block otherwise.

Source: defined here (list interval characterization with the set of already-used columns). -/
def Valid (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (l : List (Fin n)) :=
  l.Nodup ∧ l.toFinset = T ∧ ∀ R ∈ rows, Residual (Started T R) (· ∈ R) l

private theorem started_erase {T R : Finset (Fin n)} {x : Fin n} :
    Started (T.erase x) R ↔ Started T R ∨ x ∈ R := by
  simp only [Started,mem_erase]; grind

/-- **The admissibility test gives an exact one-column step.** `Valid rows T (x :: l)` holds exactly
when `x ∈ T`, `Allows rows T x` and `Valid rows (T.erase x) l`.

Source: `List.OneBlock.step` applied simultaneously to all rows. -/
theorem valid_cons (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (x : Fin n) (l) :
    Valid rows T (x::l) ↔ x ∈ T ∧ Allows rows T x ∧ Valid rows (T.erase x) l := by
  constructor
  · rintro ⟨nd,eq,good⟩; obtain ⟨fresh,sub⟩ := List.nodup_cons.mp nd
    have ins : insert x l.toFinset = T := by simpa using eq
    have mx : x ∈ T := ins ▸ mem_insert_self ..
    have small : l.toFinset = T.erase x := by rw [← ins,erase_insert (by simpa using fresh)]
    refine ⟨mx,?_,sub,small,?_⟩
    · intro R mr past future; apply ((step ..).mp (good R mr)).1 past
      obtain ⟨y,my,hit⟩ := future; exact ⟨y,List.mem_toFinset.mp (eq.symm ▸ my),hit⟩
    · intro R mr; rw [started_erase]; exact ((step ..).mp (good R mr)).2
  · rintro ⟨mx,allow,nd,small,good⟩
    have fresh : x ∉ l := by intro m; exact notMem_erase x T (small ▸ List.mem_toFinset.mpr m)
    have eq : (x::l).toFinset = T := by simp [small,insert_erase mx]
    refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,eq,?_⟩; intro R mr; apply (step ..).mpr
    refine ⟨?_,?_⟩
    · rintro past ⟨y,m,hit⟩; exact allow R mr past ⟨y,eq ▸ List.mem_toFinset.mpr m,hit⟩
    · have h := good R mr; rwa [started_erase] at h

/-- **Only the empty list is valid when nothing remains.** `Valid rows ∅ l` holds exactly when `l`
is empty.

Source: residual order definition at the terminal subset. -/
theorem valid_empty (rows : List (Finset (Fin n))) (l) : Valid rows ∅ l ↔ l = [] := by
  constructor
  · intro ok; simpa using ok.2.1
  · rintro rfl; simp [Valid,Residual,Initial,Block]

/-- **At the initial boundary validity is exactly the full permutation and positional interval
property.** `Valid rows univ l` holds exactly when `l` has no repeated entry, contains every column,
and in every row, whenever positions `i ≤ j ≤ k` of `l` hold columns of the row at `i` and `k`, the
column at `j` is also in the row.

Source: `List.OneBlock.block_iff` and the empty initial prefix. -/
theorem valid_univ (rows : List (Finset (Fin n))) (l) : Valid rows univ l ↔
    l.Nodup ∧ l.toFinset = univ ∧ ∀ R ∈ rows, ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i ∈ R → l.get k ∈ R → l.get j ∈ R := by simp [Valid,Residual,Started,block_iff]

end Cslib.Algorithms.Lean.ConsecutiveOnes
