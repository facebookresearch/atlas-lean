/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StackerCraneDefs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Replaying mixed-graph move IDs

Use the actual move list from the stacker-crane definition: a directed arc has only
its prescribed orientation, an undirected edge has two moves. Repeated moves retain
their IDs and are charged for every occurrence, including repetitions of required arcs.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.StackerCrane

/-- **Catalog of oriented move occurrences** with tail, head and nonnegative length.
The same tuple may occur twice without identifying the two positions.

Source: type of `moves` in `CSLibExt/Complexity/NPComplete/StackerCraneDefs.lean`. -/
abbrev Catalog := List (ℕ × ℕ × ℕ)

/-- **One original move ID.** A replay is a list of these positions, not just vertices.

Source: index representation of `StackerCraneFeasible` in the existing definitions. -/
abbrev Id (M : Catalog) := Fin M.length

/-- **Initial vertex of an indexed oriented move.**

Source: the existing stacker-crane move triple. -/
def src (M : Catalog) (e : Id M) := M[e.val].1

/-- **Final vertex of an indexed oriented move.**

Source: the existing stacker-crane move triple. -/
def dst (M : Catalog) (e : Id M) := M[e.val].2.1

/-- **Charge for every traversal, with multiplicity.**

Source: the sum of move lengths in `StackerCraneFeasible`. -/
def charge (M : Catalog) (c : List (Id M)) := (c.map (fun e => M[e.val].2.2)).sum

/-- **Walk from `s` to `t` replaying exactly the given list of IDs.** Equality of the
two shifted vertex traces checks the initial vertex, every join and the terminal vertex.
An empty connector is legal exactly when `s=t`.

Source: endpoint form of the move-continuity condition, defined here. -/
def Walk (M : Catalog) (s t : ℕ) (c : List (Id M)) := s :: c.map (dst M) = c.map (src M) ++ [t]

-- This works for an empty prefix or suffix as well.
/-- **Splitting a walk at an occurrence boundary.** `p ++ q` is a walk from `s` to `t` if and only
if, for some vertex `v`, `p` is a walk from `s` to `v` and `q` is a walk from `v` to `t`.

Source: direct induction on the endpoint traces here. -/
theorem walk_append {M s t} (p q : List (Id M)) : Walk M s t (p++q) ↔
    ∃ v, Walk M s v p ∧ Walk M v t q := by
  induction p generalizing s with
  | nil => simp [Walk]
  | cons e p ih =>
    have step (u v) (l : List (Id M)) : Walk M u v (e::l) ↔ u = src M e ∧ Walk M (dst M e) v l := by
      simp [Walk]
    simp only [List.cons_append,step,ih]; grind

/-- **The bill is additive under concatenation.** In particular, an optional connector
which traverses a required arc again incurs the same move charge again.

Source: list sum under append. -/
theorem charge_append (M : Catalog) (p q : List (Id M)) :
    charge M (p++q) = charge M p + charge M q := by simp [charge]

-- If a move occurs twice, discard the excursion ending just before its later copy. With the bound
-- on duplicate-free lists, a cheapest connector can be sought among walks of at most the number of
-- move IDs, even with zero-cost cycles. This pruning applies to deadheading between service events,
-- not to an entire service tour.
/-- **Removing repeated moves gives a no-more-expensive connector.** Every walk `c` from `s` to `t`
can be replaced by a walk from `s` to `t` with no repeated move and charge at most that of `c`.

Source: nonnegative cycle deletion proved here on lists of original IDs. -/
theorem shorten {M s t c} (h : Walk M s t c) : ∃ q, Walk M s t q ∧ q.Nodup ∧
    charge M q ≤ charge M c := by
  induction c generalizing s with
  | nil => exact ⟨[],h,.nil,le_rfl⟩
  | cons e c ih =>
    obtain ⟨start,tail⟩ := List.cons.inj h
    obtain ⟨q,ok,nd,le⟩ := ih tail
    by_cases repeats : e ∈ q
    · obtain ⟨a,b,rfl⟩ := List.append_of_mem repeats
      obtain ⟨v,_,run⟩ := (walk_append _ _).mp ok
      have last := (List.cons.inj run).2
      refine ⟨e::b,congrArg₂ List.cons start last,nd.of_append_right,?_⟩
      rw [charge_append] at le
      simp only [charge,List.map_cons,List.sum_cons] at le ⊢; omega
    · refine ⟨e::q,congrArg₂ List.cons start ok,List.nodup_cons.mpr ⟨repeats,nd⟩,?_⟩
      simpa [charge] using Nat.add_le_add_left le M[e.val].2.2

end Cslib.Algorithms.Lean.StackerCrane
