/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Moves

/-!
# Cyclic indexing and anchoring a tour at a required service move

A closed walk has no distinguished beginning. If an original service ID occurs, cut
at one occurrence and rotate; connectivity, coverage and the total bill are unchanged.
This fixes a single service ID as the first move without reducing the feasible family
of tour costs.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.StackerCrane

/-- **Cover all marked moves, at least once.** Additional traversals of any marked or
unmarked ID are permitted; this is a condition on the realized walk, not a requirement
that its move list itself be a permutation.

Source: required-move coverage in `StackerCraneFeasible`. -/
def Covers {M : Catalog} (S : Finset (Id M)) (c : List (Id M)) := ∀ e ∈ S, e ∈ c

/-- **Closed walk covering every required ID**, before imposing a cost threshold.
This includes the empty tour when no service is required.

Source: endpoint form of the cyclic move-list predicate in `StackerCraneDefs`. -/
def Tour (M : Catalog) (S : Finset (Id M)) (c : List (Id M)) := (∃ v, Walk M v v c) ∧ Covers S c

-- The last-to-first join is checked even for a singleton; the empty list satisfies both
-- specifications.
/-- **Closed endpoint traces coincide with cyclic successor tests on the original list.** A list `c`
of moves is a closed walk exactly when, for every position `j`, the head of `c[j]` is the tail of
`c[(j + 1) mod |c|]`.

Source: equivalence to the literal indices used by `StackerCraneFeasible`, proved here. -/
theorem closed_iff_mod (M : Catalog) (c : List (Id M)) : (∃ s, Walk M s s c) ↔
    ∀ j (h : j < c.length), dst M c[j] =
      src M (c.get ⟨(j + 1) % c.length,Nat.mod_lt _ (by omega)⟩) := by
  cases c with
  | nil => simp [Walk]
  | cons e l =>
    have readRight (j : ℕ) (hj : j < (e::l).length) :
        (l.map (src M) ++ [src M e])[j]'(by simpa using hj) =
          src M ((e::l).get ⟨(j + 1) % (e::l).length,Nat.mod_lt _ (by simp)⟩) := by
      by_cases interior : j < l.length
      · rw [List.getElem_append_left (by simpa using interior),List.getElem_map]
        have ix : j+1 < (e::l).length := by simpa using interior
        simp only [List.get_eq_getElem,Nat.mod_eq_of_lt ix,List.getElem_cons_succ]
      · have last : j = l.length := by simp only [List.length_cons] at hj; omega
        subst j; simp [List.getElem_append_right]
    constructor
    · rintro ⟨s,ok⟩; obtain ⟨rfl,shift⟩ := List.cons.inj ok
      have atIndex {u v : List ℕ} (eq : u = v) (j) (hu : j < u.length) (hv : j < v.length) :
          u[j] = v[j] := by subst v; rfl
      intro j hj; rw [← readRight _ hj]
      have h := atIndex (u := (e::l).map (dst M)) (v := l.map (src M) ++ [src M e]) shift j
        (by simpa using hj) (by simpa using hj)
      simpa only [List.getElem_map] using h
    · intro links; refine ⟨src M e,congrArg (List.cons (src M e)) ?_⟩
      apply List.ext_getElem (by simp); intro j ha _
      have hj : j < (e::l).length := by simpa using ha
      exact (show (List.map (dst M) (e::l))[j] = _ by
        simpa only [List.getElem_map] using links j hj).trans (readRight j hj).symm

-- The prefix cut off from the original tour becomes its suffix, not discarded mileage.
/-- **Begin with any designated required ID at no cost.** If `c` is a closed walk traversing every
move of `S` and `a ∈ S`, then some walk `q` from the head of `a` to the tail of `a` traverses every
move of `S.erase a`, and `charge M (a :: q) = charge M c`.

Source: cyclic rotation and additive charge proved here. -/
theorem cut_at_service {M S c} (ok : Tour M S c) {a : Id M} (marked : a ∈ S) :
    ∃ q, Walk M (dst M a) (src M a) q ∧ Covers (S.erase a) q ∧ charge M (a::q) = charge M c := by
  obtain ⟨⟨v,run⟩,cov⟩ := ok
  obtain ⟨p,t,rfl⟩ := List.append_of_mem (cov a marked)
  obtain ⟨z,front,back⟩ := (walk_append _ _).mp run
  obtain ⟨atA,afterA⟩ := List.cons.inj back
  refine ⟨t++p,(walk_append _ _).mpr ⟨v,afterA,atA ▸ front⟩,?_,?_⟩
  · intro j m; obtain ⟨ne,mj⟩ := Finset.mem_erase.mp m; have h := cov j mj
    simp only [List.mem_append,List.mem_cons] at h ⊢; tauto
  · simp [charge,Nat.add_comm,Nat.add_left_comm]

end Cslib.Algorithms.Lean.StackerCrane
