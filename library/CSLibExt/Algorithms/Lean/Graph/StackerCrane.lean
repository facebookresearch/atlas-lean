/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Layers

/-!
# Exact mixed-graph stacker-crane tours

Fix one required service as the first move and optimize its return path by subsets of
remaining services. The connector matrix is built once, and paths on the induced
service-order problem expand back to actual original move IDs. The empty service set
has the empty tour of cost zero, including in an empty or disconnected graph.
-/

public section
namespace Cslib.Algorithms.Lean.StackerCrane
open Finset
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

/-- **Minimum-charge closed walk servicing a specified subset of original moves.**
Anchoring removes only the arbitrary choice of a tour's starting point. A connector
may traverse a required arc in its specified direction, even if that ID was or will be
designated as a service elsewhere.

Source: directed connector and service-order reduction developed here. -/
def route (M : Catalog) (S : Finset (Id M)) : Option (List (Id M)) :=
  if h : S.Nonempty then
    let a := S.min' h; let D := closure M
    (continuation M (fun i j => D[j.val][i.val]) a (S.erase a) a).map (a :: ·)
  else some []

/-- **Exact original-move optimum for arbitrary services.** Every list returned by `route M S` is a
closed walk traversing every move of `S`, and for every such closed walk `route M S` returns a list
of no larger charge; in particular `route M S = none` exactly when there is no such closed walk.

Source: proved here by expanding the anchored service states and rotating competitors. -/
theorem route_spec (M : Catalog) (S : Finset (Id M)) : Best (Tour M S) (route M S) := by
  rw [route]; split
  next ne =>
    let a := S.min' ne; have mark : a ∈ S := min'_mem ..
    have spec := continuation_spec (closure_spec M) a (S.erase a) a
    constructor
    · intro c ret; obtain ⟨q,found,rfl⟩ := Option.map_eq_some_iff.mp ret
      obtain ⟨walk,cov⟩ := spec.1 q found
      refine ⟨⟨src M a,congrArg (List.cons (src M a)) walk⟩,?_⟩
      intro j mj; by_cases eq : j = a
      · simp [eq,a]
      · exact .tail _ (cov j (mem_erase.mpr ⟨eq,mj⟩))
    · intro c tour; obtain ⟨q,ok,cov,bill⟩ := cut_at_service tour mark
      obtain ⟨r,ret,le⟩ := spec.2 q ⟨ok,cov⟩
      refine ⟨a::r,by change Option.map _ _ = _; rw [ret]; rfl,?_⟩
      rw [← bill]; exact Nat.add_le_add_left le _
  next no =>
    obtain rfl := not_nonempty_iff_eq_empty.mp no
    refine ⟨?_,fun _ _ => ⟨_,rfl,Nat.zero_le _⟩⟩; rintro _ eq; cases eq
    exact ⟨⟨0,rfl⟩,by simp [Covers]⟩

/-- **The mandatory original indices are exactly the directed prefix of `moves`.**
The two permitted orientations of an undirected edge lie later in the list and are
available for travel but not mandatory.

Source: `moves` and the strict prefix test in `StackerCraneFeasible`. -/
@[expose] def required (i : StackerCraneInstance) : Finset (Id (moves i)) :=
  univ.filter (fun e => e.val < i.2.1.length)

/-- **Solve the existing mixed-graph instance and return its optimum and move list.**
The optimization ignores the decision budget; costs are sums over traversals, not sets.
This uses the repository's at-least-once model. It makes no assumption that directed
requests have prices equal to undirected shortest-path distances.

Source: `CSLibExt/Complexity/NPComplete/StackerCraneDefs.lean`. For the related
exactly-once model see Y. Chen, K. Shi and C. Xu, *An Optimal Algorithm for the Stacker
Crane Problem on Fixed Topologies*, §2, Problem 1, p. 2, https://arxiv.org/abs/2410.06764v2.
The algorithm and proofs here are not their fixed-topology result. -/
def solve (i : StackerCraneInstance) : Option (ℕ × List (Fin (moves i).length)) :=
  (route (moves i) (required i)).map (fun c => (charge (moves i) c,c))

-- Comparison is against arbitrary-length closed walks, including walks that use some directed arc
-- more than once.
/-- **Replay, charge equality and global leastness for the returned walk.** If
`solve i = some (v, c)`, then `c` is a closed walk over the moves of `i` traversing every required
move, its charge is `v`, and `v` is the least charge of such a closed walk.

Source: exactness of the solver proved here for the existing stacker-crane definition. -/
theorem solve_spec {i : StackerCraneInstance} {v c} (h : solve i = some (v, c)) :
    Tour (moves i) (required i) c ∧ charge (moves i) c = v ∧
      IsLeast {t | ∃ p, Tour (moves i) (required i) p ∧ charge (moves i) p = t} v := by
  obtain ⟨q,ret,pair⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have spec := route_spec (moves i) (required i); have ok := spec.1 _ ret
  refine ⟨ok,rfl,⟨_,ok,rfl⟩,?_⟩; rintro _ ⟨p,tour,rfl⟩
  obtain ⟨r,found,le⟩ := spec.2 _ tour; rw [ret,Option.some.injEq] at found; rwa [← found] at le

-- This is the literal cyclic, indexed, at-least-once predicate. The optimization and the budget
-- comparison are separate from input well-formedness checks.
/-- **Exact decision threshold for the pre-existing `StackerCraneFeasible`.**
`StackerCraneFeasible i` holds exactly when `solve i = some (v, c)` for some `v` at most the bound
of `i` and some `c`.

Source: threshold equivalence proved here by `closed_iff_mod` and `route_spec`. -/
theorem threshold_iff (i : StackerCraneInstance) :
    (∃ v c, solve i = some (v,c) ∧ v ≤ i.2.2.2) ↔ StackerCraneFeasible i := by
  constructor
  · rintro ⟨v,c,ret,le⟩; obtain ⟨⟨closed,cover⟩,bill,_⟩ := solve_spec ret
    refine ⟨c,(closed_iff_mod ..).mp closed,?_,bill.trans_le le⟩
    intro j mark; exact cover j (mem_filter.mpr ⟨mem_univ _,mark⟩)
  · rintro ⟨c,cyclic,marks,cheap⟩
    have ok : Tour (moves i) (required i) c := ⟨(closed_iff_mod ..).mpr cyclic,
      fun j m => marks j (mem_filter.mp m).2⟩
    obtain ⟨r,found,best⟩ := (route_spec ..).2 c ok
    exact ⟨_,r,by simp [solve,found],best.trans cheap⟩

end Cslib.Algorithms.Lean.StackerCrane
