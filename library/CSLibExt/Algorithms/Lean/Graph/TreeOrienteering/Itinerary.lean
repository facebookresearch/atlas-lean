/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Cuts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto

/-!
# Combining original-edge itineraries

The walk through a child containing the terminal ends there, possibly at the child's root. Every
other child that is entered must be traversed closed. In particular an optional right excursion
precedes departure from the root toward a terminal in the left child.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TreeOrienteering

open Finset Cslib.Algorithms.Lean.TreeOrienteering.Tree

/-- **Recorded itinerary.** Keep travel time, total prize, and the list of subsequent
original vertices. The starting root is implicit and is included in the prize calculation.

Source: representation here for the cost and distinct-vertex profit in Buchin et al.,
[§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2). -/
structure Trip where
  /-- **Total travel length.** Sum the length of every traversal, including return crossings.

Source: cost and visit convention of Buchin et al.,
[§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2). -/
  cost : ℕ
  /-- **Total distinct prize.** Each visited original vertex contributes once, including the start.

Source: cost and visit convention of Buchin et al.,
[§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2). -/
  gain : ℕ
  /-- **Subsequent vertices of the walk.** Begin at the implicit root and allow repeated labels.

Source: cost and visit convention of Buchin et al.,
[§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2). -/
  stops : List ℕ
  deriving Repr, DecidableEq, BEq

/-- **Local terminal.** If the required endpoint is absent, this component must end back
at its root in order to rejoin the rest of the route.

Source: subtree invariant proved here for the walk model in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
def dest (A : Tree) (t : ℕ) := if t ∈ A.verts then t else A.root

/-- **Realized cost and reward.** The output follows original tree edges to its local
terminal and its reward equals the sum over distinct visited labels, not over visits.

Source: Buchin et al., [§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2), for reward;
we additionally require an exact endpoint and witness. -/
def Realizes (A : Tree) (p : ℕ → ℕ) (t : ℕ) (u : Trip) :=
  A.Route A.root u.stops (dest A t) u.cost ∧ u.gain = ∑ x ∈ seen A.root u.stops, p x

private theorem liftRoute {A B : Tree} (f : ∀ x c y, A.Step x c y → B.Step x c y)
    {x z c l} (r : A.Route x l z c) : B.Route x l z c := by
  induction r with
  | stay => exact .stay _
  | move e _ ih => exact .move (f _ _ _ e) ih

private theorem leftRoute {A B : Tree} {w x z c l} (r : A.Route x l z c) :
    (A.graft w B).Route x l z c :=
  liftRoute (A := A) (B := A.graft w B) (fun _ _ _ h => Or.inl h) r

private theorem rightRoute {A B : Tree} {w x z c l} (r : B.Route x l z c) :
    (A.graft w B).Route x l z c :=
  liftRoute (A := B) (B := A.graft w B) (fun _ _ _ h => Or.inr (.inl h)) r

/-- **Bridge join of two tours.** For a terminal in the new child, finish the closed
left itinerary and cross once. Otherwise visit the new child, return, and only then
execute the left itinerary. The latter may be open or closed.

Source: constructed here for original-edge walks as in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
def join (A B : Tree) (w t : ℕ) (a b : Trip) : Trip :=
  if t ∈ B.verts then ⟨a.cost + b.cost + w, a.gain + b.gain, a.stops ++ B.root::b.stops⟩
  else ⟨a.cost + b.cost + 2*w, a.gain + b.gain, B.root :: (b.stops ++ A.root::a.stops)⟩

/-- **A skipped branch needs no detour.** This is possible when the terminal does not
lie in that branch.

Source: proved here for the original-edge model in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem skip_ok {A B : Tree} {w t p a} (away : t ∉ B.verts) (h : Realizes A p t a) :
    Realizes (A.graft w B) p t a := by
  have eq : dest (A.graft w B) t = dest A t := by simp [dest,verts,root,away]
  exact ⟨eq ▸ leftRoute h.1,h.2⟩

/-- **The joined itinerary realizes the computed sum, without double-counting.**
The two components have disjoint original labels, and every crossing uses their actual
root edge at its given length.

Source: proved here for the distinct-prize walk objective of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem join_ok {A B : Tree} {w t p a b} (dis : Disjoint A.verts B.verts)
    (ha : Realizes A p t a) (hb : Realizes B p t b) :
    Realizes (A.graft w B) p t (join A B w t a b) := by
  obtain ⟨ar,ag⟩ := ha; obtain ⟨br,bg⟩ := hb
  have d := dis.mono (ar.support A.root_mem).1 (br.support B.root_mem).1
  have sum := sum_union (f := p) d
  have go : (A.graft w B).Step A.root w B.root := Or.inr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩)
  have back : (A.graft w B).Step B.root w A.root := Or.inr (.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩)
  have eq (x y : ℕ) (l r : List ℕ) : seen x (l ++ y::r) = seen x l ∪ seen y r := by
    ext i; simp [seen]; tauto
  by_cases inside : t ∈ B.verts
  · have out := disjoint_left.mp dis.symm inside
    rw [show dest A t = A.root by simp [dest,out]] at ar
    rw [show dest B t = t by simp [dest,inside]] at br
    have path := (leftRoute ar).append (.move go (rightRoute br))
    have cost : a.cost + (w+b.cost) = a.cost+b.cost+w := by omega
    rw [cost] at path; refine ⟨?_,?_⟩
    · simpa [join,dest,verts,root,inside] using path
    · simpa [join,inside,root,eq,ag,bg] using sum.symm
  · rw [show dest B t = B.root by simp [dest,inside]] at br
    have path := Route.move go ((rightRoute br).append (.move back (leftRoute ar)))
    have cost : w + (b.cost + (w + a.cost)) = a.cost + b.cost + 2*w := by omega
    rw [cost] at path; refine ⟨?_,?_⟩
    · simpa [join,dest,verts,root,inside] using path
    · have same : seen A.root (B.root :: (b.stops ++ A.root::a.stops)) =
          seen A.root a.stops ∪ seen B.root b.stops := by ext i; simp [seen]; tauto
      simpa [join,inside,root,same,ag,bg] using sum.symm

end Cslib.Algorithms.Lean.TreeOrienteering
