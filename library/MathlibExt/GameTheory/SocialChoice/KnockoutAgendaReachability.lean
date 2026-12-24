/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Possible champions of binary knockout agendas -/

@[expose] public section
namespace MathlibExt.GameTheory.KnockoutAgendaReachability

open Finset Relation

/-- **A legal knockout bracket with a specified champion.** A leaf is a single entrant.
Joining two brackets with disjoint entrant sets gives one final comparison between their
champions. Its winner must have a permitted edge to its opponent in the pairwise relation.
The children may be ordered freely, so the winner is placed on the left by convention. No
balance or equal-depth condition is imposed. Ties may give edges in both directions; a pair
with no permitted edge cannot be a final match.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, considers pairwise victories.
This unrestricted agenda predicate is defined here. -/
inductive Wins {I : Type*} [DecidableEq I] (E : I → I → Prop) : Finset I → I → Prop where
  | leaf (i : I) : Wins E {i} i
  | join {S T i j} : Wins E S i → Wins E T j → Disjoint S T → E i j → Wins E (S ∪ T) i

private theorem reaches {I : Type*} [DecidableEq I] {E : I → I → Prop} {S i} (w : Wins E S i) :
    ∀ j ∈ S, ReflTransGen E i j := by
  induction w with
  | leaf i => intro j hj; obtain rfl := mem_singleton.mp hj; exact .refl
  | join l r dis edge il ir =>
    intro j hj; rcases mem_union.mp hj with x|x
    · exact il j x
    · exact (ReflTransGen.single edge).trans (ir j x)

private theorem graft {I : Type*} [DecidableEq I] {E : I → I → Prop} {S i} (w : Wins E S i) :
    ∀ u ∈ S, ∀ v ∉ S, E u v → Wins E (insert v S) i := by
  induction w with
  | leaf i =>
    intro u h v no edge; obtain rfl := mem_singleton.mp h
    have win := Wins.join (Wins.leaf u) (Wins.leaf v) (by simpa [ne_comm] using no) edge
    have e : insert v {u} = ({u} ∪ {v} : Finset _) := by ext j; simp [or_comm]
    rw [e]; exact win
  | @join S T i j l r dis edge il ir =>
    intro u h v no e
    have absent := Finset.notMem_union.mp no
    rcases mem_union.mp h with a|b
    · have win := Wins.join (il u a v absent.1 e) r
        (Finset.disjoint_insert_left.mpr ⟨absent.2, dis⟩) edge
      simpa using win
    · have win := Wins.join l (ir u b v absent.2 e)
        (Finset.disjoint_insert_right.mpr ⟨absent.1, dis⟩) edge
      simpa using win

/-- **Reachability characterizes all possible champions.** On a finite set of entrants, a
candidate can win a legal binary knockout agenda using each entrant once exactly when there
is a directed path from that candidate to every entrant along permitted wins. A path of
length zero is allowed. In particular a champion need not win directly against everyone,
but a candidate unable to reach even one entrant has no winning agenda. The edge relation
need not be transitive, complete or antisymmetric.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, discusses the Condorcet criterion.
The unrestricted bracket reachability equivalence is proved here. -/
theorem champion {I : Type*} [Fintype I] [DecidableEq I] (E : I → I → Prop) (i : I) :
    Wins E univ i ↔ ∀ j, ReflTransGen E i j := by
  classical
  refine ⟨fun w j => reaches w j (mem_univ _), ?_⟩; intro all
  let F := univ.powerset.filter (fun S => Wins E S i ∧ i ∈ S)
  have init : {i} ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),.leaf i, by simp⟩
  obtain ⟨S, mem, top⟩ := exists_max_image F Finset.card ⟨_, init⟩
  obtain ⟨w, inside⟩ := (mem_filter.mp mem).2
  have closed (u v : I) (a : u ∈ S) (edge : E u v) : v ∈ S := by
    by_contra no; have next := graft w u a v no edge
    have m : insert v S ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _), next, mem_insert_of_mem inside⟩
    have h := top _ m; rw [card_insert_of_notMem no] at h; omega
  have full : S=univ := by
    apply eq_univ_of_forall; intro j; have path := all j
    induction path with
    | refl => exact inside
    | tail _ e ih => exact closed _ _ ih e
  exact full ▸ w

/-- **Unbeaten source regions have no outside champion.** Suppose a nonempty set $C$ cannot
be entered along an edge from outside. Then any full-agenda champion belongs to $C$. If in
addition a member $u$ reaches everyone, precisely the candidates mutually reachable with
$u$ can be champions. This permits nontrivial cycles even though a bracket itself has none.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, concerns pairwise winning.
The source-region and mutual reachability conclusions are proved here. -/
theorem source_region {I : Type*} [Fintype I] [DecidableEq I] (E : I → I → Prop) (C : Finset I)
    (ne : C.Nonempty) (closed : ∀ i j, E i j → j ∈ C → i ∈ C) :
    (∀ w, Wins E univ w → w ∈ C) ∧ ∀ u, (∀ j, ReflTransGen E u j) → ∀ v,
      (Wins E univ v ↔ ReflTransGen E u v ∧ ReflTransGen E v u) := by
  constructor
  · intro w h; obtain ⟨k, hk⟩ := ne; have path := (champion E w).1 h k
    induction path with
    | refl => exact hk
    | tail _ e ih => exact ih (closed _ _ e hk)
  · intro u hu v; rw [champion]; exact ⟨fun h => ⟨hu v, h u⟩, fun h j => h.2.trans (hu j)⟩

end MathlibExt.GameTheory.KnockoutAgendaReachability
