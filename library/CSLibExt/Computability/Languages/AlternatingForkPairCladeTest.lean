/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Basic
public import CSLibExt.Computability.Languages.ParseFrontierCutIncidence
import Mathlib.Tactic

/-! # Recognizing clades from the parity of the separating fork -/

@[expose] public section
namespace ForkClade

/- **An ordered full binary shape distinguishes leaf positions without needing a label alphabet.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parses. We use `TreeFrontier.Shape`. -/
open TreeFrontier (Shape)

/-- **A leaf position chooses exactly one branch at each fork on its path.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parses. The tip indexing is local. Defined here. -/
def Tip : Shape → Type
  | .leaf => Unit | .fork a b => Tip a ⊕ Tip b

private def tip : (t : Shape) → Tip t
  | .leaf => () | .fork a _ => Sum.inl (tip a)

/-- **A pair reads the bit of its first separating fork, toggling the bit on descent.**
The diagonal value at a single leaf is immaterial for an outside-versus-inside test.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary forks. The parity observation is local. Defined here. -/
def pair : (t : Shape) → Bool → Tip t → Tip t → Bool
  | .leaf,b,_,_ => b
  | .fork a _,b,.inl x,.inl y => pair a (!b) x y
  | .fork _ c,b,.inr x,.inr y => pair c (!b) x y
  | .fork _ _,b,.inl _,.inr _ => b | .fork _ _,b,.inr _,.inl _ => b

/-- **A clade consists of all tips of one subtree, with the whole tree allowed.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
subparses. This constituent-set predicate is local. Defined here. -/
def Clade : (t : Shape) → Set (Tip t) → Prop
  | .leaf,S => S=Set.univ
  | .fork a b,S => S=Set.univ ∨ ((∀ y : Tip b,Sum.inr y ∉ S) ∧ Clade a (Sum.inl ⁻¹' S)) ∨
      ((∀ x : Tip a,Sum.inl x ∉ S) ∧ Clade b (Sum.inr ⁻¹' S))

private theorem bridge (t : Shape) (v : Bool) (S : Set (Tip t)) (i j : Tip t) (out : i ∉ S)
    (ins : j ∈ S) : ∃ u ∉ S,∃ w ∈ S,pair t v u w=v := by
  cases t with
  | leaf => have e : i=j := Subsingleton.elim (α:=Unit) ..; exact (out (e ▸ ins)).elim
  | fork a b =>
    change Tip a ⊕ Tip b at i j; cases i with
    | inl i => cases j with
      | inl j => by_cases m : Sum.inr (tip b) ∈ S
                 · exact ⟨_,out,_,m,rfl⟩
                 · exact ⟨_,m,_,ins,rfl⟩
      | inr j => exact ⟨_,out,_,ins,rfl⟩
    | inr i => cases j with
      | inr j => by_cases m : Sum.inl (tip a) ∈ S
                 · exact ⟨_,out,_,m,rfl⟩
                 · exact ⟨_,m,_,ins,rfl⟩
      | inl j => exact ⟨_,out,_,ins,rfl⟩

/-- **The nonempty sets indistinguishable to every outside leaf are precisely the clades.**
Only one bit per pair of distinct named tips is supplied, not a distance or a fork
address. The root bit may have either value. The test recovers every constituent
as a leaf set; it does not determine which child of a recovered fork is left.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary parse structure. The clade test from alternating bits is local. Proved here. -/
theorem recognize (t : Shape) (v : Bool) (S : Set (Tip t)) :
    Clade t S ↔ S.Nonempty ∧ ∀ i ∉ S,∀ j ∈ S,∀ k ∈ S,pair t v i j=pair t v i k := by
  induction t generalizing v with
  | leaf => constructor
            · rintro rfl; exact ⟨⟨(),trivial⟩,fun _ m => (m trivial).elim⟩
            · rintro ⟨⟨i,m⟩,_⟩; apply Set.eq_univ_iff_forall.mpr; intro j
              have eq : j=i := Subsingleton.elim (α:=Unit) ..; exact eq ▸ m
  | fork a b ha hb =>
    let L : Set (Tip a) := Sum.inl ⁻¹' S; let R : Set (Tip b) := Sum.inr ⁻¹' S
    constructor
    · rintro (rfl|⟨empty,sub⟩|⟨empty,sub⟩)
      · exact ⟨⟨Sum.inl (tip a),trivial⟩,fun _ m => (m trivial).elim⟩
      · obtain ⟨⟨u,um⟩,same⟩ := (ha (!v) L).1 sub; refine ⟨⟨.inl u,um⟩,?_⟩
        intro i out j jm k km; cases j with
        | inr z => exact (empty z jm).elim
        | inl z => cases k with
          | inr w => exact (empty w km).elim
          | inl w => cases i with
            | inl o => exact same o out z jm w km
            | inr o => rfl
      · obtain ⟨⟨u,um⟩,same⟩ := (hb (!v) R).1 sub; refine ⟨⟨.inr u,um⟩,?_⟩
        intro i out j jm k km; cases j with
        | inl z => exact (empty z jm).elim
        | inr z => cases k with
          | inl w => exact (empty w km).elim
          | inr w => cases i with
            | inr o => exact same o out z jm w km
            | inl o => rfl
    · rintro ⟨ne,same⟩; by_cases l : L.Nonempty <;> by_cases r : R.Nonempty
      · left; apply Set.eq_univ_iff_forall.mpr; intro u; change Tip a ⊕ Tip b at u; cases u with
        | inl u => by_contra no; obtain ⟨j,jm⟩ := l
                   obtain ⟨o,om,w,wm,e⟩ := bridge a (!v) L u j no jm; obtain ⟨k,km⟩ := r
                   have h := same (.inl o) om (.inl w) wm (.inr k) km
                   change pair a (!v) o w=v at h; rw [e] at h; cases v <;> contradiction
        | inr u => by_contra no; obtain ⟨j,jm⟩ := r
                   obtain ⟨o,om,w,wm,e⟩ := bridge b (!v) R u j no jm; obtain ⟨k,km⟩ := l
                   have h := same (.inr o) om (.inr w) wm (.inl k) km
                   change pair b (!v) o w=v at h; rw [e] at h; cases v <;> contradiction
      · exact Or.inr (Or.inl ⟨fun y m => r ⟨y,m⟩,(ha (!v) L).2 ⟨l,
          fun i im j jm k km => same (Sum.inl i) im (Sum.inl j) jm (Sum.inl k) km⟩⟩)
      · exact Or.inr (Or.inr ⟨fun x m => l ⟨x,m⟩,(hb (!v) R).2 ⟨r,
          fun i im j jm k km => same (Sum.inr i) im (Sum.inr j) jm (Sum.inr k) km⟩⟩)
      · obtain ⟨i,im⟩ := ne; change Tip a ⊕ Tip b at i; cases i with
        | inl u => exact (l ⟨u,im⟩).elim | inr u => exact (r ⟨u,im⟩).elim

end ForkClade
