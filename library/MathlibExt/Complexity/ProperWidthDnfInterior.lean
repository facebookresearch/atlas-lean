/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **The largest inner DNF of width less than $n$ removes exactly the isolated positive inputs.**
A term prescribes a pattern on a set of coordinates. If the set omits a bit, every matched
point belongs to a whole matched edge. Conversely all edges whose endpoints satisfy a given
predicate form an inner DNF of width strictly below $n$. It contains any other inner DNF of
that width. Exact representation therefore fails precisely at isolated accepting inputs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 4.1, p. 107, asks for a DNF of width at most n for every n-bit
predicate. For the bound on pivotal coordinates see Proposition 4.7, p. 95. In the present form:
choose a term satisfied by the accepted input; every pivotal coordinate is fixed by this term, so
their number is at most the width $w$. For $w = n-1$ some coordinate is not pivotal, which gives
the obstruction and the containment. The
edge DNF, and the fact that it computes exactly the accepting inputs with an accepting
neighbour, are derived here. -/
theorem proper_width_dnf_interior {n : ℕ} (P : BoolCube n → Prop) :
    let T := Finset (Fin n) × BoolCube n
    let eval := fun (D : Finset T) (x : BoolCube n) => ∃ t∈D,∀ j∈t.1,x j=t.2 j
    let narrow := fun D : Finset T => ∀ t∈D,t.1.card<n
    let U := fun x => P x ∧ ∃ i,P (flipCoord x i)
    (∃ D,narrow D ∧ eval D=U) ∧ (∀ D,narrow D → (∀ x,eval D x → P x) → ∀ x,eval D x → U x) ∧
      ((∃ D,narrow D ∧ eval D=P) ↔ ∀ x,P x → ∃ i,P (flipCoord x i)) := by
  classical
  intro T eval narrow U
  let D : Finset T := univ.filter fun t => ∃ i,t.1=univ.erase i ∧ P t.2 ∧ P (flipCoord t.2 i)
  have size : narrow D := by
    intro t ht; obtain ⟨i,e,_,_⟩ := (mem_filter.mp ht).2; rw [e,card_erase_of_mem (mem_univ i)]
    simp only [card_univ,Fintype.card_fin]; have := i.isLt; omega
  have maximal B (nb : narrow B) (sub : ∀ x,eval B x → P x) x (hx : eval B x) : U x := by
    refine ⟨sub x hx,?_⟩; obtain ⟨t,ht,sat⟩ := hx; have neq : t.1≠univ := by
      intro eq; have h := nb t ht; simp [eq] at h
    obtain ⟨i,miss⟩ : ∃ i,i∉t.1 := by by_contra! h; exact neq (eq_univ_of_forall h)
    exact ⟨i,sub _ ⟨t,ht,fun j hj =>
      (flipCoord_apply_of_ne x (show j≠i from fun e => miss (e ▸ hj))).trans (sat j hj)⟩⟩
  have sub x (hx : eval D x) : P x := by
    obtain ⟨t,ht,sat⟩ := hx; obtain ⟨i,eq,p0,p1⟩ := (mem_filter.mp ht).2
    have same j (ne : j≠i) : x j=t.2 j := sat j (eq ▸ mem_erase.mpr ⟨ne,mem_univ _⟩)
    by_cases e : x i=t.2 i
    · have v : x=t.2 := funext fun j => by by_cases h : j=i <;> simp_all
      rwa [v]
    · have v : x=flipCoord t.2 i := by
        funext j; by_cases h : j=i
        · subst j; rw [flipCoord_apply_self]; cases a : x i <;> cases b : t.2 i <;> simp_all
        · rw [flipCoord_apply_of_ne _ h,same j h]
      rwa [v]
  have repr : eval D=U := by
    funext x; apply propext; refine ⟨maximal D size sub x,?_⟩; rintro ⟨p0,i,p1⟩
    exact ⟨(univ.erase i,x),mem_filter.mpr ⟨mem_univ _,i,rfl,p0,p1⟩,fun _ _ => rfl⟩
  refine ⟨⟨D,size,repr⟩,maximal,⟨?_,?_⟩⟩
  · rintro ⟨B,nb,eq⟩ x px; have incl : ∀ y,eval B y → P y := by rw [eq]; simp
    exact (maximal B nb incl x (eq ▸ px)).2
  · intro cover; refine ⟨D,size,repr.trans ?_⟩; funext x
    exact propext ⟨And.left,fun h => ⟨h,cover x h⟩⟩

end BooleanCube
