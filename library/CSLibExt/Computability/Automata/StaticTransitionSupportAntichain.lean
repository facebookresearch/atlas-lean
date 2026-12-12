/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! # Static edge-retention certificates for one NFA input -/

@[expose] public section
namespace StaticRuns
open Finset

/-- **A static mask restricts each transition identically at every occurrence of its letter.**
Each edge identity consists of the source state, letter and destination state. Keeping an
edge never adds a transition absent from the original automaton.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
nondeterministic runs, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
nondeterministic transitions. Defined here. -/
def masked {A Q : Type*} (M : NFA A Q) (K : Finset (Q × A × Q)) : NFA A Q :=
  {M with step := fun q a => {r | r ∈ M.step q a ∧ (q,a,r) ∈ K}}

/-- **Only inclusion-minimal supports are retained from a finite candidate family.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
nondeterministic runs, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
existential run acceptance. Defined here. -/
def prune {E : Type*} [DecidableEq E] (F : Finset (Finset E)) : Finset (Finset E) :=
  F.filter (fun S => ∀ T ∈ F,T ⊆ S → S=T)

/-- **A suffix family contains the minimal static permissions allowing an accepting continuation.**
At a legal first edge, adjoining its identity incurs no second copy if it already occurs
in the continuation. Supports are minimized at each state and suffix.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
nondeterministic runs, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
stepwise acceptance. Defined here. -/
def family {A Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    (M : NFA A Q) [DecidablePred (· ∈ M.accept)] [∀ q a, DecidablePred (· ∈ M.step q a)] :
    List A → Q → Finset (Finset (Q × A × Q))
  | [],q => if q ∈ M.accept then {∅} else ∅
  | a::s,q => prune ((univ.filter (fun r => r ∈ M.step q a)).biUnion
      (fun r => (family M s r).image (insert (q,a,r))))

/-- **The pruned family is the unique antichain representing all static retention verdicts.**
From a given start state the masked NFA accepts exactly when the kept edge set contains
one full support. No proper superset of another member is needed, and any other family
with both properties has exactly the same members. An accepted empty word needs no edge.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
nondeterministic runs, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
acceptance by some run. Proved here. -/
theorem certificates {A Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A] (M : NFA A Q)
    [DecidablePred (· ∈ M.accept)] [∀ q a, DecidablePred (· ∈ M.step q a)] (w : List A) (q : Q) :
    let pass := fun (K : Finset (Q × A × Q)) => ∃ r ∈ (masked M K).evalFrom {q} w,r ∈ M.accept
    let law := fun (F : Finset (Finset (Q × A × Q))) =>
      (∀ K,pass K ↔ ∃ S ∈ F,S ⊆ K) ∧ ∀ S ∈ F,∀ T ∈ F,T ⊆ S → S=T
    law (family M w q) ∧ ∀ F,law F → F=family M w q := by
  classical
  intro pass law
  have hit (F : Finset (Finset (Q × A × Q))) (K : Finset (Q × A × Q)) :
      (∃ S ∈ prune F,S ⊆ K) ↔ ∃ S ∈ F,S ⊆ K := by
    constructor
    · rintro ⟨s,h,m⟩; exact ⟨s,(mem_filter.mp h).1,m⟩
    · rintro ⟨s,h,m⟩; let U :=
  F.filter (· ⊆ K)
      obtain ⟨t,tm,min⟩ := exists_min_image U Finset.card ⟨s,mem_filter.mpr ⟨h,m⟩⟩
      obtain ⟨tf,tk⟩ := mem_filter.mp tm; refine ⟨t,mem_filter.mpr ⟨tf,?_⟩,tk⟩
      intro v vf vt
      exact (eq_of_subset_of_card_le vt (min v (mem_filter.mpr ⟨vf,vt.trans tk⟩))).symm
  have exactF (s : List A) (x : Q) (K) : (∃ r ∈ (masked M K).evalFrom {x} s,r ∈ M.accept) ↔
      ∃ T ∈ family M s x,T ⊆ K := by
    induction s generalizing x with
    | nil => by_cases h : x ∈ M.accept <;> simp [family,h]
    | cons a s ih => rw [NFA.evalFrom_cons,NFA.stepSet_singleton,family,hit]
                     simp only [mem_biUnion,mem_image,mem_filter,mem_univ,true_and]
                     constructor
                     · rintro ⟨r,run,ok⟩
                       obtain ⟨y,⟨edge,keep⟩,rest⟩ := NFA.mem_evalFrom_iff_exists.mp run
                       obtain ⟨T,m,sub⟩ := (ih y).1 ⟨r,rest,ok⟩
                       exact ⟨_,⟨y,edge,T,m,rfl⟩,insert_subset keep sub⟩
                     · rintro ⟨_,⟨y,edge,T,m,rfl⟩,sub⟩
                       obtain ⟨keep,st⟩ := insert_subset_iff.mp sub
                       obtain ⟨r,rest,ok⟩ := (ih y).2 ⟨T,m,st⟩
                       exact ⟨r,NFA.mem_evalFrom_iff_exists.mpr ⟨y,⟨edge,keep⟩,rest⟩,ok⟩
  have ant (s : List A) (x) : ∀ S ∈ family M s x,∀ T ∈ family M s x,T ⊆ S → S=T := by
    cases s with
    | nil => by_cases h : x ∈ M.accept <;> simp [family,h]
    | cons a t => intro S sm T tm sub; exact (mem_filter.mp sm).2 T (mem_filter.mp tm).1 sub
  have self : law (family M w q) := ⟨exactF w q,ant w q⟩
  have sub {F G} (f : law F) (g : law G) : F ⊆ G := by
    intro S sm; obtain ⟨T,tm,ts⟩ := (g.1 S).1 ((f.1 S).2 ⟨S,sm,Subset.rfl⟩)
    obtain ⟨V,vm,vt⟩ := (f.1 T).1 ((g.1 T).2 ⟨T,tm,Subset.rfl⟩)
    have e := f.2 S sm V vm (vt.trans ts); have st : S ⊆ T := e ▸ vt
    exact (Subset.antisymm ts st) ▸ tm
  refine ⟨self,?_⟩; intro G g
  exact Subset.antisymm (sub g self) (sub self g)

end StaticRuns
