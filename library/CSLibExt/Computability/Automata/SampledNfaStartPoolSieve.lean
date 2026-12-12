/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! # Initial-state inference for a labelled NFA sample -/

@[expose] public section
namespace StartSieve
open Finset

/-- **A pool passes a word if some run from it ends at an accepting state.**
Only the finite initial state set varies; all transitions and accepting states are fixed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
nondeterministic acceptance, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
existential run acceptance. This abbreviates membership in Mathlib's `NFA.acceptsFrom`. -/
abbrev Pass {A Q : Type*} (M : NFA A Q) (S : Finset Q) (w : List A) :=
  w ∈ M.acceptsFrom (S : Set Q)

/-- **Survivors are allowed starts that accept none of the forbidden words on their own.**
States with several accepting runs on a word are treated just like states having one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
nondeterministic acceptance, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
nondeterministic acceptance. Defined here. -/
noncomputable def safe {A Q : Type*} (M : NFA A Q) (D : Finset Q)
    (bad : Finset (List A)) : Finset Q := by
  classical
  exact D.filter (fun q => ∀ w ∈ bad,¬Pass M {q} w)

open Classical in
/-- **The size-resolved sieve counts start pools realizing every given positive and negative bit.**
For each subfamily of positive words, temporarily forbid all its words as well. Its
surviving states give one binomial coefficient, with sign determined by the subfamily
size. This counts actual initial sets, not runs or choices of a witness for each word.
Empty samples, conflicting labels and an oversized requested pool are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
nondeterministic acceptance, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the acceptance semantics. Proved here. -/
theorem census {A Q : Type*} (M : NFA A Q) (D : Finset Q) (pos neg : Finset (List A)) (k : Nat) :
    let fits := fun S => (∀ w ∈ pos,Pass M S w) ∧ ∀ w ∈ neg,¬Pass M S w
    (((D.powersetCard k).filter fits).card : Int)=
      ∑ T ∈ pos.powerset,(-1:Int)^T.card*((safe M D (neg ∪ T)).card.choose k:Int) := by
  classical
  intro fits
  have single (S : Finset Q) (w) : Pass M S w ↔ ∃ q ∈ S,Pass M {q} w := by
    have U : (↑S : Set Q)=⋃ q : S,({q.val} : Set Q) := by ext x; simp
    unfold Pass; rw [U]
    simp only [NFA.mem_acceptsFrom,M.evalFrom_iUnion,Set.mem_iUnion,coe_singleton]
    constructor
    · rintro ⟨y,a,q,h⟩; exact ⟨q,q.property,y,a,h⟩
    · rintro ⟨q,m,y,a,h⟩; exact ⟨y,a,⟨q,m⟩,h⟩
  let pools := (safe M D neg).powersetCard k
  let missed (S : Finset Q) := pos.filter (fun w => ¬Pass M S w)
  have pm (S : Finset Q) (W : Finset (List A)) : S ∈ (safe M D W).powersetCard k ↔
      S ∈ D.powersetCard k ∧ ∀ w ∈ W,¬Pass M S w := by
    simp only [mem_powersetCard,safe,subset_iff,mem_filter]; constructor
    · rintro ⟨ok,sz⟩; refine ⟨⟨fun i h => (ok h).1,sz⟩,?_⟩; intro w wm pass
      obtain ⟨q,qm,h⟩ := (single S w).1 pass; exact (ok qm).2 w wm h
    · rintro ⟨⟨sub,sz⟩,ok⟩; refine ⟨?_,sz⟩; intro i im
      exact ⟨sub im,fun w wm h => ok w wm ((single S w).2 ⟨i,im,h⟩)⟩
  have good : (D.powersetCard k).filter fits=pools.filter (fun S => missed S=∅) := by
    ext S; simp only [mem_filter,pools,pm,fits,missed,filter_eq_empty_iff,not_not]; grind
  have inner (S : Finset Q) : (∑ T ∈ pos.powerset,if T ⊆ missed S then (-1:Int)^T.card else 0)=
      if missed S=∅ then 1 else 0 := by
    rw [←sum_filter]; have e : pos.powerset.filter (fun T => T ⊆ missed S)=(missed S).powerset := by
      ext T; simp only [mem_filter,mem_powerset]
      exact and_iff_right_of_imp (fun m => m.trans (filter_subset ..))
    rw [e,sum_powerset_neg_one_pow_card]
  rw [good,←sum_boole]; calc
    _ = ∑ S ∈ pools,∑ T ∈ pos.powerset,if T ⊆ missed S then (-1:Int)^T.card else 0 := by
      apply sum_congr rfl; intro S _; exact (inner S).symm
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro T tm; rw [←sum_filter,sum_const,nsmul_eq_mul]
      have eq : pools.filter (fun S => T ⊆ missed S)=(safe M D (neg ∪ T)).powersetCard k := by
        ext S; simp only [pools,pm,missed,mem_filter,subset_iff,mem_union]
        have := mem_powerset.mp tm
        grind
      rw [eq,card_powersetCard,mul_comm]

end StartSieve
