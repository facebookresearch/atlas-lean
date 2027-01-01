/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic

/-! # When subset transitions preserve state intervals -/

@[expose] public section
namespace IntervalNfa
open Finset

/-- **Productive neighbors have no nonempty transition row strictly between them.**
Neighboring rows need not have consecutive state indices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.5, subset construction, pp. 5–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
nondeterministic transitions. Defined here. -/
def Neighbors {A : Type*} {n : Nat} (M : NFA A (Fin n)) (a : A) (p q : Fin n) :=
  p<q ∧ (M.step p a).Nonempty ∧ (M.step q a).Nonempty ∧
    ∀ j,p<j → j<q → M.step j a=∅

/-- **Single rows and consecutive productive pairs decide interval preservation for every word.**
Order the finite state line. An interval of states is a set that contains every state between
any two of its members, stated here as `Set.OrdConnected`; the empty set and singletons count.
For each input letter, every nonempty row must be an
interval, and the union of each productive neighboring pair must be an interval.
These conditions are both necessary and sufficient for every word to send every
interval of starting states to a gap-free set. The row endpoints need not be monotone.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.5, subset construction, pp. 5–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the subset transition. The interval criterion is local. Proved here. -/
theorem rows {A : Type*} {n : Nat} (M : NFA A (Fin n)) :
    (∀ a,(∀ p,(M.step p a).OrdConnected) ∧
      ∀ p q,Neighbors M a p q → (M.step p a ∪ M.step q a).OrdConnected) ↔
      ∀ w (S : Set (Fin n)),S.OrdConnected → (M.evalFrom S w).OrdConnected := by
  classical
  have union {S T : Set (Fin n)} (s : S.OrdConnected) (t : T.OrdConnected) {k} (ks : k ∈ S)
      (kt : k ∈ T) : (S ∪ T).OrdConnected := by
    constructor; rintro x xm z zm y ⟨xy,yz⟩; rcases xm with sx|tx <;> rcases zm with sz|tz
    · exact Or.inl (s.out sx sz ⟨xy,yz⟩)
    · rcases le_total y k with l|l
      · exact Or.inl (s.out sx ks ⟨xy,l⟩)
      · exact Or.inr (t.out kt tz ⟨l,yz⟩)
    · rcases le_total y k with l|l
      · exact Or.inr (t.out tx kt ⟨xy,l⟩)
      · exact Or.inl (s.out ks sz ⟨l,yz⟩)
    · exact Or.inr (t.out tx tz ⟨xy,yz⟩)
  constructor
  · intro h
    have once (a : A) (S : Set (Fin n)) (iv : S.OrdConnected) : (M.stepSet S a).OrdConnected := by
      let P := univ.filter (fun i : Fin n => i ∈ S ∧ (M.step i a).Nonempty)
      let U (k : Nat) : Set (Fin n) := {y | ∃ i ∈ P,i.val<k ∧ y ∈ M.step i a}
      have sweep (k) : (U k).OrdConnected := by
        induction k with
        | zero => constructor; intro x xm; obtain ⟨i,_,lt,_⟩ := xm; omega
        | succ k ih =>
          by_cases live : ∃ j ∈ P,j.val=k
          · obtain ⟨j,jm,rfl⟩ := live
            have up : U (j.val+1)=U j.val ∪ M.step j a := by
              ext y; change (∃ i ∈ P,i.val<j.val+1 ∧ y ∈ M.step i a) ↔ _; constructor
              · rintro ⟨i,im,lt,ym⟩; by_cases e : i=j; · exact Or.inr (e ▸ ym)
                exact Or.inl ⟨i,im,by have := Fin.ext_iff.not.mp e; omega,ym⟩
              · rintro (⟨i,im,lt,ym⟩|m); · exact ⟨i,im,by omega,ym⟩
                exact ⟨j,jm,by omega,m⟩
            rw [up]; let D := P.filter (· < j); by_cases ne : D.Nonempty
            · let p := D.max' ne; have mp := mem_filter.mp (max'_mem D ne)
              have pi := (mem_filter.mp mp.1).2; have ji := (mem_filter.mp jm).2
              have nb : Neighbors M a p j := by
                refine ⟨mp.2,pi.2,ji.2,?_⟩; intro z pz zj; by_contra! nz
                have zp : z ∈ P := mem_filter.mpr ⟨mem_univ _,iv.out pi.1 ji.1 ⟨pz.le,zj.le⟩,
                  nz⟩
                exact (not_le_of_gt pz) (le_max' D z (mem_filter.mpr ⟨zp,zj⟩))
              obtain ⟨y,ym⟩ := pi.2
              have sub : M.step p a ⊆ U j.val := fun _ m => ⟨p,mp.1,mp.2,m⟩
              have e : U j.val ∪ (M.step p a ∪ M.step j a)=U j.val ∪ M.step j a := by
                rw [←Set.union_assoc,Set.union_eq_self_of_subset_right sub]
              rw [←e]; exact union ih ((h a).2 _ _ nb) (sub ym) (Or.inl ym)
            · have empty : U j.val=∅ := by
                apply Set.eq_empty_iff_forall_notMem.mpr; rintro y ⟨i,im,lt,_⟩
                exact ne ⟨i,mem_filter.mpr ⟨im,lt⟩⟩
              rw [empty,Set.empty_union]; exact (h a).1 j
          · have eq : U (k+1)=U k := by ext y; simp only [U,Set.mem_ofPred_eq]; grind
            rw [eq]; exact ih
      have eq : M.stepSet S a=U n := by
        ext y; rw [M.mem_stepSet]; constructor
        · rintro ⟨i,im,ym⟩; exact ⟨i,mem_filter.mpr ⟨mem_univ _,im,y,ym⟩,i.isLt,ym⟩
        · rintro ⟨i,im,_,ym⟩; exact ⟨i,(mem_filter.mp im).2.1,ym⟩
      rw [eq]; exact sweep n
    intro w S iv; induction w generalizing S with
    | nil => exact iv
    | cons a w ih => exact ih _ (once a S iv)
  · intro all' a
    have one (S : Set (Fin n)) (h : S.OrdConnected) : (M.stepSet S a).OrdConnected := all' [a] S h
    constructor
    · intro p; apply (show (M.stepSet {p} a).OrdConnected → (M.step p a).OrdConnected by simp)
      exact one _ Set.ordConnected_singleton
    · rintro p q ⟨lt,_,_,none⟩; have iv : (Set.Icc p q).OrdConnected := Set.ordConnected_Icc
      have eq : M.stepSet (Set.Icc p q) a=M.step p a ∪ M.step q a := by
        ext y; rw [M.mem_stepSet]; constructor
        · rintro ⟨i,⟨pi,iq⟩,m⟩; rcases eq_or_lt_of_le pi with rfl|pi; · exact Or.inl m
          rcases eq_or_lt_of_le iq with rfl|iq; · exact Or.inr m
          rw [none i pi iq] at m; contradiction
        · rintro (h|h); · exact ⟨p,⟨le_rfl,lt.le⟩,h⟩
          exact ⟨q,⟨lt.le,le_rfl⟩,h⟩
      rw [←eq]; exact one _ iv

end IntervalNfa
