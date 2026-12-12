/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Conflict-constrained error supports and the confusion budgets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate errors and common received words, pp. 132–134. Vadhan defines adversarial word
substitutions. The conflict constraint and component-flip characterization for two transmission
budgets are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ConflictMaskConfusionSpectrum
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq A]

/-- **Conflicting error sites.** A received word differs in at most the given
number of positions. Two related coordinates are never both among its changed entries.
This is a constraint on a single transmission, not on the union of its errors with
those of a second candidate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate errors and common received words, pp. 132–134. Vadhan defines bounded
substitution errors. Here a relation additionally forbids simultaneous corruptions. -/
def allowed (R : I → I → Prop) (x z : I → A) (e : ℕ) :=
  (univ.filter (fun i ↦ z i≠x i)).card≤e ∧ ∀ i j,R i j → z i=x i ∨ z j=x j

/-- **Common reports are capacity-constrained proper colorings.** On the disagreement
positions of two candidate words, make an edge for each pair that cannot both change
in either transmission. A shared report with separate budgets exists exactly when the
vertices can be properly colored with two colors, with different colors at the ends of every
edge, and the sizes of the two color classes fit the two budgets. Given any proper reference
coloring, the realizable sizes of the two proper color classes are exactly those
obtained by flipping its colors independently on each connected component, counting
isolated vertices as components. Neither an ordered alphabet nor a third symbol is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate errors and common received words, pp. 132–134. Vadhan characterizes decoding by
common received words. The conflict model and its reduction to component flips with two budgets
are proved here. -/
theorem spectrum (R : I → I → Prop) (x y : I → A) (e f : ℕ) :
    let D := univ.filter (fun i ↦ x i≠y i)
    let edge := fun i j : D ↦ R i.val j.val
    let proper := fun c : D → Bool ↦ ∀ i j,edge i j → c i≠c j
    let ok := fun c : D → Bool ↦ (univ.filter (fun i ↦ c i=true)).card≤e ∧
      (univ.filter (fun i ↦ c i=false)).card≤f
    let common := ∃ z,allowed R x z e ∧ allowed R y z f
    (common ↔ ∃ c,proper c ∧ ok c) ∧ ∀ base : D → Bool,proper base →
      (common ↔ ∃ flip : D → Bool,(∀ i j,Relation.EqvGen edge i j → flip i=flip j) ∧
        ok (fun i ↦ xor (base i) (flip i))) := by
  classical
  intro D edge proper ok common
  have criteria : common ↔ ∃ c,proper c ∧ ok c := by
    constructor
    · rintro ⟨z,⟨ex,hx⟩,ey,hy⟩; let c := fun i : D ↦ decide (z i.val≠x i.val)
      have splitColor (i : D) : (c i=true → z i.val≠x i.val) ∧ (c i=false → z i.val≠y i.val) := by
        dsimp [c]; simp only [decide_eq_true_eq,decide_eq_false_iff_not,not_not]
        exact ⟨id,fun eq ↦ eq ▸ (mem_filter.mp i.property).2⟩
      refine ⟨c,?_,?_,?_⟩
      · intro i j adj same; have a := hx _ _ adj; have b := hy _ _ adj
        cases h : c i <;> have k := same.symm.trans h <;> grind
      · apply le_trans _ ex; apply card_le_card_of_injOn Subtype.val
        · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(splitColor i).1 (mem_filter.mp hi).2⟩
        · exact Subtype.val_injective.injOn
      · apply le_trans _ ey; apply card_le_card_of_injOn Subtype.val
        · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(splitColor i).2 (mem_filter.mp hi).2⟩
        · exact Subtype.val_injective.injOn
    · rintro ⟨c,pc,bounds⟩; let side := fun i ↦ if h : i ∈ D then c ⟨i,h⟩ else false
      let z := fun i ↦ if side i then y i else x i
      have differ i (h : i ∈ D) := (mem_filter.mp h).2
      have same i (h : i ∉ D) : x i=y i := by by_contra ne; exact h (mem_filter.mpr ⟨mem_univ _,ne⟩)
      have mask (b : Bool) : (univ.filter (fun i ↦ z i≠(if b then x i else y i)))=
          (univ.filter (fun i : D ↦ c i=b)).map ⟨Subtype.val,Subtype.val_injective⟩ := by
        ext i; by_cases h : i ∈ D
        · let j : D := ⟨i,h⟩; cases b <;> cases col : c j <;> simp [z,side,h,j] at * <;> grind
        · cases b <;> simp [z,side,h,same i h]
      have legal (b : Bool) :
          allowed R (fun i ↦ if b then x i else y i) z (if b then e else f) := by
        constructor
        · rw [mask,card_map]; cases b <;> simp_all [ok]
        · intro i j adj; by_cases di : i ∈ D <;> by_cases dj : j ∈ D
          · have opp := pc ⟨i,di⟩ ⟨j,dj⟩ adj
            cases b <;> cases ci : c ⟨i,di⟩ <;> cases cj : c ⟨j,dj⟩ <;> simp_all [z,side]
          · right; cases b <;> simp [z,side,dj,same j dj]
          · left; cases b <;> simp [z,side,di,same i di]
          · left; cases b <;> simp [z,side,di,same i di]
      exact ⟨z,by simpa using legal true,by simpa using legal false⟩
  refine ⟨criteria,?_⟩; intro base pc; rw [criteria]; constructor
  · rintro ⟨c,hc,sz⟩; let flip := fun i ↦ xor (base i) (c i)
    have eq i j (h : edge i j) : flip i=flip j := by
      have p := pc i j h; have q := hc i j h; dsimp [flip]
      cases a : base i <;> cases b : base j <;> cases d : c i <;> cases e : c j <;> simp_all
    refine ⟨flip,?_,?_⟩
    · intro i j path; induction path with
      | rel _ _ h => exact eq _ _ h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    · simpa [flip] using sz
  · rintro ⟨flip,constant,sz⟩; refine ⟨_,?_,sz⟩; intro i j edgeij
    have ne := pc i j edgeij; have same := constant i j (.rel _ _ edgeij)
    dsimp only; rw [same]; cases flip j <;> simp_all

end MathlibExt.InformationTheory.ConflictMaskConfusionSpectrum
