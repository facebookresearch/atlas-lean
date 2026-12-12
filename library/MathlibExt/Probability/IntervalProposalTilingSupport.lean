/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Exact interval sampling and supported tilings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, sampling a union through its component sets, pp. 29–30. Vadhan samples from a tagged union
of clauses. The endpoint conservation criterion and positive-support tilings for interval
proposals are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.IntervalProposalTilingSupport
open Finset Relation
variable {I : Type*} [Fintype I]

/-- **Point mass from interval proposals.** Each half-open interval contributes
a constant height to the covered integer positions. For an interval sampled uniformly, its
height is its mixture probability divided by its number of positions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, sampling a union through its component sets, pp. 29–30. Vadhan samples a union via a
tagged component. Here an interval contributes an equal share to each of its positions. -/
noncomputable def mass (l r : I → ℕ) (h : I → ℝ) (x : ℕ) :=
  ∑ i, if l i≤x ∧ x<r i then h i else 0

/-- **Flatness and supported interval tilings.** Take nonempty half-open intervals
inside a nonempty finite integer range and nonnegative proposal heights. Uniform point mass
is equivalent to the required outgoing height at zero and balanced incoming and outgoing
height at each interior boundary. Under this condition every proposal of positive height
extends in both directions to a complete tiling by positive-height proposals; it cannot
belong only to partial tilings ending inside the range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, sampling a union through its component sets, pp. 29–30. Vadhan samples from the
components of a finite union. Flatness by endpoint balance and the extension of each positive
interval to a tiling are proved here. -/
theorem tiling (n : ℕ) (hn : 0 < n) (l r : I → ℕ) (len : ∀ i, l i < r i)
    (cap : ∀ i, r i ≤ n) (h : I → ℝ) (nn : ∀ i, 0 ≤ h i) :
    let outgoing := fun t ↦ ∑ i,if l i=t then h i else 0
    let incoming := fun t ↦ ∑ i,if r i=t then h i else 0
    let edge := fun a b ↦ ∃ i,0<h i ∧ l i=a ∧ r i=b
    let flat := ∀ x,x<n → mass l r h x=1/(n:ℝ)
    (flat ↔ outgoing 0=1/(n:ℝ) ∧ ∀ x,0<x → x<n → outgoing x=incoming x) ∧
      (flat → ∀ i,0<h i → ReflTransGen edge 0 (l i) ∧ ReflTransGen edge (r i) n) := by
  classical
  intro outgoing incoming edge flat
  have init : mass l r h 0=outgoing 0 := by
    apply sum_congr rfl; intro i _; have lt := len i; split_ifs <;> first | rfl | omega
  have step x : mass l r h (x+1)-mass l r h x=outgoing (x+1)-incoming (x+1) := by
    dsimp [mass,outgoing,incoming]; rw [← sum_sub_distrib,← sum_sub_distrib]; apply sum_congr rfl
    intro i _; have lt := len i; split_ifs <;> first | omega | ring
  have char : flat ↔ outgoing 0=1/(n:ℝ) ∧ ∀ x,0<x → x<n → outgoing x=incoming x := by
    constructor
    · intro f; refine ⟨init ▸ f 0 hn,?_⟩; intro x pos small
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have d := step y; rw [f _ small,f _ (by omega)] at d; linarith
    · rintro ⟨z,bal⟩ x; induction x with
      | zero => intro _; rw [init,z]
      | succ x ih =>
        intro sm; have d := step x; rw [ih (by omega),bal (x+1) (by omega) sm] at d; linarith
  have iffPos (f : I → ℕ) x : (0<∑ i,if f i=x then h i else 0) ↔ ∃ i,0<h i ∧ f i=x := by
    constructor
    · intro pos; by_contra! no; have z : (∑ i,if f i=x then h i else 0)=0 := by
        apply sum_eq_zero; intro i _; split_ifs with eq
        · by_contra ne; exact no i (lt_of_le_of_ne (nn i) (Ne.symm ne)) eq
        · rfl
      linarith
    · rintro ⟨i,hi,eq⟩
      exact sum_pos' (fun j _ ↦ by split_ifs <;> first | exact nn j | exact le_rfl)
        ⟨i,mem_univ _,by simpa [eq]⟩
  refine ⟨char,?_⟩; intro f; have bal := ((char).mp f).2
  have before (x : ℕ) : (∃ i,0<h i ∧ l i=x) → ReflTransGen edge 0 x := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      rintro ⟨i,hi,hx⟩; by_cases z : x=0; · rw [z]
      have small : x<n := hx ▸ (len i).trans_le (cap i)
      have inc : 0 < incoming x := bal x (by omega) small ▸ (iffPos l x).mpr ⟨i,hi,hx⟩
      obtain ⟨j,hj,ej⟩ := (iffPos r x).mp inc
      exact (ih (l j) (ej ▸ len j) ⟨j,hj,rfl⟩).tail ⟨j,hj,rfl,ej⟩
  have after (k x : ℕ) (dist : n-x=k) (capx : x≤n) :
      (∃ i,0<h i ∧ r i=x) → ReflTransGen edge x n := by
    induction k using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      rintro ⟨i,hi,hx⟩; by_cases z : x=n; · rw [z]
      have xp : 0<x := by have lt := len i; omega
      have out : 0 < outgoing x := (bal x xp (by omega)).symm ▸ (iffPos r x).mpr ⟨i,hi,hx⟩
      obtain ⟨j,hj,ej⟩ := (iffPos l x).mp out; have lt := len j; have small := cap j
      exact (ih (n-r j) (by omega) (r j) rfl small ⟨j,hj,rfl⟩).head ⟨j,hj,ej,rfl⟩
  intro i hi; exact ⟨before _ ⟨i,hi,rfl⟩,after _ _ rfl (cap i) ⟨i,hi,rfl⟩⟩

end MathlibExt.Probability.IntervalProposalTilingSupport
