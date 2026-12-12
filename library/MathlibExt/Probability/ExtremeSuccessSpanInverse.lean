/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

/-!
# Ordered success extremes under separate retention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §2.3.3, first witnesses, pp. 29–30. Vadhan uses independent
sampling and first satisfied witnesses. The extreme-label observations, adjacency criterion and
odds inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ExtremeSuccessSpanInverse
open Finset
variable {I : Type*} [Fintype I]

/-- **Relative mass of an unordered pair of extreme successes.** For independent
Bernoulli sites with positive finite odds, distinct inspection ranks and distinct endpoints,
sites strictly between the named endpoints are free to succeed or fail.
Both endpoints succeed and all exterior sites fail. The common all-failure factor is
omitted; a successful site contributes its positive odds rather than its probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §2.3.3, first witnesses, pp. 29–30. Vadhan uses
independent sampling and ordered witnesses. The two-sided extreme-label experiment is defined
here. -/
noncomputable def pairMass (r : I → ℤ) (o : I → ℝ) (i j : I) :=
  let S := univ.filter (fun k ↦ (r i<r k ∧ r k<r j) ∨ (r j<r k ∧ r k<r i))
  o i*o j*(∑ T ∈ S.powerset,∏ k ∈ T,o k)

/-- **Unordered extremes recover adjacency, and one interior site sets the absolute odds.**
At distinct ranks with strictly positive finite odds at every site, let the singleton
masses equal the site odds up to a common positive
scale and the distinct-pair readings equal the extreme masses up to another positive
scale. Assume three consecutive sites, with the middle one specified between the others.
The pair reading divided by both singleton readings is minimized exactly for distinct
adjacent sites. The contrast of the distance-two and adjacent readings identifies the
middle odds, after which all other odds are recovered. Reversing every rank has no effect.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §2.3.3, first witnesses, pp. 29–30. Vadhan uses
independent trials and a first-witness order. The adjacency characterization and scale
calibration from the two extreme labels are proved here. -/
theorem recover (r : I → ℤ) (o U : I → ℝ) (V : I → I → ℝ) (A B : ℝ)
    (pa : 0 < A) (pb : 0 < B) (pos : ∀ i, 0 < o i) (one : ∀ i, U i = A * o i)
    (pair : ∀ i j, i ≠ j → V i j = B * pairMass r o i j) (a b c : I)
    (ab : r a < r b) (bc : r b < r c) :
    let mid := fun i j ↦ univ.filter (fun k ↦ (r i<r k ∧ r k<r j) ∨ (r j<r k ∧ r k<r i))
    mid a b=∅ → mid a c={b} →
      let D := fun i j ↦ V i j/(U i*U j); let base := D a b
      let h := D a c/base-1
      (∀ i j,i≠j → base ≤ D i j ∧ (D i j=base ↔ mid i j=∅)) ∧
        h=o b ∧ (∀ i,U i/U b*h=o i) ∧ pairMass (fun i ↦ -r i) o=pairMass r o := by
  classical
  intro mid adj gap D base h
  let prod := fun S : Finset I ↦ ∏ k ∈ S,(1+o k)
  have expand (S : Finset I) : (∑ T ∈ S.powerset,∏ k ∈ T,o k)=prod S :=
    (Finset.prod_one_add S).symm
  have form i j (ne : i≠j) : D i j=B/A^2*prod (mid i j) := by
    dsimp only [D]; rw [pair i j ne,one,one]; dsimp only [pairMass]; rw [expand]
    dsimp only [mid]; field_simp [pa.ne',(pos i).ne',(pos j).ne']
  have key : base=B/A^2 := by
    change D a b=_; rw [form _ _ (fun e ↦ ab.ne (congrArg r e)),adj]; simp [prod]
  have big (S : Finset I) : 1 ≤ prod S ∧ (prod S=1 ↔ S=∅) := by
    induction S using Finset.induction_on with
    | empty => simp [prod]
    | @insert i S ni ih =>
      have st : prod (insert i S)=(1+o i)*prod S := by simp [prod,ni]
      have gt : 1 < prod (insert i S) := by
        rw [st]; nlinarith only [ih.1,mul_pos (pos i) (lt_of_lt_of_le zero_lt_one ih.1)]
      exact ⟨gt.le,⟨fun e ↦ (gt.ne' e).elim,fun e ↦ (insert_ne_empty i S e).elim⟩⟩
  have rate : 0 < B/A^2 := div_pos pb (sq_pos_of_pos pa)
  have hb : h=o b := by
    dsimp only [h]; rw [key,form _ _ (fun e ↦ (ab.trans bc).ne (congrArg r e)),gap]
    simp [prod,rate.ne']
  refine ⟨?_,hb,?_,?_⟩
  · intro i j ne; rw [form i j ne,key]
    refine ⟨by simpa using mul_le_mul_of_nonneg_left (big (mid i j)).1 rate.le,?_⟩
    rw [← (big (mid i j)).2]
    exact ⟨fun e ↦ mul_left_cancel₀ rate.ne' (by simpa using e),fun e ↦ by rw [e,mul_one]⟩
  · intro i; rw [hb,one,one]; field_simp [pa.ne',(pos b).ne']
  · funext i j; dsimp only [pairMass]; simp_rw [neg_lt_neg_iff]; congr 2
    ext k; simp [and_comm,or_comm]

end MathlibExt.Probability.ExtremeSuccessSpanInverse
