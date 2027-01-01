/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Access-weighted transposition bills in an address directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan describes a static address table. The ordered lookup
cost and its two-toll inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.LookupTranspositionTollGeometry
open Finset

/-- **Access-weighted lookup toll changes on exchanging two positions.** Positions and
request weights are real. The first meter charges position, the second charges
$g x^2+b x$ for position $x$. The bill after exchanging the two keys minus the
bill before the exchange depends only on those keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan discusses storing and retrieving keys by address.
These two position-sensitive transposition bills are defined here. -/
def bills (x y p q g b : ℝ) :=
  ((p-q)*(y-x),(p-q)*((g*y^2+b*y)-(g*x^2+b*x)))

/-- **Two transposition bills recover a directory from three distinct access frequencies.**
The directory is finite, and positions in the reference layout are distinct. Two labeled
endpoint keys have positions zero and one in both layouts, both access profiles have the same
total, and the reference quadratic gain is nonzero. With three distinct frequencies, equality of
every transposition bill forces identical positions, access weights, quadratic gain and linear
leakage. No frequency ordering or layout ordering is supplied; transpositions inside a frequency
class can have zero cost on both meters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan uses address equality to check table membership.
This inverse result for two position tolls derives the directory from transposition experiments.
-/
theorem recover {I : Type*} [Fintype I] (x X p P : I → ℝ) (o e a b c : I)
    (inj : Function.Injective x) (anchors : x o = 0 ∧ X o = 0 ∧ x e = 1 ∧ X e = 1)
    (mass : ∑ i, p i = ∑ i, P i) (sep : p a ≠ p b ∧ p b ≠ p c ∧ p a ≠ p c)
    (g G l L : ℝ) (gain : g ≠ 0) :
    (∀ i j,bills (x i) (x j) (p i) (p j) g l=bills (X i) (X j) (P i) (P j) G L) ↔
      x=X ∧ p=P ∧ g=G ∧ l=L := by
  constructor
  · intro obs
    let z := fun i ↦ g*x i-G*X i+(l-L)/2
    have sum i j (diff : p i≠p j) : z i+z j=0 := by
      have pos : x j≠x i := fun h ↦ diff (congrArg p (inj h).symm)
      have lin := congrArg Prod.fst (obs i j); have quad := congrArg Prod.snd (obs i j)
      dsimp only [bills] at lin quad
      apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr diff) (sub_ne_zero.mpr pos))
      dsimp only [z]; linear_combination quad-(G*(X i+X j)+L)*lin
    have ab := sum a b sep.1; have ac := sum a c sep.2.2; have bc := sum b c sep.2.1
    have zero i : z i=0 := by
      by_cases d : p i=p a
      · have h := sum i b (d ▸ sep.1); linarith only [ab,ac,bc,h]
      · linarith only [ab,ac,bc,sum i a d]
    have zo := zero o; have ze := zero e; dsimp only [z] at zo ze
    rw [anchors.1,anchors.2.1] at zo; rw [anchors.2.2.1,anchors.2.2.2] at ze
    have sameL : l=L := by linarith only [zo]
    have sameG : g=G := by linarith only [zo,ze]
    subst L; subst G
    have eqx : x=X := by
      funext i; have t := zero i; dsimp only [z] at t
      apply mul_left_cancel₀ gain; linear_combination t
    subst X
    have shift i : p i-P i=p o-P o := by
      by_cases same : i=o
      · rw [same]
      · have h := congrArg Prod.fst (obs i o); dsimp only [bills] at h
        apply mul_right_cancel₀ (sub_ne_zero.mpr (fun e ↦ same (inj e).symm)); linear_combination h
    let : Nonempty I := ⟨o⟩
    have total : ∑ i : I,(p i-P i)=∑ _ : I,(p o-P o) := sum_congr rfl (fun i _ ↦ shift i)
    rw [sum_sub_distrib,mass,sub_self] at total
    simp only [sum_const,card_univ,nsmul_eq_mul] at total
    have off := (mul_eq_zero.mp total.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
    exact ⟨rfl,funext (fun i ↦ sub_eq_zero.mp ((shift i).trans off)),rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.Combinatorics.LookupTranspositionTollGeometry
