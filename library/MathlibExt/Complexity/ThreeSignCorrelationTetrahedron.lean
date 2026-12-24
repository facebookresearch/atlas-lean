/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset BooleanCube

/-- **Four opposite-pair masses characterize all correlations among three signs.**
For signs $X,Y,Z$ write $a,b,c$ for the means of $XY,XZ,YZ$. The probability of the orbit
with $XY=s,XZ=t$ is $(1+as+bt+cst)/4$ for $s,t\in\{-1,1\}$. Thus these four numbers
must be nonnegative, and this is sufficient. When the four numbers are nonnegative, exactly
one law with these correlations is invariant under simultaneous negation; it gives the two
points of each orbit equal mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.41, p. 53, describes the correlation of fair sign pairs by
their mean product. The mass $(1+a+b+c)/4$ of the all-equal orbit comes from the expansion of
$\mathrm{NAE}_3$ and the expectation step in the proof of Theorem 2.56 (§2.5, p. 59). The joint
feasibility region for three pairwise correlations and its unique simultaneous-sign-symmetric
representative are proved here. -/
theorem three_sign_correlation_tetrahedron (a b c : ℝ) :
    let E := fun (p : Bool → Bool → Bool → ℝ) (f : Bool → Bool → Bool → ℝ) =>
      ∑ x,∑ y,∑ z,p x y z*f x y z
    let law := fun p => (∀ x y z,0 ≤ p x y z) ∧ E p (fun _ _ _ => 1)=1 ∧
      E p (fun x y _ => cubeVal x*cubeVal y)=a ∧ E p (fun x _ z => cubeVal x*cubeVal z)=b ∧
      E p (fun _ y z => cubeVal y*cubeVal z)=c
    let M := fun (y z : Bool) => (1+a*cubeVal y+b*cubeVal z+c*cubeVal y*cubeVal z)/4
    (∀ p,law p → ∀ y z,p true y z+p false (!y) (!z)=M y z) ∧
      ((∃ p,law p) ↔ ∀ y z,0 ≤ M y z) ∧
      ((∀ y z,0 ≤ M y z) → ∃! p,law p ∧ ∀ x y z,p (!x) (!y) (!z)=p x y z) := by
  intro E law M
  have mass p (h : law p) y z : p true y z+p false (!y) (!z)=M y z := by
    obtain ⟨_,total,xy,xz,yz⟩ := h
    simp only [E,Fintype.sum_bool,cubeVal_true,cubeVal_false] at total xy xz yz
    cases y <;> cases z <;>
      simp only [M,cubeVal_true,cubeVal_false,Bool.not_false,Bool.not_true] <;>
      linarith only [total,xy,xz,yz]
  let P := fun x y z : Bool => if x then M y z/2 else M (!y) (!z)/2
  have flip x y z : P (!x) (!y) (!z)=P x y z := by cases x <;> simp [P]
  have valid (nn : ∀ y z,0 ≤ M y z) : law P := by
    refine ⟨fun x y z => ?_,?_,?_,?_,?_⟩
    · cases x <;> dsimp only [P,Bool.false_eq_true,ite_true,ite_false] <;>
        exact div_nonneg (nn ..) (by norm_num)
    all_goals dsimp only [E,P,M]; simp only [Fintype.sum_bool,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,cubeVal_true,cubeVal_false]; ring
  refine ⟨mass,⟨?_,fun nn => ⟨P,valid nn⟩⟩,?_⟩
  · rintro ⟨p,h⟩ y z; rw [←mass p h]; exact add_nonneg (h.1 ..) (h.1 ..)
  · intro nn; refine ⟨P,⟨valid nn,flip⟩,?_⟩; rintro q ⟨h,f⟩; funext x y z
    have half y z : q true y z=M y z/2 := by
      have m := mass q h y z; have e := f true y z; simp only [Bool.not_true] at e
      linarith only [m,e]
    cases x
    · have e := f true (!y) (!z); simpa [P,half] using e
    · exact half y z

end MathlibExt.Probability
