/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
private local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
private local instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
private local instance prime37 : Fact (Nat.Prime 37) := ⟨by decide⟩
namespace CompanionFlexes
open Matrix
/-- The five coefficient triples in the order A,B,C,D,E. -/
public def coeffs : Fin 5 → Fin 3 → ℕ :=
  ![![3,4,5], ![12,1,5], ![15,4,1], ![3,20,1], ![1,1,60]]
/-- The three disjoint charts obtained by making the first nonzero coordinate equal to one. -/
public abbrev Point (K : Type*) := (K × K) ⊕ (K ⊕ Unit)
public def coord {K : Type*} [CommRing K] : Point K → Fin 3 → K
  | .inl (u,v) => ![1,u,v]
  | .inr (.inl v) => ![0,1,v]
  | .inr (.inr _) => ![0,0,1]
private lemma cover {K : Type*} [Field K] (z : Fin 3 → K) (nz : z ≠ 0) :
    ∃ p : Point K, ∃ d : K, d ≠ 0 ∧ z = d • coord p := by
  by_cases h : z 0 = 0
  · by_cases j : z 1 = 0
    · have k : z 2 ≠ 0 := by intro e; apply nz; funext i; fin_cases i <;> simp [h,j,e]
      exact ⟨.inr (.inr ()),z 2,k,by funext i; fin_cases i <;> simp [coord,h,j]⟩
    · refine ⟨.inr (.inl (z 2/z 1)),z 1,j,?_⟩; funext i; fin_cases i <;> simp [coord,h,field]
  · refine ⟨.inl (z 1/z 0,z 2/z 0),z 0,h,?_⟩; funext i; fin_cases i <;> simp [coord,field]
private lemma uniqueRep {K : Type*} [Field K] (p q : Point K) (d : K) (hd : d ≠ 0)
    (h : coord p = d • coord q) : p=q := by
  have a := congrFun h 0; have b := congrFun h 1; have c := congrFun h 2
  rcases p with ⟨x,y⟩|u <;> rcases q with ⟨s,t⟩|v
  all_goals try rcases u with u|⟨⟩
  all_goals try rcases v with v|⟨⟩
  all_goals simp [coord,hd] at a b c ⊢
  all_goals grind
/-- The diagonal equation evaluated on a normalized representative. -/
public def form {K : Type*} [CommRing K] (i : Fin 5) (v : Fin 3 → K) :=
  coeffs i 0*v 0^3+coeffs i 1*v 1^3+coeffs i 2*v 2^3
/-- The Hessian determinant of the diagonal cubic, evaluated at the point. -/
public def hessian {K : Type*} [CommRing K] (i : Fin 5) (v : Fin 3 → K) :=
  (Matrix.diagonal (fun j => 6*(coeffs i j:K)*v j)).det
private lemma hess {K : Type*} [Field K] (i : Fin 5) (v : Fin 3 → K) :
    hessian i v = (216:K)*coeffs i 0*coeffs i 1*coeffs i 2*(v 0*v 1*v 2) := by
  rw [hessian,Matrix.det_diagonal,Fin.prod_univ_three]; ring
/-- Normalized chart solutions modulo `p`; projective points for prime `p`. -/
public def curve (p : ℕ) [NeZero p] (i : Fin 5) : Finset (Point (ZMod p)) :=
  Finset.univ.filter fun z => form i (coord z)=0
/-- Solutions with `XYZ = 0`; by the Hessian criterion these are the rational flexes for prime
`p > 3` with all three coefficients nonzero modulo `p`. -/
public def flex (p : ℕ) [NeZero p] (i : Fin 5) :=
  (curve p i).filter fun z => (coord z 0*coord z 1*coord z 2)=0
private lemma criteria (p : ℕ) [Fact p.Prime] (i : Fin 5) (hc : ∀ j, (coeffs i j : ZMod p) ≠ 0)
    (hs : (216 : ZMod p) ≠ 0) (z : Point (ZMod p)) : z ∈ flex p i ↔ form i (coord z) = 0 ∧ hessian i
      (coord z)=0 := by
  simp [flex,curve,hess,hs,hc]
/-- The three flex counts in increasing order of characteristic. -/
public def profile (i : Fin 5) : ℕ×ℕ×ℕ := ((flex 13 i).card,(flex 31 i).card,(flex 37 i).card)
private def profiles : Fin 5 → ℕ×ℕ×ℕ := ![(0,0,9),(9,0,0),(0,9,0),(0,0,0),(9,9,9)]
private lemma check13 (i : Fin 5) : (curve 13 i).card=9 ∧ (flex 13 i).card=(profiles i).1 := by
  fin_cases i <;> decide +kernel
private lemma check31 (i : Fin 5) : (curve 31 i).card=36 ∧ (flex 31 i).card=(profiles i).2.1 := by
  fin_cases i <;> decide +kernel
private lemma check37 (i : Fin 5) : (curve 37 i).card=27 ∧ (flex 37 i).card=(profiles i).2.2 := by
  fin_cases i <;> decide +kernel
end CompanionFlexes
open CompanionFlexes
attribute [local instance] prime13 prime31 prime37

/-- **Rational flexes distinguish five companion plane cubics.**
Consider 3X³+4Y³+5Z³=0, 12X³+Y³+5Z³=0, 15X³+4Y³+Z³=0, 3X³+20Y³+Z³=0 and X³+Y³+60Z³=0.
At 13, 31 and 37 each cubic has respectively 9, 36 and 27 rational projective points.
Their rational flex counts at those three primes, in the same order of curves, are
(0,0,9), (9,0,0), (0,9,0), (0,0,0) and (9,9,9).

For aX³+bY³+cZ³=0 the Hessian determinant is 216abcXYZ. At each of the three primes the
partial derivatives 3aX²,3bY²,3cZ² have no common projective zero. We use the Hessian
criterion for flexes of smooth plane cubics in characteristic greater than three, and the
invariance of flexes under projective linear changes of coordinates. Thus for every two
models some reduction distinguishes their plane embeddings, not necessarily their abstract curves.

Source: Barry Mazur, *Elliptic curves, their companions, and their statistics*,
[pp. 11–14](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Elliptic-curves-their-companions-and-their-statistics.pdf#page=11).
The five cubics come from the lecture; the finite-field point and flex counts are derived here. -/
public theorem rational_flexes_distinguish_five_companion_plane_cubics :
    (∀ i : Fin 5,(curve 13 i).card=9 ∧ (curve 31 i).card=36 ∧ (curve 37 i).card=27 ∧
      profile i=(![(0,0,9),(9,0,0),(0,9,0),(0,0,0),(9,9,9)] i:ℕ×ℕ×ℕ)) ∧
    Function.Injective profile ∧
    (∀ i,∀ z : Point (ZMod 13),z∈flex 13 i ↔ form i (coord z)=0 ∧ hessian i (coord z)=0) ∧
    (∀ i,∀ z : Point (ZMod 31),z∈flex 31 i ↔ form i (coord z)=0 ∧ hessian i (coord z)=0) ∧
    (∀ i,∀ z : Point (ZMod 37),z∈flex 37 i ↔ form i (coord z)=0 ∧ hessian i (coord z)=0) ∧
    (∀ z : Fin 3 → ℚ,z≠0 → ∃ p : Point ℚ,∃ d : ℚ,d≠0 ∧ z=d • coord p) ∧
    (∀ p q : Point ℚ,∀ d : ℚ,d≠0 → coord p=d • coord q → p=q) := by
  have e (i : Fin 5) : profile i=profiles i := Prod.ext (check13 i).2 (Prod.ext (check31 i).2
    (check37 i).2)
  refine ⟨fun i => ⟨(check13 i).1,(check31 i).1,(check37 i).1,e i⟩,?_,?_,?_,?_,cover,uniqueRep⟩
  · intro i j h; rw [e,e] at h
    exact (by decide +kernel : ∀ a b : Fin 5,profiles a=profiles b → a=b) i j h
  · intro i z; apply criteria
    · exact (by decide +kernel : ∀ a : Fin 5,∀ b : Fin 3,(coeffs a b:ZMod 13)≠0) i
    · decide +kernel
  · intro i z; apply criteria
    · exact (by decide +kernel : ∀ a : Fin 5,∀ b : Fin 3,(coeffs a b:ZMod 31)≠0) i
    · decide +kernel
  · intro i z; apply criteria
    · exact (by decide +kernel : ∀ a : Fin 5,∀ b : Fin 3,(coeffs a b:ZMod 37)≠0) i
    · decide +kernel
end MetaMathlibExt
