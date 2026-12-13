/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Rat.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SixOrdinates
open QuadraticAlgebra
noncomputable section
private lemma restrictSq {F : Type*} [Field F] [CharZero F] (d c : F)
    (h : IsSquare (algebraMap F (QuadraticAlgebra F d 0) c)) : IsSquare c ∨ IsSquare (c*d) := by
  obtain ⟨⟨x,y⟩,e⟩ := h; have re := congrArg QuadraticAlgebra.re e
  have im := congrArg QuadraticAlgebra.im e
  change c=x*x+d*y*y at re; change 0=x*y+y*x+0*y*y at im
  have z : x*y=0 := by linear_combination -im/2
  rcases mul_eq_zero.mp z with e|e
  · right; exact ⟨d*y,by rw [re,e]; ring⟩
  · left; exact ⟨x,by rw [re,e]; ring⟩
public abbrev K0 := ℚ
private abbrev pred0 (q : ℚ) := IsSquare q
private lemma base0 (q : ℚ) (h : IsSquare (algebraMap ℚ K0 q)) : pred0 q := h
private lemma dim0 : Module.finrank ℚ K0=1 := Module.finrank_self _
public abbrev K1 := QuadraticAlgebra K0 (-1) 0
public local instance nonsq1 : Fact (∀ x : K0,x^2≠(-1:K0)+0*x) := ⟨by
  intro x e; have h : IsSquare (algebraMap ℚ K0 (-1)) := ⟨x,by simpa [sq] using e.symm⟩
  exact (by decide +kernel : ¬pred0 (-1)) (base0 _ h)⟩
private abbrev pred1 (q : ℚ) := pred0 q ∨ pred0 (q*(-1))
private lemma base1 (q : ℚ) (h : IsSquare (algebraMap ℚ K1 q)) : pred1 q := by
  rw [IsScalarTower.algebraMap_apply ℚ K0 K1] at h
  rcases restrictSq _ _ h with e|e
  · exact Or.inl (base0 _ e)
  · right; apply base0; simpa using e
private lemma dim1 : Module.finrank ℚ K1=2 := by
  rw [←Module.finrank_mul_finrank ℚ K0 K1,dim0,QuadraticAlgebra.finrank_eq_two]
public abbrev K2 := QuadraticAlgebra K1 (3) 0
public local instance nonsq2 : Fact (∀ x : K1,x^2≠(3:K1)+0*x) := ⟨by
  intro x e; have h : IsSquare (algebraMap ℚ K1 (3)) := ⟨x,by simpa [sq] using e.symm⟩
  exact (by decide +kernel : ¬pred1 (3)) (base1 _ h)⟩
private abbrev pred2 (q : ℚ) := pred1 q ∨ pred1 (q*(3))
private lemma base2 (q : ℚ) (h : IsSquare (algebraMap ℚ K2 q)) : pred2 q := by
  rw [IsScalarTower.algebraMap_apply ℚ K1 K2] at h
  rcases restrictSq _ _ h with e|e
  · exact Or.inl (base1 _ e)
  · right; apply base1; simpa using e
private lemma dim2 : Module.finrank ℚ K2=4 := by
  rw [←Module.finrank_mul_finrank ℚ K1 K2,dim1,QuadraticAlgebra.finrank_eq_two]
public abbrev K3 := QuadraticAlgebra K2 (15) 0
public local instance nonsq3 : Fact (∀ x : K2,x^2≠(15:K2)+0*x) := ⟨by
  intro x e; have h : IsSquare (algebraMap ℚ K2 (15)) := ⟨x,by simpa [sq] using e.symm⟩
  exact (by decide +kernel : ¬pred2 (15)) (base2 _ h)⟩
private abbrev pred3 (q : ℚ) := pred2 q ∨ pred2 (q*(15))
private lemma base3 (q : ℚ) (h : IsSquare (algebraMap ℚ K3 q)) : pred3 q := by
  rw [IsScalarTower.algebraMap_apply ℚ K2 K3] at h
  rcases restrictSq _ _ h with e|e
  · exact Or.inl (base2 _ e)
  · right; apply base2; simpa using e
private lemma dim3 : Module.finrank ℚ K3=8 := by
  rw [←Module.finrank_mul_finrank ℚ K2 K3,dim2,QuadraticAlgebra.finrank_eq_two]
public abbrev K4 := QuadraticAlgebra K3 (-69) 0
public local instance nonsq4 : Fact (∀ x : K3,x^2≠(-69:K3)+0*x) := ⟨by
  intro x e; have h : IsSquare (algebraMap ℚ K3 (-69)) := ⟨x,by simpa [sq] using e.symm⟩
  exact (by decide +kernel : ¬pred3 (-69)) (base3 _ h)⟩
private abbrev pred4 (q : ℚ) := pred3 q ∨ pred3 (q*(-69))
private lemma base4 (q : ℚ) (h : IsSquare (algebraMap ℚ K4 q)) : pred4 q := by
  rw [IsScalarTower.algebraMap_apply ℚ K3 K4] at h
  rcases restrictSq _ _ h with e|e
  · exact Or.inl (base3 _ e)
  · right; apply base3; simpa using e
private lemma dim4 : Module.finrank ℚ K4=16 := by
  rw [←Module.finrank_mul_finrank ℚ K3 K4,dim3,QuadraticAlgebra.finrank_eq_two]
public abbrev K5 := QuadraticAlgebra K4 (-39) 0
set_option maxHeartbeats 2500000 in
-- The last root test elaborates four nested quadratic field structures.
public local instance nonsq5 : Fact (∀ x : K4,x^2≠(-39:K4)+0*x) := ⟨by
  intro x e; have h : IsSquare (algebraMap ℚ K4 (-39)) := ⟨x,by simpa [sq] using e.symm⟩
  exact (by decide +kernel : ¬pred4 (-39)) (base4 _ h)⟩
set_option maxHeartbeats 2500000 in
-- Compare the rational scalar actions through the five quadratic adjunctions.
private lemma dim5 : Module.finrank ℚ K5=32 := by
  rw [←Module.finrank_mul_finrank ℚ K4 K5,dim4,QuadraticAlgebra.finrank_eq_two]
public def abc : Fin 6 → ℚ×ℚ×ℚ := ![(1,0,0),(-1,0,1),(-1,1,8),(2,1,-7),(1/2,-1/2,7/2),(-1,
    -1/2,-5/2)]
public def root : Fin 3 → ℚ := ![0,1,-1/2]
public def perm : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
public def acts (a b c : ℚ) (p : Fin 3 → Fin 3) := ∀ j,c*root j+1≠0 ∧ a*root j+b=root
    (p j)*(c*root j+1)
private lemma full (a b c : ℚ) (p : Fin 3 → Fin 3) (hp : Function.Injective p) (h : acts a b c p) :
    ∃ i,abc i=(a,b,c) ∧ p=perm i := by
  have enum : ∀ g : Fin 3→Fin 3, (∀ i j,g i=g j → i=j) → ∃ k : Fin 6, g=perm k := by decide +kernel
  obtain ⟨i,rfl⟩ := enum p hp; refine ⟨i,?_,rfl⟩
  have l:= (h 0).2; have m:= (h 1).2; have n:= (h 2).2
  fin_cases i <;> norm_num [abc,root,perm,Prod.ext_iff] at l m n ⊢ <;> refine ⟨?_,?_,?_⟩ <;>
      linarith only [l,m,n]
public def image (i : Fin 6) (t : ℚ) := ((abc i).1*t+(abc i).2.1)/((abc i).2.2*t+1)
public def f (x : ℚ) := x*(x-1)*(x+1/2)
public def delta : Fin 6 → ℚ := ![1,-1,3,15,-69,-39]
public def coeff : Fin 6 → ℚ := ![1,1/8,3/125,3/200,3/529,3/169]
end
end SixOrdinates
open SixOrdinates
attribute [local instance] SixOrdinates.nonsq1 SixOrdinates.nonsq2 SixOrdinates.nonsq3
  SixOrdinates.nonsq4 SixOrdinates.nonsq5

/-- **Six Legendre abscissas and five independent ordinate square classes.**
Put f(x)=x(x−1)(x+1/2). The fractional linear maps over ℚ permuting its three roots are
t, −t/(t+1), (1−t)/(8t+1), (2t+1)/(1−7t), (t−1)/(7t+2) and (2t+1)/(5t−2). Since zero
has a finite image, the constant in each denominator can be normalized to one. The images of
three points determine the map. At t=3 the abscissas on 21y²=f(x) are 3, −3/4, −2/25, −7/20,
2/23 and 7/13. The ordinates up to sign are 1, √(−1)/8, 3√3/125, 3√15/200, 3√(−69)/529
and 3√(−39)/169. No nonempty product of the five nontrivial square classes is a square.
The common field of the ordinates has degree 32: the five successive quadratic adjunctions
all have degree two. It is also ℚ(√(−1),√3,√5,√23,√13).

Source: K. Rubin and A. Silverberg, *Twists of elliptic curves of rank at least four*,
[Proposition 2.3 and Definition 3.1, pp. 3–5](https://webapps.math.uci.edu/~asilverb/bibliography/rankfour.pdf#page=4). -/
public theorem six_legendre_abscissas_and_five_independent_ordinate_square_classes :
    (∀ i,Function.Injective (perm i) ∧ acts (abc i).1 (abc i).2.1 (abc i).2.2 (perm i)) ∧
    (∀ a b c p,Function.Injective p → acts a b c p → ∃ i,abc i=(a,b,c) ∧ p=perm i) ∧
    (∀ i,image i 3=(![3,-3/4,-2/25,-7/20,2/23,7/13]:Fin 6 → ℚ) i ∧
      f (image i 3)=21*delta i*coeff i^2) ∧
    (∀ s : Finset (Fin 5),IsSquare (∏ i∈s,delta i.succ) ↔ s=∅) ∧ Module.finrank ℚ K5=32 := by
  refine ⟨?_,full,by decide +kernel,by decide +kernel,dim5⟩
  intro i; refine ⟨?_,?_⟩
  · exact (by decide +kernel : ∀ i a b,perm i a=perm i b → a=b) i
  · exact (by decide +kernel : ∀ i j,(abc i).2.2*root j+1≠0 ∧ (abc i).1*root j+(abc
    i).2.1=root (perm i j)*((abc i).2.2*root j+1)) i

end MetaMathlibExt
