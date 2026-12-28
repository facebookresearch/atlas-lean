/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset

/-- **Coordinate averaging and centering split all product cross moments.**
For independent finite coordinates $x,y$, average over $y$ and write each score as its
conditional mean and centered fluctuation. The two mixed mean–fluctuation products have
expectation zero. Scaling the two fluctuations by $r$ and $s$ gives a cross moment equal
to the mean-part inner product plus $rs$ times the fluctuation inner product. This includes
the original inner product when both scales are one. Algebraically only the inner weights
need sum to one; the outer weights are arbitrary.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.8, p. 236, asks for the projection-plus-fluctuation
decomposition and splitting of the inner product on a product probability space. For a
distinguished finite factor and its finite complement, we prove the decomposition, both cross
orthogonalities, and the polarized noise formula for separate real rates, requiring only
normalization of the inner weights and allowing arbitrary real outer weights. -/
theorem coordinate_cross_moment_split {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (hq : ∑ j, q j = 1) (f g : I → J → ℝ) :
    let E := fun (u : I → J → ℝ) i => ∑ j,q j*u i j
    let L := fun (u : I → J → ℝ) i j => u i j-E u i
    let ip := fun (u v : I → J → ℝ) => ∑ i,p i*∑ j,q j*(u i j*v i j)
    let C := fun u i (_ : J) => E u i
    let T := fun (r : ℝ) (u : I → J → ℝ) i j => E u i+r*L u i j
    (∀ i j,f i j=C f i j+L f i j) ∧ ip (C f) (L g)=0 ∧ ip (L f) (C g)=0 ∧
      ip f g=ip (C f) (C g)+ip (L f) (L g) ∧
      ∀ r s : ℝ, ip (T r f) (T s g)=ip (C f) (C g)+(r*s)*ip (L f) (L g) := by
  classical
  intro E L ip C T
  have cent u i : (∑ j,q j*L u i j)=0 := by
    dsimp only [L]; simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hq,one_mul]; exact sub_self _
  have orth u v : ip (C u) (L v)=0 := by
    have e i j : q j*(C u i j*L v i j)=E u i*(q j*L v i j) := by dsimp [C]; ring
    dsimp only [ip]; simp_rw [e,←mul_sum,cent,mul_zero,sum_const_zero]
  have sym u v : ip u v=ip v u := by dsimp only [ip]; simp_rw [mul_comm (u _ _) (v _ _)]
  have tform r s : ip (T r f) (T s g)=ip (C f) (C g)+(r*s)*ip (L f) (L g) := by
    have e i j : q j*(T r f i j*T s g i j)=q j*(C f i j*C g i j)+
        s*(q j*(C f i j*L g i j))+r*(q j*(L f i j*C g i j))+(r*s)*(q j*(L f i j*L g i j)) := by
      dsimp only [T,C]; ring
    dsimp only [ip]; simp_rw [e,sum_add_distrib,←mul_sum,mul_add]
    have push (c : ℝ) (h : I → ℝ) : (∑ i,p i*(c*h i))=c*(∑ i,p i*h i) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    simp_rw [sum_add_distrib,push]; change ip (C f) (C g)+s*ip (C f) (L g)+r*ip (L f) (C g)+_= _
    rw [orth,sym (L f) (C g),orth]; ring
  have iden u : T 1 u=u := by funext i j; dsimp [T,L]; ring
  refine ⟨fun i j => by dsimp [C,L]; ring,orth f g,(sym _ _).trans (orth g f),?_,tform⟩
  simpa only [iden,one_mul] using tform 1 1

end MathlibExt.Probability
