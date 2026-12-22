/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Real Finset

/-- **The worst translated fourth-moment ratio has a transition at fourth moment three.**
For a finite probability law with mean zero, variance one, vanishing third moment and fourth
moment $B$, maximize $E[(X+t)^4]/E[(X+t)^2]^2$ over all real shifts $t$. For $B\ge3$
the maximum is $B$ and only zero attains it. For $B<3$ it is $1+4/(5-B)$ and equality
holds exactly at $t^2=(3-B)/2$. The moment identities suffice algebraically even for signed
weights of total mass one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 9.1, p. 248, and Exercise 9.1, p. 270. The book defines the
raw fourth-to-squared-second moment ratio and asks for an example showing translation can make
it large. The exact envelope and all maximizing shifts for centered unit-variance finite laws of
zero third moment are proved here, with an algebraic extension to signed weights satisfying the
same moment equations. -/
theorem zero_skew_translated_moment_envelope {I : Type*} [Fintype I] (p x : I → ℝ)
    (mass : ∑ i, p i = 1) (mean : (∑ i, p i * x i) = 0)
    (second : (∑ i, p i * x i ^ 2) = 1)
    (third : (∑ i, p i * x i ^ 3) = 0) :
    let B := ∑ i, p i*x i^4
    let R := fun t : ℝ => (∑ i,p i*(x i+t)^4)/(∑ i,p i*(x i+t)^2)^2
    let M := if 3 ≤ B then B else 1+4/(5-B)
    IsGreatest (Set.range R) M ∧ ∀ t, R t = M ↔ if 3 ≤ B then t=0 else t^2=(3-B)/2 := by
  intro B R M
  have eval t : R t = (B+6*t^2+t^4)/(1+t^2)^2 := by
    have two i : p i*(x i+t)^2 = p i*x i^2+(p i*x i)*(2*t)+p i*t^2 := by ring
    have four i : p i*(x i+t)^4 = p i*x i^4+(p i*x i^3)*(4*t)+(p i*x i^2)*(6*t^2)+
        (p i*x i)*(4*t^3)+p i*t^4 := by ring
    dsimp only [R]; simp_rw [two,four,sum_add_distrib,← sum_mul,mass,mean,third,second]
    dsimp [B]; ring
  have den (t : ℝ) : 0 < (1+t^2)^2 := by positivity
  by_cases branch : 3 ≤ B
  · have diff t : B*(1+t^2)^2-(B+6*t^2+t^4) = (B-1)*t^4+2*(B-3)*t^2 := by ring
    have bound t : R t ≤ M := by
      rw [eval]; dsimp only [M]; rw [ite_eq_left branch,div_le_iff₀ (den _),←sub_nonneg,diff]
      exact add_nonneg (mul_nonneg (by linarith) (by positivity))
        (mul_nonneg (by linarith) (sq_nonneg _))
    refine ⟨⟨⟨0,by simp [eval,M,branch]⟩,fun y ⟨t,ht⟩ => ht ▸ bound t⟩,?_⟩
    intro t; simp only [M,ite_eq_left branch]; rw [eval,div_eq_iff (den _).ne']; constructor
    · intro e; by_contra nt
      have strict : 0 < (B-1)*t^4 := mul_pos (by linarith) (by positivity)
      nlinarith only [e,diff t,strict,mul_nonneg (show 0≤2*(B-3) by linarith) (sq_nonneg t)]
    · rintro rfl; ring
  · have b0 : 0 < 5-B := by linarith
    have form t : (M-R t)*((1+t^2)^2*(5-B)) = (2*t^2-(3-B))^2 := by
      rw [eval]; dsimp only [M]; rw [ite_eq_right branch]; field_simp [(den t).ne',b0.ne']; ring
    have pos t : 0 < (1+t^2)^2*(5-B) := mul_pos (den t) b0
    have eq t : R t = M ↔ t^2=(3-B)/2 := by
      rw [← sub_eq_zero,show R t-M=-(M-R t) by ring,neg_eq_zero]
      rw [← mul_eq_zero_iff_right (pos t).ne',form,sq_eq_zero_iff]
      constructor <;> intro e <;> linarith
    refine ⟨⟨⟨sqrt ((3-B)/2),(eq _).mpr (sq_sqrt (by linarith))⟩,?_⟩,by simpa [branch] using eq⟩
    rintro _ ⟨t,rfl⟩; apply sub_nonneg.mp
    exact (mul_nonneg_iff_of_pos_right (pos t)).mp ((form t).symm ▸ sq_nonneg _)

end MathlibExt.Probability
