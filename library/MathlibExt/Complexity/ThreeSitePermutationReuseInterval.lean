/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Three centered sign-replica parities bound the fraction sharing their site permutation.**
Three sites have conditional sign means in $[-1,1]$ summing to zero. Read one fixed
position in each of several independent sign words after uniformly permuting their sites.
With probability $0<r\le1$ all words share the permutation; otherwise their permutations
are independent. The reuse decision and permutations are jointly independent of the sign
words, which share the same site means. Let $A>0,B$ be the pair and triple parity means.
Exactly the rates
satisfying $3A/2+|B|\le r$ and $2rB^2\le A^3$ are possible in that range. Every such
rate is realized by three bounded site means, allowing equal means and deterministic
sites. At a feasible rate the four-word parity mean is $3A^2/(2r)$, so it identifies $r$.
The regression uses nonzero triple parities for two different strict interior models.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, expresses Boolean noise stability using Fourier
levels. The interval for shared-permutation reuse is derived here. -/
theorem three_site_permutation_reuse_interval (A B : ℝ) (pA : 0 < A) :
    let ok := fun x y z : ℝ => x∈Icc (-1:ℝ) 1 ∧ y∈Icc (-1:ℝ) 1 ∧ z∈Icc (-1:ℝ) 1 ∧ x+y+z=0
    let mom := fun (r x y z : ℝ) (k : ℕ) => r*(x^k+y^k+z^k)/3
    let fit := fun r x y z => ok x y z ∧ mom r x y z 2=A ∧ mom r x y z 3=B
    (∀ r∈Ioc (0:ℝ) 1,(∃ x y z,fit r x y z) ↔ 3*A/2+|B|≤r ∧ 2*r*B^2≤A^3) ∧
      (∀ r∈Ioc (0:ℝ) 1,∀ x y z,fit r x y z → mom r x y z 4=3*A^2/(2*r)) := by
  intro ok mom fit; constructor
  · intro r hr
    let v := A/r; let s := B/r
    have V : v*r=A := div_mul_cancel₀ _ hr.1.ne'; have S : s*r=B := div_mul_cancel₀ _ hr.1.ne'
    have pv : 0<v := div_pos pA hr.1
    have bound : 3*A/2+|B|≤r ↔ 3*v/2+|s|≤1 := by
      rw [←V,←S,abs_mul,abs_of_pos hr.1]
      calc _ ↔ (3*v/2+|s|)*r≤1*r := by ring_nf
           _ ↔ _ := mul_le_mul_iff_left₀ hr.1
    have skew : 2*r*B^2≤A^3 ↔ 2*s^2≤v^3 := by
      rw [←V,←S]
      calc _ ↔ (2*s^2)*r^3≤v^3*r^3 := by ring_nf
           _ ↔ _ := mul_le_mul_iff_left₀ (pow_pos hr.1 3)
    rw [bound,skew]; constructor
    · rintro ⟨x,y,z,⟨px,py,pz,zero⟩,a,b⟩; have ez : z= -(x+y) := by linarith only [zero]
      subst z; dsimp only [mom] at a b
      have v0 : v=(x^2+y^2+(x+y)^2)/3 := by apply mul_right_cancel₀ hr.1.ne'; linear_combination V-a
      have s0 : s= -x*y*(x+y) := by apply mul_right_cancel₀ hr.1.ne'; linear_combination S-b
      rw [v0,s0]; constructor
      · rw [←le_sub_iff_add_le',abs_le]; constructor
        · nlinarith only [mul_nonneg (mul_nonneg (by linarith only [px.1] : 0≤1+x)
            (by linarith only [py.1] : 0≤1+y)) (by linarith only [pz.1] : 0≤1-(x+y))]
        · nlinarith only [mul_nonneg (mul_nonneg (by linarith only [px.2] : 0≤1-x)
            (by linarith only [py.2] : 0≤1-y)) (by linarith only [pz.2] : 0≤1+(x+y))]
      · nlinarith only [sq_nonneg ((x-y)*(2*x+y)*(x+2*y))]
    · rintro ⟨box,disc⟩; let d := Real.sqrt (v/2)
      have dpos : 0<d := Real.sqrt_pos.mpr (by positivity)
      have square : d^2=v/2 := Real.sq_sqrt (by positivity)
      have small : d≤1 := by nlinarith only [box,abs_nonneg s,square,sq_nonneg (d-1)]
      have cub : d^6=(v/2)^3 := by rw [show d^6=(d^2)^3 by ring,square]
      have lim : |s|≤2*d^3 := by
        apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp; rw [sq_abs]
        nlinarith only [disc,cub]
      let C := fun t : ℝ => t^3-3*v*t/2-s
      have cv : Continuous C := by dsimp only [C]; fun_prop
      have L : C (-1)≤0 := by dsimp only [C]; linarith only [box,neg_abs_le s]
      have U : 0≤C 1 := by dsimp only [C]; linarith only [box,le_abs_self s]
      have d3 := congrArg (fun z : ℝ => z*d) square
      change d^2*d=(v/2)*d at d3
      have midL : 0≤C (-d) := by dsimp only [C]; nlinarith only [le_abs_self s,lim,d3]
      have midU : C d≤0 := by dsimp only [C]; nlinarith only [neg_abs_le s,lim,d3]
      obtain ⟨x,px,ex⟩ := intermediate_value_Icc (neg_le_neg small) cv.continuousOn ⟨L,midL⟩
      obtain ⟨z,pz,ez⟩ := intermediate_value_Icc small cv.continuousOn ⟨midU,U⟩
      have xz : x<z := by linarith only [px.2,pz.1,dpos]
      dsimp only [C] at ex ez
      have eq : x^2+x*z+z^2=3*v/2 := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr xz.ne); linear_combination ex-ez
      refine ⟨x,-(x+z),z,⟨⟨px.1,by linarith only [px.2,dpos]⟩,
        ⟨by linarith only [px.2,pz.2,dpos],by linarith only [px.1,pz.1,dpos]⟩,
        ⟨by linarith only [pz.1,dpos],pz.2⟩,by ring⟩,?_,?_⟩
      · dsimp only [mom]; linear_combination (2*r/3)*eq+V
      · dsimp only [mom]; linear_combination r*(ex-x*eq)+S
  · intro r hr x y z h; obtain ⟨⟨_,_,_,zero⟩,a,_⟩ := h
    have ez : z= -(x+y) := by linarith only [zero]
    subst z; dsimp only [mom] at a ⊢
    apply (eq_div_iff (mul_pos (by norm_num) hr.1).ne').mpr; rw [←a]; ring

end MathlibExt.Probability
