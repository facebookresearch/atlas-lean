/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **The possible third moments of a Bernoulli bias form an attained interval.**
Let $0<a<1$ and $a^2<b<a$ be the first two moments of a bias in $[0,1]$. Over finite
probability mixtures, the exact range for its third moment $c$ is from $b^2/a$ to
$b-(a-b)^2/(1-a)$. Every such triple has a realization on the three points $0,x,1$
with $x=(b-c)/(a-b)$. The third moment is the probability of three successes in three
conditionally independent trials sharing that bias.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks for the law obtained by mixing
independent bits over a uniform latent bias. The exact third-moment range at nondegenerate fixed
first and second bias moments, and realization by a distribution on zero, one interior point and
one, are proved here. -/
theorem bernoulli_third_moment_range (a b c : ℝ) (apos : 0 < a) (top : a < 1)
    (var : a ^ 2 < b) (gap : b < a) :
    let fits := fun {I : Type} [Fintype I] (p u : I → ℝ) =>
      (∀ i,0≤p i ∧ u i∈Set.Icc (0:ℝ) 1) ∧ (∑ i,p i)=1 ∧
        (∑ i,p i*u i)=a ∧ (∑ i,p i*u i^2)=b ∧ (∑ i,p i*u i^3)=c
    let x := (b-c)/(a-b)
    let w := (a-b)/(x*(1-x))
    let p := ![1-a-(a-b)/x,w,a-(a-b)/(1-x)]
    b^2/a < b-(a-b)^2/(1-a) ∧
      ((∃ (k : ℕ) (q u : Fin k → ℝ), fits q u) ↔ b^2/a≤c ∧ c≤b-(a-b)^2/(1-a)) ∧
      (b^2/a≤c → c≤b-(a-b)^2/(1-a) → 0<x ∧ x<1 ∧ fits p ![0,x,1]) := by
  classical
  intro fits x w p
  have d : 0<a-b := sub_pos.mpr gap
  have s : 0<1-a := sub_pos.mpr top
  have construct (lo : b^2/a≤c) (hi : c≤b-(a-b)^2/(1-a)) :
      0<x ∧ x<1 ∧ fits p ![0,x,1] := by
    have h₁ := (div_le_iff₀ apos).mp lo
    have h₂ : (a-b)^2≤(b-c)*(1-a) := (div_le_iff₀ s).mp (by linarith only [hi])
    have eq : x*(a-b)=b-c := div_mul_cancel₀ _ d.ne'
    have bottom : a-b≤(1-a)*x := by
      apply le_of_mul_le_mul_right _ d; nlinarith only [h₂,eq,congrArg (·*(1-a)) eq]
    have upper : a*x≤b := by
      apply le_of_mul_le_mul_right _ d; nlinarith only [h₁,eq,congrArg (a*·) eq]
    have xp : 0<x := by
      by_contra! bad; linarith only [bottom,d,mul_nonpos_of_nonneg_of_nonpos s.le bad]
    have xt : x<1 := by
      by_contra! bad; nlinarith only [upper,gap,mul_le_mul_of_nonneg_left bad apos.le]
    have rem := sub_pos.mpr xt
    have p₀ : 0≤1-a-(a-b)/x := sub_nonneg.mpr ((div_le_iff₀ xp).mpr bottom)
    have p₁ : 0≤w := div_nonneg d.le (mul_pos xp rem).le
    have p₂ : 0≤a-(a-b)/(1-x) := sub_nonneg.mpr ((div_le_iff₀ rem).mpr (by linarith only [upper]))
    refine ⟨xp,xt,?_,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [p,p₀,p₁,p₂,xp.le,xt.le]
    all_goals rw [Fin.sum_univ_three]
    · change 1-a-(a-b)/x+w+(a-(a-b)/(1-x))=1
      dsimp only [w]; field_simp; ring
    · change (1-a-(a-b)/x)*0+w*x+(a-(a-b)/(1-x))*1=a
      dsimp only [w]; field_simp; ring
    · change (1-a-(a-b)/x)*0^2+w*x^2+(a-(a-b)/(1-x))*1^2=b
      dsimp only [w]; field_simp; ring
    · change (1-a-(a-b)/x)*0^3+w*x^3+(a-(a-b)/(1-x))*1^3=c
      dsimp only [w]; field_simp; linear_combination (x^2-x)*eq
  have interior : b^2/a < b-(a-b)^2/(1-a) := by
    apply (div_lt_iff₀ apos).mpr
    have strict := mul_pos (sub_pos.mpr var) d
    field_simp [s.ne']; nlinarith only [strict]
  refine ⟨interior,⟨?_,fun h => ⟨3,p,![0,x,1],(construct h.1 h.2).2.2⟩⟩,construct⟩
  rintro ⟨k,q,u,h,one,first,second,third⟩
  have left t : 0≤c-2*t*b+t^2*a := by
    have e := sum_nonneg (s := univ) (fun i _ => mul_nonneg (mul_nonneg (h i).1 (h i).2.1)
      (sq_nonneg (u i-t)))
    have id i : q i*u i*(u i-t)^2=q i*u i^3-(2*t)*(q i*u i^2)+t^2*(q i*u i) := by ring
    simpa only [id,sum_add_distrib,sum_sub_distrib,←mul_sum,first,second,third] using e
  have right t : 0≤b-c-2*t*(a-b)+t^2*(1-a) := by
    have e := sum_nonneg (s := univ) (fun i _ =>
      mul_nonneg (mul_nonneg (h i).1 (sub_nonneg.mpr (h i).2.2))
      (sq_nonneg (u i-t)))
    have id i : q i*(1-u i)*(u i-t)^2=
        q i*u i^2-q i*u i^3-2*t*(q i*u i-q i*u i^2)+t^2*(q i-q i*u i) := by ring
    simpa only [id,sum_add_distrib,sum_sub_distrib,←mul_sum,first,second,third,one] using e
  constructor
  · apply (div_le_iff₀ apos).mpr; have v := left (b/a)
    field_simp [apos.ne'] at v; nlinarith only [v]
  · suffices (a-b)^2/(1-a)≤b-c by linarith only [this]
    apply (div_le_iff₀ s).mpr; have v := right ((a-b)/(1-a))
    field_simp [s.ne'] at v; nlinarith only [v]

end MathlibExt.Probability
