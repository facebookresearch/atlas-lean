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
open Real Set

/-- **A balanced input is exactly when a strong flip can imitate a weak two-bit channel.**
Two independent bits have interior success probabilities. Report only the signed change
in their sum after they flip independently of one another and of the inputs at a
common weak rate $0<r<1/2$. The four nonzero change bins determine the weak input
pair up to exchange. Their only possible other rate is
its complement, attainable precisely when the two original probabilities sum to one.
The compatible rival input pairs are specified by their sum and product.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers a product law with different bit
biases. The weak and strong flip-rate ambiguity from signed count changes is proved here. -/
theorem two_site_net_flip_aliases (p q r : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    let H := fun p q r : ℝ => (r*(1-r)*(p+q),r*(1-r)*(2-p-q),r^2*p*q,r^2*(1-p)*(1-q))
    (∀ P Q R : ℝ,H P Q R=H p q r ↔
      (R=r ∧ ((P=p ∧ Q=q) ∨ (P=q ∧ Q=p))) ∨
      (R=1-r ∧ p+q=1 ∧ P+Q=1 ∧ R^2*P*Q=r^2*p*q)) ∧
      ((∃ P∈Ioo (0:ℝ) 1,∃ Q∈Ioo (0:ℝ) 1,H P Q (1-r)=H p q r) ↔ p+q=1) := by
  intro H
  have pr := hr.1; have hi := hr.2
  have pos : 0<r*(1-r) := mul_pos pr (by linarith)
  have factor P Q R : H P Q R=H p q r ↔
      (R=r ∧ ((P=p ∧ Q=q) ∨ (P=q ∧ Q=p))) ∨
      (R=1-r ∧ p+q=1 ∧ P+Q=1 ∧ R^2*P*Q=r^2*p*q) := by
    constructor
    · intro h; obtain ⟨a,b,c,d⟩ := (show _ ∧ _ ∧ _ ∧ _ by simpa only [H,Prod.mk.injEq] using h)
      have e : R*(1-R)=r*(1-r) := by linear_combination (a+b)/2
      have sum : P+Q=p+q := by rw [e] at a; exact mul_left_cancel₀ pos.ne' a
      have roots : (R-r)*(R-(1-r))=0 := by linear_combination -e
      rcases mul_eq_zero.mp roots with m|m
      · have same := sub_eq_zero.mp m; subst R
        have prod : P*Q=p*q := by apply mul_left_cancel₀ (pow_ne_zero 2 pr.ne')
                                  linear_combination c
        have rt : (P-p)*(P-q)=0 := by linear_combination P*sum-prod
        rcases mul_eq_zero.mp rt with x|x
        · exact Or.inl ⟨rfl,Or.inl ⟨sub_eq_zero.mp x,by linarith only [sum,x]⟩⟩
        · exact Or.inl ⟨rfl,Or.inr ⟨sub_eq_zero.mp x,by linarith only [sum,x]⟩⟩
      · have same := sub_eq_zero.mp m; subst R
        have z : (1-2*r)*(1-(p+q))=0 := by linear_combination d-c+(1-r)^2*sum
        have eq := (mul_eq_zero.mp z).resolve_left (by linarith only [hi])
        exact Or.inr ⟨rfl,by linarith only [eq],by linarith only [eq,sum],c⟩
    · rintro (⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩|⟨rfl,f,g,h⟩)
      · rfl
      · simp only [H,Prod.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring⟩
      · simp only [H,Prod.mk.injEq]; refine ⟨?_,?_,h,?_⟩
        · rw [g,f]; ring
        · linear_combination (r*(1-r))*(f-g)
        · linear_combination h-(1-r)^2*g+r^2*f
  refine ⟨factor,⟨?_,?_⟩⟩
  · rintro ⟨P,_,Q,_,h⟩; rcases (factor _ _ _).mp h with l|k
    · linarith only [l.1,hi]
    · exact k.2.1
  · intro sum; let t := r^2*p*q/(1-r)^2
    have denom : 0<(1-r)^2 := sq_pos_of_pos (by linarith)
    have pt : 0<t := div_pos (mul_pos (mul_pos (sq_pos_of_pos pr) hp.1) hq.1) denom
    have pq : p*q≤1/4 := by
      rw [show q=1-p by linarith only [sum]]; nlinarith only [sq_nonneg (p-1/2)]
    have small : t<1/4 := by
      apply (div_lt_iff₀ denom).mpr; nlinarith only [mul_le_mul_of_nonneg_left pq (sq_nonneg r),hi]
    let w := sqrt (1-4*t); have w2 : w^2=1-4*t := sq_sqrt (by linarith)
    have lo : 0≤w := sqrt_nonneg _; have up : w<1 := by nlinarith only [pt,w2,lo,sq_nonneg (w-1)]
    refine ⟨(1-w)/2,⟨by linarith,by linarith⟩,(1+w)/2,⟨by linarith,by linarith⟩,?_⟩
    apply (factor _ _ _).mpr; refine Or.inr ⟨rfl,sum,by ring,?_⟩
    have eq := div_mul_cancel₀ (r^2*p*q) denom.ne'; change t*(1-r)^2=_ at eq
    linear_combination -(1-r)^2*w2/4+eq

end MathlibExt.Probability
