/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **A third retained draw is needed only for a uniform match-triggered ticket loss.**
A bag has three names and a known positive normalized composition $p$. Compare a draw to
an independent name with unknown positive normalized law $q$. If the two agree, remove
one ticket of that name with probability $w$ in $(0,1]$; otherwise the bag stays intact.
Draw independently with replacement conditional on the resulting *same* bag. Center each
named indicator at
its original probability and divide by that probability. Read its mean and the mixed
products from different draws at each pair of distinct names. With a nonuniform trigger
law these readings determine its law, the loss probability and the depletion scale
$u=1/(N-1)$ for bag size $N>1$. For uniform triggers the competing trigger must also be
uniform. The first two reports then coincide exactly for equal $u^2w$; physical constraints
can still identify $u,w$. One additional three-draw mixed product at all three distinct names
resolves every ambiguity. The algebra permits
positive real scales and loss weights, with arbitrary real normalized tables. In a physical
bag both source laws are positive and the original masses come from integer ticket counts.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite product draws. The
matched-ticket depletion audit and exceptional depth are derived here. -/
theorem match_loss_depletion_depth (p q Q : Fin 3 → ℝ) (u v w W : ℝ)
    (norm : (∑ i, p i) = 1 ∧ (∑ i, q i) = 1 ∧ (∑ i, Q i) = 1)
    (pos : 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < W) :
    let mass := fun (q : Fin 3 → ℝ) w => w*(∑ i,p i*q i)
    let one := fun (q : Fin 3 → ℝ) u w i => u*(mass q w-w*q i)
    let two := fun (q : Fin 3 → ℝ) u w i j => u^2*(mass q w-w*(q i+q j))
    let three := fun (q : Fin 3 → ℝ) u w => u^3*(mass q w-w*(q 0+q 1+q 2))
    let eq12 := (∀ i,one q u w i=one Q v W i) ∧ (∀ i j,i≠j → two q u w i j=two Q v W i j)
    let flat := fun z : Fin 3 → ℝ => ∀ i,z i=1/3
    (eq12 ↔ (q=Q ∧ u=v ∧ w=W) ∨ (flat q ∧ flat Q ∧ u^2*w=v^2*W)) ∧
      ((eq12 ∧ three q u w=three Q v W) ↔ q=Q ∧ u=v ∧ w=W) := by
  intro mass one two three eq12 flat
  have uniform (z : Fin 3 → ℝ) (h : flat z) c : mass z c=c/3 := by
    change ∀ i,z i=1/3 at h; dsimp only [mass]; simp_rw [h]; rw [←sum_mul,norm.1]; ring
  have flatOf (z : Fin 3 → ℝ) (total : (∑ i,z i)=1) (const : ∀ i j,z i=z j) : flat z := by
    intro j; have e : (∑ i : Fin 3,z i)=∑ _ : Fin 3,z j := sum_congr rfl fun i _ => const i j
    rw [total,sum_const,card_univ] at e; change 1=3 • z j at e
    norm_num only [nsmul_eq_mul,Nat.cast_ofNat] at e; linarith only [e]
  have coarse : eq12 ↔ (q=Q ∧ u=v ∧ w=W) ∨ (flat q ∧ flat Q ∧ u^2*w=v^2*W) := by
    constructor
    · rintro ⟨m,t⟩
      by_cases fq : flat q
      · have fQ : flat Q := by
          apply flatOf Q norm.2.2; intro i j
          have e := m i; have f := m j; dsimp only [one] at e f; rw [fq i] at e; rw [fq j] at f
          apply mul_left_cancel₀ (mul_pos pos.2.1 pos.2.2.2).ne'; linear_combination e-f
        have z := t 0 1 (by decide); dsimp only [two] at z
        rw [uniform q fq,uniform Q fQ,fq 0,fq 1,fQ 0,fQ 1] at z
        exact Or.inr ⟨fq,fQ,by linear_combination -3*z⟩
      · obtain ⟨i,j,ne⟩ : ∃ i j,q i≠q j := by by_contra! z; exact fq (flatOf q norm.2.1 z)
        obtain ⟨k,ki,kj⟩ : ∃ k : Fin 3,k≠i ∧ k≠j := by fin_cases i <;> fin_cases j <;> decide
        have mi := m i; have mj := m j; have ti := t k i ki; have tj := t k j kj
        dsimp only [one] at mi mj; dsimp only [two] at ti tj
        have eq : u=v := by apply mul_right_cancel₀ (mul_ne_zero (mul_pos pos.1 pos.2.2.1).ne'
              (sub_ne_zero.mpr ne)); linear_combination -ti+tj+v*(mi-mj)
        subst v
        have scaled i : w*q i=W*Q i := by
          obtain ⟨j,ij⟩ : ∃ j : Fin 3,i≠j := by fin_cases i <;> decide
          have s := m j; have e := t i j ij; dsimp only [one] at s; dsimp only [two] at e
          apply mul_left_cancel₀ (pow_ne_zero 2 pos.1.ne'); linear_combination u*s-e
        have z := sum_congr (s₁:=univ) rfl fun i _ => scaled i
        rw [←mul_sum,←mul_sum,norm.2.1,norm.2.2,mul_one,mul_one] at z; subst W
        exact Or.inl ⟨funext fun i => mul_left_cancel₀ pos.2.2.1.ne' (scaled i),rfl,rfl⟩
    · rintro (⟨rfl,rfl,rfl⟩|⟨fq,fQ,e⟩)
      · exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
      · constructor
        · intro i; dsimp only [one]; rw [uniform q fq,uniform Q fQ,fq i,fQ i]; ring
        · intro i j _; dsimp only [two]; rw [uniform q fq,uniform Q fQ,fq i,fq j,fQ i,fQ j]
          linear_combination -e/3
  refine ⟨coarse,?_⟩; constructor
  · rintro ⟨h,e⟩; rcases coarse.mp h with h|⟨fq,fQ,tw⟩; · exact h
    dsimp only [three] at e; rw [uniform q fq,uniform Q fQ,fq 0,fq 1,fq 2,fQ 0,fQ 1,fQ 2] at e
    have eq : u=v := by
      apply mul_right_cancel₀ (mul_pos (sq_pos_of_pos pos.1) pos.2.2.1).ne'
      linear_combination -3*e/2-v*tw
    subst v; exact ⟨funext fun i => (fq i).trans (fQ i).symm,rfl,
      mul_left_cancel₀ (pow_ne_zero 2 pos.1.ne') tw⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨coarse.mpr (Or.inl ⟨rfl,rfl,rfl⟩),rfl⟩

end MathlibExt.Probability
