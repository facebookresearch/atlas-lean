/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Uniform replacement in pair-conditioned collision meters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan interprets collision probability as independent-draw
agreement. The local fair replacement and the gain calibration from pair-only readings are defined
here.
-/

@[expose] public section
namespace MathlibExt.Probability.DilutedPairCollisionGain

/-- **Unsigned excess of pair-conditioned collision over a fair reply.** Restrict
both independent draws to a two-label menu of positive masses $a,b$. Keep each reply with
probability $0≤g≤1$, using independent flags independent of the draws. Otherwise use a fresh
fair label, independently across replies and of the draws and flags. The first label has
reply probability $p=g a/(a+b)+(1-g)/2$, so the collision probability is $K=p^2+(1-p)^2$.
The instrument value below is the nonnegative square root of $2K-1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan interprets collision as agreement of independent
draws. The fair replacement within a restricted menu is defined here. -/
noncomputable def excess (g a b : ℝ) := g*|b-a|/(a+b)

private theorem inside (g a b : ℝ) (pg : 0 < g) (pa : 0 < a) (pb : 0 < b) : excess g a b < g := by
  rw [excess,div_lt_iff₀ (add_pos pa pb),mul_lt_mul_iff_right₀ pg]
  exact abs_lt.mpr (by constructor <;> linarith)

/-- **Three distinct masses calibrate the gain; two levels have an exact gain interval.**
Take positive masses $a<b<c$ and a keep probability strictly above zero and
at most one. The outer pair has the largest excess. Its excess and the other
two alone yield the squared gain by the displayed formula, with a strictly
positive denominator; the order need not be supplied to select the largest.
By contrast take any two nonempty classes of labels. If all within-class
excesses are zero and all cross-class excesses have the same positive value
$k$, a candidate gain in $(0,1]$ fits some positive masses exactly when it is
strictly greater than $k$. No report on a pooled three-label sample is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, collision probability, p. 180. Vadhan considers collision probabilities. Calibration of an
unknown uniform replacement rate without a three-label reading is proved here. -/
theorem calibration {I : Type*} (side : I → Bool) (i j : I) (apart : side i ≠ side j)
    (a b c g k : ℝ) (pa : 0 < a) (ab : a < b) (bc : b < c)
    (pg : g ∈ Set.Ioc (0 : ℝ) 1) (pk : 0 < k) :
    let e := excess g a b; let f := excess g b c; let l := excess g a c
    (e<l ∧ f<l ∧ 0<e+f-l ∧ g^2=l*e*f/(e+f-l)) ∧
      ∀ G∈Set.Ioc (0:ℝ) 1,(∃ x : I → ℝ,(∀ s,0<x s) ∧
        ∀ s t,excess G (x s) (x t)=(if side s=side t then 0 else k)) ↔ k<G := by
  intro e f l
  have pb := pa.trans ab; have pc := pb.trans bc; have ac := ab.trans bc
  have E : e=g*(b-a)/(a+b) := by simp [e,excess,abs_of_pos (sub_pos.mpr ab)]
  have F : f=g*(c-b)/(b+c) := by simp [f,excess,abs_of_pos (sub_pos.mpr bc)]
  have L : l=g*(c-a)/(a+c) := by simp [l,excess,abs_of_pos (sub_pos.mpr ac)]
  have pe : 0<e := E ▸ div_pos (mul_pos pg.1 (sub_pos.mpr ab)) (add_pos pa pb)
  have pf : 0<f := F ▸ div_pos (mul_pos pg.1 (sub_pos.mpr bc)) (add_pos pb pc)
  have pl : 0<l := L ▸ div_pos (mul_pos pg.1 (sub_pos.mpr ac)) (add_pos pa pc)
  have diff : g^2*(e+f-l)=l*e*f := by rw [E,F,L]; field_simp; ring
  have gap := pos_of_mul_pos_right (diff.symm ▸ mul_pos (mul_pos pl pe) pf) (sq_nonneg g)
  refine ⟨⟨?_,?_,gap,(eq_div_iff gap.ne').mpr diff⟩,?_⟩
  · rw [E,L,div_lt_div_iff₀ (add_pos pa pb) (add_pos pa pc)]
    nlinarith only [mul_pos (mul_pos pg.1 pa) (sub_pos.mpr bc)]
  · rw [F,L,div_lt_div_iff₀ (add_pos pb pc) (add_pos pa pc)]
    nlinarith only [mul_pos (mul_pos pg.1 pc) (sub_pos.mpr ab)]
  · intro G hg; constructor
    · rintro ⟨x,pos,fit⟩; have z := fit i j; rw [ite_eq_right apart] at z
      exact z ▸ inside G _ _ hg.1 (pos i) (pos j)
    · intro lt; let h := (G+k)/(G-k); have den := sub_pos.mpr lt
      have diff : 1<h := by dsimp only [h]; rw [lt_div_iff₀ den]; linarith
      have hit : excess G 1 h=k := by
        rw [excess,abs_of_pos (sub_pos.mpr diff),div_eq_iff (by linarith : 1+h≠0)]
        dsimp [h]; field_simp; ring
      refine ⟨fun s ↦ if side s then h else 1,fun s ↦ ?_,fun s t ↦ ?_⟩
      · change 0<(if side s then h else 1); split <;> linarith
      · have sym : excess G h 1=excess G 1 h := by simp [excess,abs_sub_comm,add_comm]
        dsimp only; cases hs : side s <;> cases ht : side t <;> simp [excess] at hit sym ⊢ <;> grind

end MathlibExt.Probability.DilutedPairCollisionGain
