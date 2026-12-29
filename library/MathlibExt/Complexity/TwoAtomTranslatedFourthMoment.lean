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

namespace MathlibExt.Complexity
open Real

/-- **Translating a two-atom variable can maximize its raw fourth-moment ratio.**
For distinct atom values and positive probabilities $p,1-p$, the ratio of the fourth
moment to the square of the second moment never exceeds $1/\min(p,1-p)$ under translation.
One of the two shifts which sends an atom to zero attains that value. In particular a
sign variable can have ratio exactly one before translation and arbitrarily large ratio
after adding one. All moments here are about zero, not the moving mean.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition: Exercise 9.1 (§9.7, p. 270) asks for a b-reasonable variable whose
translate by one fails a prescribed larger bound B. The bound for every translate is
Proposition 9.5 (§9.1, p. 249) applied to the translate, whose least atom mass is
$\min(p,1-p)$ (not read; unverified). Example 9.2 (p. 249) computes the ratio of a biased
Bernoulli variable with an atom at zero (not read; unverified); the theorem states that the
larger ratio of the two shifts sending an atom to zero is $1/\min(p,1-p)$. This concerns raw
moments, not central kurtosis. -/
theorem two_atom_translated_fourth_moment :
    let R := fun (p a b : ℝ) => (p*a^4+(1-p)*b^4)/(p*a^2+(1-p)*b^2)^2
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : ℝ, x ≠ y →
      (∀ s : ℝ, R p (x+s) (y+s) ≤ 1/min p (1-p)) ∧
        max (R p 0 (y-x)) (R p (x-y) 0) = 1/min p (1-p)) ∧
      ∀ b B : ℝ, 1 < b → b < B → ∃ p ∈ Set.Ioo (0 : ℝ) 1,
        R p 1 (-1) = 1 ∧ R p (1+1) (-1+1) > B := by
  intro R
  have moments (p a b : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) (ne : a ≠ b) : 0<p*a^2+(1-p)*b^2 := by
    rcases eq_or_ne a 0 with rfl|h
    · have bn := ne.symm; simp only [ne_eq] at bn
      nlinarith only [mul_pos (sub_pos.mpr hp.2) (sq_pos_of_ne_zero bn)]
    · exact add_pos_of_pos_of_nonneg (mul_pos hp.1 (sq_pos_of_ne_zero h))
        (mul_nonneg (sub_nonneg.mpr hp.2.le) (sq_nonneg _))
  constructor
  · intro p hp x y ne; let m := min p (1-p)
    have mp : 0<m := lt_min hp.1 (sub_pos.mpr hp.2)
    have ml : m≤p := min_le_left ..; have mr : m≤1-p := min_le_right ..
    refine ⟨?_,?_⟩
    · intro s; let a := x+s; let b := y+s
      have M := moments p a b hp (fun e => ne (add_right_cancel e))
      change _/(p*a^2+(1-p)*b^2)^2 ≤ 1/m
      apply (div_le_div_iff₀ (sq_pos_of_pos M) mp).mpr
      have pa := mul_nonneg hp.1.le (sub_nonneg.mpr ml)
      have pb := mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr mr)
      have pq := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
      nlinarith only [mul_nonneg pa (pow_nonneg (sq_nonneg a) 2),
        mul_nonneg pb (pow_nonneg (sq_nonneg b) 2),
        mul_nonneg pq (mul_nonneg (sq_nonneg a) (sq_nonneg b))]
    · have zx := sub_ne_zero.mpr ne; have zy := sub_ne_zero.mpr ne.symm
      have a : R p 0 (y-x)=1/(1-p) := by dsimp [R]; field_simp [zy,(sub_pos.mpr hp.2).ne']; ring
      have b : R p (x-y) 0=1/p := by dsimp [R]; field_simp [zx,hp.1.ne']; ring
      rw [a,b]; rcases le_total p (1-p) with h|h
      · rw [min_eq_left h,max_eq_right (one_div_le_one_div_of_le hp.1 h)]
      · rw [min_eq_right h,max_eq_left (one_div_le_one_div_of_le (sub_pos.mpr hp.2) h)]
  · intro b B hb hB; let p := 1/(B+1); have pos : 0<B+1 := by linarith
    have hp : p∈Set.Ioo (0:ℝ) 1 := ⟨one_div_pos.mpr pos,(div_lt_one pos).mpr (by linarith)⟩
    refine ⟨p,hp,by norm_num [R],?_⟩; norm_num [R,p]; field_simp; linarith

end MathlibExt.Complexity
