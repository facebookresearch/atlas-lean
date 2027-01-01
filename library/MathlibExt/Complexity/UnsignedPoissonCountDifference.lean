/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A sixth even moment resolves the two branches of a folded Poisson difference fit.**
For two independent Poisson counts observe only their unsigned difference. Write
$s$ for the sum of the rates and $x$ for their squared difference. At fixed second
moment the fourth moment can coincide for two genuinely different parameter pairs:
the alternatives reflect $x$ about $3/4$. Their sixth moments then differ by the
contrast separation times $9+16xy$, independent of the common second moment. Even
off exact equality, the fourth and a corrected sixth reading jointly give a uniform
linear error bound for the squared rate contrast.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up independent sampling. The moment
ambiguity for unsigned differences of Poisson counts is proved here. -/
theorem unsigned_poisson_count_difference :
    let M := fun s x : ℝ => s+x
    let F := fun s x : ℝ => x^2+6*x*s+3*s^2+4*x+s
    let H := fun s x : ℝ => x^3+15*x^2*s+45*x*s^2+15*s^3+20*x^2+75*x*s+15*s^2+16*x+s
    let ok := fun s x : ℝ => 0≤x ∧ sqrt x<s
    (∀ s x t y : ℝ,ok s x → ok t y → M s x=M t y →
      (F s x=F t y → H s x-H t y= -(x-y)*(9+16*x*y)) ∧
          (F s x=F t y ∧ H s x=H t y ↔ s=t ∧ x=y) ∧
          |x-y|≤max (2*|F s x-F t y|) (|H s x-H t y-15*M s x*(F s x-F t y)|/6)) ∧
      (∃ s x t y : ℝ,ok s x ∧ ok t y ∧ x≠y ∧ M s x=M t y ∧ F s x=F t y) := by
  intro M F H ok
  constructor
  · intro s x t y hx hy eq; dsimp only [M] at eq; have sub : t=s+x-y := by linarith only [eq]
    have diff : F s x-F t y=(x-y)*(3-2*(x+y)) := by rw [sub]; dsimp [F]; ring
    have same : F s x=F t y ↔ x=y ∨ x+y=3/2 := by
      rw [←sub_eq_zero,diff,mul_eq_zero]; constructor <;> rintro (h|h)
      · exact Or.inl (sub_eq_zero.mp h)
      · right; linarith only [h]
      · left; rw [h]; ring
      · right; linarith only [h]
    have sixth (ff : F s x=F t y) : H s x-H t y= -(x-y)*(9+16*x*y) := by
      rcases same.mp ff with e|e
      · rw [e] at eq ⊢; rw [show t=s by linarith only [eq]]; ring
      · rw [sub]; have sum : y=3/2-x  := by linarith only [e]
        rw [sum]; dsimp [H]; ring
    refine ⟨sixth,⟨?_,?_⟩,?_⟩
    · rintro ⟨ff,hh⟩; have id := sixth ff; rw [hh,sub_self,neg_mul,zero_eq_neg] at id
      have pos : 0<9+16*x*y := by nlinarith only [mul_nonneg hx.1 hy.1]
      have xy := sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right pos.ne')
      exact ⟨by linarith only [eq,xy],xy⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · let u := x+y; let v := 16*(u^2-x*y)-40*u+15
      have h6 : H s x-H t y-15*M s x*(F s x-F t y)=(x-y)*v := by
        rw [sub]; dsimp [F,M,H,u,v]; ring
      rw [h6,diff,abs_mul,abs_mul]; change _≤max (2*(|x-y| * |3-2*u|)) _
      by_cases big : 1/2≤|3-2*u|
      · apply le_trans _ (le_max_left ..)
        linarith only [mul_le_mul_of_nonneg_left big (abs_nonneg (x-y))]
      · apply le_trans _ (le_max_right ..); have narrow := abs_lt.mp (lt_of_not_ge big)
        have pos : 5/4≤u := by linarith only [narrow.2]
        have cap : u≤7/4 := by linarith only [narrow.1]
        have low : v≤ -6 := by
          dsimp only [v]; nlinarith only [cap,mul_nonneg hx.1 hy.1,
            mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr pos)]
        rw [abs_of_nonpos (by linarith only [low] : v≤0)]
        linarith only [mul_le_mul_of_nonneg_left low (abs_nonneg (x-y))]
  · have small : sqrt (1/4)<15/4 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
    have big : sqrt (5/4)<11/4 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact ⟨15/4,1/4,11/4,5/4,⟨by norm_num,small⟩,⟨by norm_num,big⟩,
      by norm_num,by norm_num [M],by norm_num [F]⟩

end MathlibExt.Probability
