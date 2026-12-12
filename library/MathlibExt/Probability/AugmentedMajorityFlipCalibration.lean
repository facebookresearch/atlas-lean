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
# Changing an odd majority with two private voters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, majority repetition, p. 20; §2.3.1, independent votes, pp. 23–24. Vadhan uses independent
majority repetition. The controlled private-voter flip and the remaining background-polarity
ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AugmentedMajorityFlipCalibration

/-- **Five directional majority-change readings under private voter flips.** The
one-voter background has success probability $p$. The two added voters are mutually
independent and jointly independent of the entire background. They have
probabilities $a,b$ and all reported changes have efficiency $e$. Repeat the up and down
readings after complementing the first added voter. The fifth reading uses three iid
background voters; upward movement requires exactly one background success.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, majority repetition, p. 20; §2.3.1, independent votes, pp. 23–24. Vadhan repeats
independent votes and takes a majority. The controlled augmentation readouts are defined here. -/
def readings (p a b e : ℝ) := (e*(1-p)*a*b,e*p*(1-a)*(1-b),
  e*(1-p)*(1-a)*b,e*p*a*(1-b),e*(3*p*(1-p)^2)*a*b)

/-- **The first private bias is identifiable and there are at most two full fits.**
All three reference probabilities are interior and the efficiency is positive. Every
interior candidate with positive efficiency gives the same measurements exactly when its
background equals the reference or its complement, its first private bias agrees and its
second private bias and efficiency have the stated unique values. Both background branches
produce positive fits if efficiencies can be arbitrary positive gains. A probability gain
bound, when imposed, retains only the fits satisfying that bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, majority repetition, p. 20; §2.3.1, independent votes, pp. 23–24. Vadhan uses independent
majority votes. The directional calibration and the two explicit candidates are proved here. -/
theorem fibers (p a b e : ℝ) (pp : 0 < p ∧ p < 1) (pa : 0 < a ∧ a < 1)
    (pb : 0 < b ∧ b < 1) (pe : 0 < e) :
    let x := e*(1-p)*b; let y := e*p*(1-b)
    let g := fun P ↦ x/(1-P)+y/P; let bias := fun P ↦ (x/(1-P))/g P
    ∀ P : ℝ,0 < P → P < 1 → (0 < g P ∧ 0 < bias P ∧ bias P < 1) ∧
      ∀ A B E : ℝ,readings P A B E=readings p a b e ↔
        (P=p ∨ P=1-p) ∧ A=a ∧ B=bias P ∧ E=g P := by
  intro x y g bias P lo hi
  have dn := sub_pos.mpr hi; have xx : 0 < x := mul_pos (mul_pos pe (sub_pos.mpr pp.2)) pb.1
  have yy : 0 < y := mul_pos (mul_pos pe pp.1) (sub_pos.mpr pb.2)
  have s := div_pos xx dn; have t := div_pos yy lo; have pg : 0 < g P := add_pos s t
  have gb : g P*bias P=x/(1-P) := by dsimp only [bias]; field_simp [pg.ne']
  have gc : g P*(1-bias P)=y/P := by dsimp only [g] at *; linear_combination -gb
  refine ⟨⟨pg,div_pos s pg,(div_lt_one pg).mpr (lt_add_of_pos_right _ t)⟩,?_⟩
  intro A B E; simp only [readings,Prod.mk.injEq]; constructor
  · rintro ⟨up,down,flip,_,extra⟩
    have one : E*(1-P)*B=x := by dsimp only [x]; linear_combination up+flip
    have first : A=a := by
      apply mul_right_cancel₀ xx.ne'; dsimp only [x]; linear_combination up-A*one
    subst A; have two : E*P*(1-B)=y := by
      apply mul_right_cancel₀ (sub_pos.mpr pa.2).ne'; dsimp only [y]; linear_combination down
    have m := (eq_div_iff dn.ne').mpr (show E*B*(1-P)=x by linear_combination one)
    have n := (eq_div_iff lo.ne').mpr (show E*(1-B)*P=y by linear_combination two)
    have gain : E=g P := by dsimp only [g]; linarith only [m,n]
    have root : (P-p)*(P-(1-p))=0 := by
      apply mul_right_cancel₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<3) pa.1) xx).ne'
      dsimp only [x] at *; linear_combination -extra+3*P*(1-P)*a*one
    refine ⟨(mul_eq_zero.mp root).imp sub_eq_zero.mp sub_eq_zero.mp,rfl,?_,gain⟩
    apply mul_left_cancel₀ pg.ne'; rw [← gain] at gb ⊢; linear_combination m-gb
  · rintro ⟨root,hA,hB,hE⟩; subst A; subst B; subst E
    have one : g P*(1-P)*bias P=x := by rw [mul_right_comm,gb,div_mul_cancel₀ _ dn.ne']
    have two : g P*P*(1-bias P)=y := by rw [mul_right_comm,gc,div_mul_cancel₀ _ lo.ne']
    have v : P*(1-P)=p*(1-p) := by rcases root with rfl|rfl <;> ring
    dsimp only [x,y] at one two; exact ⟨by linear_combination a*one,by linear_combination (1-a)*two,
      by linear_combination (1-a)*one,by linear_combination a*two,
      by linear_combination 3*P*(1-P)*a*one+3*a*(e*(1-p)*b)*v⟩

end MathlibExt.Probability.AugmentedMajorityFlipCalibration
