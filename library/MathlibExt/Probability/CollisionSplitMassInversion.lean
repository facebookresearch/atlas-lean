/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Anonymous atom-split identification by collision decrements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.7 and Lemma 4.8, p. 85; §6.1.2, Definition 6.7, p. 171. Vadhan defines pair
collision probability and collision entropy. The inverse problem from simultaneous pair and triple
decrements is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CollisionSplitMassInversion
open Finset

/-- **Loss of a collision moment under a split.** A single atom of mass $a+b$ is
replaced by distinct atoms of masses $a,b$. Other atoms contribute equally before and
after. For $k\ge1$ iid draws from the law, subtract the new $k$-sample agreement mass from the
old one; the expression at $k=0$ is only formal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.7 and Lemma 4.8, p. 85; §6.1.2, Definition 6.7, p. 171. Vadhan defines
collision using two iid samples. Higher-order agreement and before-minus-after observations are
the model here. -/
noncomputable def loss (k : ℕ) (a b : ℝ) := (a+b)^k-a^k-b^k

/-- **Inverse collision signature of one binary split.** Prescribe the decrement
$D$ for pair agreement and $T$ for triple agreement. A split into positive children of
combined mass at most one realizes these observations exactly when $D>0$ and the inferred
sum $s=2T/(3D)$ lies in $(0,1]$ and satisfies $s^2\ge2D$. In that case the unordered
children are $(s\pm\sqrt{s^2-2D})/2$. The leftover mass may be a single additional atom.
Thus no knowledge of the unchanged part of the law is needed to recover the split.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definition 4.7 and Lemma 4.8, p. 85; §6.1.2, Definition 6.7, p. 171. Vadhan describes the
collision statistic of a finite law. The feasibility region and inversion from its pair and
triple decrements are proved here. -/
theorem identify (D T : ℝ) :
    let s := 2*T/(3*D); let r := Real.sqrt (s^2-2*D)
    let a := (s+r)/2; let b := (s-r)/2
    let fits := fun x y ↦ 0<x ∧ 0<y ∧ x+y≤1 ∧ loss 2 x y=D ∧ loss 3 x y=T
    ((∃ x y,fits x y) ↔ 0<D ∧ 0<s ∧ s≤1 ∧ 2*D≤s^2) ∧
      (∀ x y,fits x y → (x=a ∧ y=b) ∨ (x=b ∧ y=a)) ∧
      (0<D → 0<s → s≤1 → 2*D≤s^2 → fits a b ∧ a+b+(1-s)=1) := by
  intro s r a b fits
  have second x y : loss 2 x y=2*x*y := by dsimp [loss]; ring
  have third x y : loss 3 x y=3*x*y*(x+y) := by dsimp [loss]; ring
  have extract x y (h : fits x y) : 0<D ∧ s=x+y ∧ s^2-2*D=(x-y)^2 := by
    have v := h.2.2.2.1; have w := h.2.2.2.2; rw [second] at v; rw [third] at w
    have dp : 0<D := by nlinarith [mul_pos h.1 h.2.1]
    have eq : s=x+y := by
      dsimp [s]; apply (div_eq_iff (mul_pos (by norm_num) dp).ne').mpr; rw [← v,← w]; ring
    exact ⟨dp,eq,by rw [eq,← v]; ring⟩
  have realize (dp : 0<D) (sp : 0<s) (unit : s≤1) (sq : 2*D≤s^2) : fits a b ∧ a+b+(1-s)=1 := by
    have rr : r^2=s^2-2*D := Real.sq_sqrt (sub_nonneg.mpr sq)
    have rn : 0≤r := Real.sqrt_nonneg _
    have lt : r<s := by nlinarith [sq_nonneg (s-r)]
    have sum : a+b=s := by dsimp [a,b]; ring
    have prod : a*b=D/2 := by dsimp [a,b]; nlinarith
    have key : s*(3*D)=2*T := (div_mul_cancel₀ _ (mul_pos (by norm_num) dp).ne')
    refine ⟨⟨by dsimp [a]; linarith,by dsimp [b]; linarith,sum.trans_le unit,?_,?_⟩,by linarith⟩
    · rw [second]; nlinarith
    · rw [third,sum]; linear_combination 3*s*prod+key/2
  refine ⟨⟨?_,fun h ↦ ⟨a,b,(realize h.1 h.2.1 h.2.2.1 h.2.2.2).1⟩⟩,?_,realize⟩
  · rintro ⟨x,y,h⟩; obtain ⟨dp,eq,square⟩ := extract x y h
    exact ⟨dp,by linarith [h.1,h.2.1],eq ▸ h.2.2.1,by linarith [sq_nonneg (x-y)]⟩
  · intro x y h; obtain ⟨_,sum,square⟩ := extract x y h
    have root : r=|x-y| := by dsimp [r]; rw [square,Real.sqrt_sq_eq_abs]
    rcases le_total y x with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at root
      exact Or.inl ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr le)] at root
      exact Or.inr ⟨by dsimp [b]; linarith,by dsimp [a]; linarith⟩

end MathlibExt.Probability.CollisionSplitMassInversion
