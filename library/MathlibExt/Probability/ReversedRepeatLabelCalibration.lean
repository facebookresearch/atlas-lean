/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Three-label calibration for repeated-versus-singleton reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25. Vadhan studies independent sampling. The conditional
three-draw contrast and its common reversal-rate inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversedRepeatLabelCalibration
open Finset

/-- **Signed preference for a repeated label in a two-label triple.** In three i.i.d.
draws with positive label masses, condition on seeing exactly the labels $i,j$. The two
multiplicity patterns have weights proportional to $x^2y$ and $xy^2$. Conditional on each
unordered pair, exposure has positive probability independent of which label repeats.
Among exposed triples, conditional on either repeat orientation, reverse with the same
probability $0\le e<1/2$ across pairs. This attenuates the conditional signed contrast by
$t=1-2e$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25. Vadhan uses independent repetitions. The conditional
repeated-label contrast and its shared orientation error are defined here. -/
noncomputable def contrast (t x y : ℝ) := t*(x-y)/(x+y)

/-- **Three pairwise distinct category masses calibrate a common label reversal.**
On a finite alphabet with positive normalized masses and a positive orientation reliability,
the three pair contrasts on unequal anchor masses determine the squared reliability by one
quotient with nonzero denominator. All labeled pair contrasts then identify every mass and
the reliability, even when each unordered pair has its own positive sampling exposure.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25. Vadhan analyzes independent sampling. The three-anchor
calibration formula and recovery from normalized two-label triple reports are proved here. -/
theorem identify {I : Type*} [Fintype I] (p : I → ℝ) (t : ℝ) (pos : ∀ i, 0 < p i)
    (pt : 0 < t) (norm : ∑ i, p i = 1) (a b c : I)
    (ab : p a ≠ p b) (bc : p b ≠ p c) (ac : p a ≠ p c) :
    let X := fun i j ↦ contrast t (p i) (p j)
    let u := X a b; let v := X b c; let w := X a c
    u+v-w≠0 ∧ t^2=u*v*w/(u+v-w) ∧ ∀ q : I → ℝ,∀ s : ℝ,(∀ i,0 < q i) → 0 < s →
      (∑ i,q i)=1 → (∀ i j,i≠j → contrast s (q i) (q j)=X i j) → t=s ∧ p=q := by
  intro X u v w
  have cubic (k i j l : ℝ) (pi : 0 < i) (pj : 0 < j) (pl : 0 < l) :
      k^2*(contrast k i j+contrast k j l-contrast k i l)=
        contrast k i j*contrast k j l*contrast k i l := by
    unfold contrast; field_simp [(add_pos pi pj).ne',(add_pos pj pl).ne',(add_pos pi pl).ne']; ring
  have nz i j (ne : p i≠p j) : X i j≠0 :=
    div_ne_zero (mul_ne_zero pt.ne' (sub_ne_zero.mpr ne)) (add_pos (pos i) (pos j)).ne'
  have eq := cubic t (p a) (p b) (p c) (pos a) (pos b) (pos c)
  change t^2*(u+v-w)=u*v*w at eq
  have den : u+v-w≠0 := by
    intro h; rw [h,mul_zero] at eq
    exact mul_ne_zero (mul_ne_zero (nz _ _ ab) (nz _ _ bc)) (nz _ _ ac) eq.symm
  refine ⟨den,(eq_div_iff den).mpr eq,?_⟩; intro q s pq ps qn fit
  have alt := cubic s (q a) (q b) (q c) (pq a) (pq b) (pq c)
  rw [fit a b (fun e ↦ ab (congrArg p e)),fit b c (fun e ↦ bc (congrArg p e)),
    fit a c (fun e ↦ ac (congrArg p e))] at alt
  have st : t^2=s^2 := mul_right_cancel₀ den (eq.trans alt.symm)
  have ts : t=s := by nlinarith only [pt,ps,st]
  refine ⟨ts,?_⟩; subst s
  have ratio i : p i*q a=q i*p a := by
    by_cases ia : i=a; · simp [ia,mul_comm]
    have h := fit i a ia; dsimp only [X,contrast] at h
    rw [div_eq_div_iff (add_pos (pq i) (pq a)).ne' (add_pos (pos i) (pos a)).ne'] at h
    apply mul_left_cancel₀ (show (-2)*t≠0 by exact mul_ne_zero (by norm_num) pt.ne')
    linear_combination h
  have sum := sum_congr (s₁ := univ) rfl (fun i _ ↦ ratio i)
  rw [← sum_mul,← sum_mul,norm,qn,one_mul,one_mul] at sum
  funext i; apply mul_right_cancel₀ (pos a).ne'; simpa [sum] using ratio i

end MathlibExt.Probability.ReversedRepeatLabelCalibration
