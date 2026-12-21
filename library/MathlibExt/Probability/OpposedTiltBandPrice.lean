/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Joint odds price for opposite tilts of separated score bands

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §2.2.3, Theorem 2.21, p. 22. Vadhan discusses tail inequalities for
independent observations. The two-sided reweighting comparison with unknown common mean is derived
here.
-/

@[expose] public section

namespace MathlibExt.Probability.OpposedTiltBandPrice
open Real Finset Set

private noncomputable def slopeAt (r : ℝ) := sinh r/r

private theorem chords (r : ℝ) (hr : 0 < r) (x : ℝ) :
    (-r≤x ∧ x≤r → exp x≤cosh r+x*slopeAt r) ∧
    (x≤-r ∨ r≤x → cosh r+x*slopeAt r≤exp x) := by
  have left : exp (-r)=cosh r-r*slopeAt r := by rw [←cosh_sub_sinh]; dsimp [slopeAt]; field_simp
  have right : exp r=cosh r+r*slopeAt r := by rw [←cosh_add_sinh]; dsimp [slopeAt]; field_simp
  have sec {a b c : ℝ} (p : a<b) (q : b<c) :
      (exp b-exp a)*(c-b)≤(exp c-exp b)*(b-a) :=
    (div_le_div_iff₀ (sub_pos.mpr p) (sub_pos.mpr q)).1
      (convexOn_exp.slope_mono_adjacent (mem_univ _) (mem_univ _) p q)
  have rr : -r<r := by linarith
  rcases lt_trichotomy x (-r) with lo|e|mid
  · have h := sec lo rr; rw [left,right] at h
    exact ⟨fun z ↦ False.elim (lo.not_ge z.1),fun _ ↦ by
      apply (mul_le_mul_iff_left₀ hr).1; linarith only [h]⟩
  · subst x; rw [left]; constructor <;> intro _ <;> linarith
  · rcases lt_trichotomy x r with inside|e|large
    · have h := sec mid inside; rw [left,right] at h; constructor
      · intro _; apply (mul_le_mul_iff_left₀ hr).1; linarith only [h]
      · intro z; exact False.elim (z.elim mid.not_ge inside.not_ge)
    · subst x; rw [right]; simp
    · have h := sec rr large; rw [left,right] at h; constructor
      · intro z; exact False.elim (large.not_ge z.2)
      · intro _; apply (mul_le_mul_iff_left₀ hr).1; linarith only [h]

private theorem compare (a b : ℝ) (ha : 0 < a) (hb : a < b) : slopeAt b * cosh a ≤ slopeAt a *
    cosh b := by
  let g := fun t : ℝ ↦ b*sinh (a*t)*cosh (b*t)-a*sinh (b*t)*cosh (a*t)
  have deriv (t : ℝ) : HasDerivAt g ((b^2-a^2)*sinh (a*t)*sinh (b*t)) t := by
    have A := (hasDerivAt_id t).const_mul a; have B := (hasDerivAt_id t).const_mul b
    have sa := (Real.hasDerivAt_sinh (a*t)).comp t A
    have ca := (Real.hasDerivAt_cosh (a*t)).comp t A
    have sb := (Real.hasDerivAt_sinh (b*t)).comp t B
    have cb := (Real.hasDerivAt_cosh (b*t)).comp t B
    convert (((sa.const_mul b).mul cb).sub ((sb.const_mul a).mul ca)) using 1
    · rfl
    · simp; ring
  have mono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ ↦ (deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (deriv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
      rw [(deriv t).deriv]; have tpos : 0≤t := interior_subset ht
      exact mul_nonneg (mul_nonneg (by nlinarith) (sinh_nonneg_iff.mpr (mul_nonneg ha.le
          tpos))) (sinh_nonneg_iff.mpr (mul_nonneg (ha.trans hb).le tpos)))
  have h := mono (show (0:ℝ)∈Set.Ici 0 from le_rfl) (show (1:ℝ)∈Set.Ici 0 by simp) zero_le_one
  simp only [g,mul_zero,sinh_zero,cosh_zero,sub_zero,mul_one] at h
  dsimp [slopeAt]; rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (ha.trans hb) ha).2; linarith only [h]

private theorem envelopes {I : Type*} [Fintype I] (r : ℝ) (p x : I → ℝ) (hr : 0 < r)
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (sgn : Bool)
    (bound : ∀ i, if sgn then x i ≤ -r ∨ r ≤ x i else -r ≤ x i ∧ x i ≤ r) :
    let v := ∑ i,p i*exp (x i); let z := cosh r+(∑ i,p i*x i)*slopeAt r
    if sgn then z≤v else v≤z := by
  intro v z
  have avg : (∑ i,p i*(cosh r+x i*slopeAt r))=z := by
    dsimp [z]; simp only [mul_add,sum_add_distrib,←sum_mul,mass,one_mul,←mul_assoc]
  cases sgn with
  | false =>
    rw [←avg]
    exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left ((chords r hr _).1 (bound i)) (pos i))
  | true =>
    rw [←avg]
    exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left ((chords r hr _).2 (bound i)) (pos i))

/-- **Opposite exponential tilts have a sharp joint price for a separated score band.**
The conditional score laws on hits and misses are finite, have mass one and the same
unknown mean. Hits lie between $-a$ and $a$; misses lie outside the open interval
from $-b$ to $b$, where $0<a<b$. Tilt once by the exponential of the score and once
by its negative. The product of the two hit-to-miss odds multipliers is at most
$(\cosh a/\cosh b)^2$, regardless of the common mean. The inequality below clears
positive denominators. Equal splits between the two inner and the two outer endpoints
attain it simultaneously. Scores may already incorporate an arbitrary positive tilt size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §2.2.3, Theorem 2.21, p. 22. Vadhan discusses tail inequalities
for independent observations. The joint odds loss from opposite exponential reweightings of
separated scores is derived here. -/
theorem joint {I J : Type*} [Fintype I] [Fintype J] (p x : I → ℝ) (q y : J → ℝ)
    (a b m : ℝ) (ha : 0 < a) (ab : a < b) (pp : ∀ i, 0 ≤ p i) (pq : ∀ j, 0 ≤ q j)
    (sp : ∑ i, p i = 1) (sq : ∑ j, q j = 1) (mx : ∑ i, p i * x i = m) (my : ∑ j, q j * y j = m)
    (hit : ∀ i, -a ≤ x i ∧ x i ≤ a) (miss : ∀ j, y j ≤ -b ∨ b ≤ y j) :
    (∑ i,p i*exp (x i))*(∑ i,p i*exp (-x i))*(cosh b)^2 ≤
      (∑ j,q j*exp (y j))*(∑ j,q j*exp (-y j))*(cosh a)^2 := by
  have hb := ha.trans ab
  have a1 := envelopes a p x ha pp sp false hit
  have a2 := envelopes a p (fun i ↦ -x i) ha pp sp false (fun i ↦ by
    have v := hit i; change -a ≤ -x i ∧ -x i ≤ a; constructor <;> linarith)
  have b1 := envelopes b q y hb pq sq true miss
  have b2 := envelopes b q (fun j ↦ -y j) hb pq sq true (fun j ↦ by
    change -y j ≤ -b ∨ b ≤ -y j
    rcases miss j with h|h
    · right; linarith
    · left; linarith)
  simp only [Bool.false_eq_true,ite_false,mx] at a1
  simp only [Bool.false_eq_true,ite_false,mul_neg,sum_neg_distrib,mx,neg_mul] at a2
  simp only [ite_true,my] at b1
  simp only [ite_true,mul_neg,sum_neg_distrib,my,neg_mul] at b2
  have lo : -a≤m := by
    have h := sum_le_sum (s:=univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (hit i).1 (pp i))
    simpa [←sum_mul,sp,mx] using h
  have hi : m≤a := by
    have h := sum_le_sum (s:=univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (hit i).2 (pp i))
    simpa [←sum_mul,sp,mx] using h
  have sa : 0≤slopeAt a := div_nonneg (sinh_nonneg_iff.mpr ha.le) ha.le
  have sb : 0≤slopeAt b := div_nonneg (sinh_nonneg_iff.mpr hb.le) hb.le
  have left : 0≤cosh b+ -(m*slopeAt b) := by
    have t := mul_le_mul_of_nonneg_right (hi.trans ab.le) sb
    have exactB : b*slopeAt b=sinh b := by dsimp [slopeAt]; field_simp
    have e := exp_pos (-b); rw [←cosh_sub_sinh] at e; linarith only [t,exactB,e]
  have outer := mul_le_mul b1 b2 left (sum_nonneg (fun j _ ↦ mul_nonneg (pq j) (exp_pos _).le))
  have inner := mul_le_mul a1 a2 (sum_nonneg (fun i _ ↦ mul_nonneg (pp i) (exp_pos _).le)) (by
      linarith [sum_nonneg (s:=univ) (fun i _ ↦ mul_nonneg (pp i) (exp_pos (x i)).le)])
  have sep := compare a b ha ab
  have nh := mul_nonneg sa (cosh_pos b).le
  have nk := mul_nonneg sb (cosh_pos a).le
  have lower : -(slopeAt a * cosh b) ≤ slopeAt b * cosh a := by linarith
  have sep2 := sq_le_sq' lower sep
  apply (mul_le_mul_of_nonneg_right inner (sq_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right outer (sq_nonneg _))
  nlinarith only [mul_le_mul_of_nonneg_left sep2 (sq_nonneg m)]

end MathlibExt.Probability.OpposedTiltBandPrice
