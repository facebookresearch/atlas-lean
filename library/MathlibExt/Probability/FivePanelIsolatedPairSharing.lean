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
# Partially coupled five-report panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan studies accuracy under independent repetition.
A hidden source of dependence affecting one random pair or the entire panel is modeled here.
-/

@[expose] public section
namespace MathlibExt.Probability.FivePanelIsolatedPairSharing

/-- **Expected centered products for subsets of two through five of the reports.**
There are five named reports. With probability $r$ all five share one
mean environment; with probability $s$ a uniformly chosen pair shares one;
conditional on the regime and pair, draw its environment and the three
singleton environments independently from the same law. Otherwise all five
environments are independent draws from that law. Given the regime, the chosen
pair if any, and all environments, the report noises are independent with
conditional mean zero; products of distinct reports are integrable. The centered
environment has levels $a,-b$ with mean zero, so its variance is $ab$.
Conditional on pair-only sharing, a specified pair is the special pair with
chance one tenth. For three or more distinct reports the conditional expected centered
product is zero in the pair-only regime.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan repeats randomized decisions. The three
dependence mechanisms and the use of mixed centered products are specific to this panel. -/
noncomputable def panel (a b r s : ℝ) :=
  let v := a*b; let d := a-b
  ((r+s/10)*v,r*v*d,r*v*(d^2+v),r*v*d*(d^2+2*v))

/-- **Mixed products of orders three to five distinguish whole-panel sharing from one pair.**
Both reference and rival offset magnitudes are positive. Each whole-panel
weight is positive. The algebra allows arbitrary pair weights; interpreting
them as probabilities also requires nonnegativity and a total at most one in
each fit. Assume the reference
environment is skewed, so its two offset magnitudes differ. The four centered
readings determine the two magnitudes and both sharing probabilities, hence
the environment law given its observed mean. For binary reports the mean plus
each offset must be a valid response probability. Balanced environments can
agree at all four orders with different positive whole-panel and pair weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan uses independence to amplify confidence. This
result separates two distinct departures from independence without revealing the coupled pair. -/
theorem separate (a b r s A B R S : ℝ) (pos : 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B)
    (weight : 0 < r ∧ 0 < R) (skew : a ≠ b) :
    (panel a b r s=panel A B R S ↔ a=A ∧ b=B ∧ r=R ∧ s=S) ∧
      panel (1/4) (1/4) (1/4) (1/8)=panel (1/2) (1/2) (1/64) (1/2) := by
  refine ⟨⟨?_,?_⟩,by norm_num [panel]⟩
  · intro obs; let v := a*b; let V := A*B; let d := a-b; let D := A-B
    have pv : 0<v := mul_pos pos.1 pos.2.1
    have pV : 0<V := mul_pos pos.2.2.1 pos.2.2.2
    have nd : d≠0 := sub_ne_zero.mpr skew
    have second : (r+s/10)*v=(R+S/10)*V := congrArg Prod.fst obs
    have third : r*v*d=R*V*D := congrArg (fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.1) obs
    have fourth : r*v*(d^2+v)=R*V*(D^2+V) := congrArg (fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.2.1) obs
    have fifth : r*v*d*(d^2+2*v)=R*V*D*(D^2+2*V) := congrArg (fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2) obs
    have nz := mul_ne_zero (mul_pos weight.1 pv).ne' nd
    have nD : D≠0 := fun e ↦ nz (by rw [third,e,mul_zero])
    rw [←third] at fifth; have H := mul_left_cancel₀ nz fifth
    have L : (d^2+v)/d=(D^2+V)/D := by
      apply (div_eq_div_iff nd nD).mpr; apply mul_left_cancel₀ (mul_pos weight.1 pv).ne'
      linear_combination D*fourth-(D^2+V)*third
    let u := v/d; let U := V/D
    have ud : u*d=v := div_mul_cancel₀ _ nd; have UD : U*D=V := div_mul_cancel₀ _ nD
    have sum : d+u=D+U := by
      field_simp [nd,nD] at L; dsimp [u,U]; field_simp [nd,nD]; linear_combination L
    have sameSq : u^2=U^2 := by
      linear_combination (d+u+D+U)*sum-H-2*ud+2*UD
    have sig : 0<d*D := by
      apply pos_of_mul_pos_left (b:=R*V) _ (mul_pos weight.2 pV).le
      have e := congrArg (d*·) third
      nlinarith only [e,mul_pos (mul_pos weight.1 pv) (sq_pos_of_ne_zero nd)]
    have pp : 0<u*U := by dsimp [u,U]; rw [div_mul_div_comm]; exact div_pos (mul_pos pv pV) sig
    have equal : u=U := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sameSq with e|e
      · exact e
      · rw [e] at pp; nlinarith only [pp,sq_nonneg U]
    have dd : d=D := by linarith only [sum,equal]
    have vv : v=V := by rw [←ud,←UD,dd,equal]
    have aa : a=A := by
      apply mul_right_cancel₀ (add_pos pos.1 pos.2.2.2).ne'
      dsimp [v,V] at vv
      dsimp [d,D] at dd
      linear_combination vv+a*dd
    have bb : b=B := by dsimp [d,D] at dd; linarith only [dd,aa]
    rw [←dd,←vv] at third; have rr := mul_right_cancel₀ pv.ne' (mul_right_cancel₀ nd third)
    rw [←vv,←rr] at second; have fin := mul_right_cancel₀ pv.ne' second
    exact ⟨aa,bb,rr,by linarith only [fin]⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability.FivePanelIsolatedPairSharing
