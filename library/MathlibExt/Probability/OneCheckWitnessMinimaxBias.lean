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
# A one-check minimax reciprocal witness charge

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, DNF witness occurrences, pp. 29–30. Vadhan samples satisfying assignment–clause
occurrences. The sharp one-check relative-bias tradeoff over an interval of witness rates is
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneCheckWitnessMinimaxBias

/-- **Relative bias of a one-check reciprocal witness score.** A signed response from
one Bernoulli trial has affine mean $u+vx$. Relative to the desired mean $1/x$ its signed
relative error is $x(u+vx)-1$. Either leaf payout may be negative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, DNF witness occurrences, pp. 29–30. Vadhan uses occurrence counts in approximate DNF
counting. This one-probe relative bias is defined here. -/
def err (u v x : ℝ) := x*(u+v*x)-1

/-- **One affine charge is uniquely minimax on every nontrivial positive rate interval.**
Let $0<a<b$ and allow every rate in the closed interval, with $b\le1$ for the probability
interpretation. The least uniform bound is $(b-a)^2/(a^2+6ab+b^2)$. Both endpoints attain
its negative and the midpoint its positive for the stated unique pair of affine
coefficients. No distribution of rates or bound on individual signed payouts is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, DNF witness occurrences, pp. 29–30. Vadhan studies union counting through witnesses. The
best one-check uniform relative-bias bound on an interval is proved here. -/
theorem minimax (a b : ℝ) (pa : 0 < a) (ab : a < b) :
    let D := a^2+6*a*b+b^2; let K := 8/D; let E := (b-a)^2/D; let m := (a+b)/2
    let good := fun u v B ↦ ∀ x : ℝ,a≤x → x≤b → |err u v x|≤B
    IsLeast {B : ℝ | ∃ u v,good u v B} E ∧
      (∀ u v,good u v E ↔ u=K*(a+b) ∧ v= -K) ∧
      err (K*(a+b)) (-K) a= -E ∧ err (K*(a+b)) (-K) m=E ∧ err (K*(a+b)) (-K) b= -E := by
  intro D K E m good; have pb := pa.trans ab
  have pos : 0<D := by dsimp [D]; positivity
  have pk : 0<K := div_pos (by norm_num) pos
  have ma : a<m := by dsimp [m]; linarith
  have mb : m<b := by dsimp [m]; linarith
  let U := K*(a+b); let V := -K
  have atA : err U V a= -E := by
    dsimp [err,U,V,E,K,D]; field_simp [show a^2+6*a*b+b^2≠0 from pos.ne']; ring
  have atM : err U V m=E := by
    dsimp [err,U,V,E,K,D,m]; field_simp [show a^2+6*a*b+b^2≠0 from pos.ne']; ring
  have atB : err U V b= -E := by
    dsimp [err,U,V,E,K,D]; field_simp [show a^2+6*a*b+b^2≠0 from pos.ne']; ring
  have fits : good U V E := by
    intro x hx hy; apply abs_le.mpr; dsimp only [V,U,err] at atA atM ⊢
    have lo := mul_nonneg pk.le (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
    have hi := mul_nonneg pk.le (sq_nonneg (x-m)); dsimp only [m] at atM hi
    constructor <;> nlinarith only [atA,atM,lo,hi]
  have uniq u v (ok : good u v E) : u=U ∧ v=V := by
    have la := (abs_le.mp (ok a le_rfl ab.le)).1; have lb := (abs_le.mp (ok b ab.le le_rfl)).1
    have hm := (abs_le.mp (ok m ma.le mb.le)).2
    let f := fun x ↦ (u-U)+(v-V)*x
    have diff x : err u v x-err U V x=x*f x := by dsimp [err,f]; ring
    have l : 0 ≤ f a := by apply (mul_nonneg_iff_of_pos_left pa).mp; rw [← diff,atA]; linarith
    have r : 0 ≤ f b := by apply (mul_nonneg_iff_of_pos_left pb).mp; rw [← diff,atB]; linarith
    have mid : f m ≤ 0 := by apply (mul_le_mul_iff_right₀ (pa.trans ma)).mp
                             rw [mul_zero,← diff,atM]; linarith
    have avg : f a+f b=2*f m := by dsimp [f,m]; ring
    have z : v=V := by
      apply mul_right_cancel₀ (sub_pos.mpr ab).ne'
      have A : f a=0 := by linarith only [avg,l,r,mid]
      have B : f b=0 := by linarith only [avg,l,r,mid]
      dsimp only [f] at A B; linear_combination B-A
    exact ⟨by dsimp [f] at avg mid l; rw [z] at l mid; linarith,z⟩
  refine ⟨⟨⟨U,V,fits⟩,?_⟩,(fun u v ↦ ⟨uniq u v,fun ⟨e,f⟩ ↦ by rw [e,f]; exact fits⟩),atA,atM,atB⟩
  · rintro B ⟨u,v,h⟩; by_contra! small
    obtain ⟨rfl,rfl⟩ := uniq u v (fun x hx hy ↦ (h x hx hy).trans small.le)
    have z := h m ma.le mb.le; rw [atM] at z; linarith only [le_abs_self E,z,small]

end MathlibExt.Probability.OneCheckWitnessMinimaxBias
