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
# Three replica covariances of a shared-phase walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan gives transition matrices for walks. The
unknown-floor three-horizon replica covariance calibration is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedPhaseWalkReplicas

/-- **Three concurrent-replica endpoint covariances with a common additive background.**
Two copies alternate affine sign-mean updates having common persistence $r$ and two
intercepts. They share the random order of the phases. For equal starting means, fixed phase
ordering and intercept difference $\Delta$, the signed contrasts at the first three horizons
are $\Delta$, $(r-1)\Delta$ and $(1-r+r^2)\Delta$.
Conditional independence gives its squared contribution to covariance. Let $a$ absorb
the initial phase variance and the squared intercept gap, and add the same floor $f$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes transition-driven finite walks. This
three-horizon covariance experiment with an uncalibrated background is defined here. -/
def scan (r a f : ℝ) := (f+a,f+a*(1-r)^2,f+a*(1-r+r^2)^2)

/-- **Three covariance readings separate an alternating walk response from its background.**
Both models have persistence strictly between zero and one, strictly positive phase
variance amplitude and an unrestricted additive covariance floor. Equal readings
at the three horizons identify these three quantities. No endpoint mean, microscopic
intercept or phase proportion is supplied or identified separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents walks by their transition laws.
Identification of a constant floor and the damped alternating phase variance from three replica
covariances is derived here. -/
theorem identify (r a f R A F : ℝ) (persist : 0 < r ∧ r < 1 ∧ 0 < R ∧ R < 1)
    (amp : 0 < a ∧ 0 < A) : scan r a f=scan R A F ↔ r=R ∧ a=A ∧ f=F := by
  obtain ⟨pr,lr,pR,lR⟩ := persist; obtain ⟨pa,pA⟩ := amp
  constructor
  · intro h; simp only [scan,Prod.mk.injEq] at h; obtain ⟨base,two,three⟩ := h
    let u := 1-r; let U := 1-R; let v := a*r; let V := A*R
    let g := fun (x : ℝ) ↦ x*(2-x+x^2)
    have one : v*(1+u)=V*(1+U) := by dsimp [u,U,v,V]; linear_combination base-two
    have more : v*g u=V*g U := by dsimp [u,U,v,V,g]; linear_combination base-three
    have ratio : g u*(1+U)=g U*(1+u) := by
      apply mul_left_cancel₀ (show v≠0 from (mul_pos pa pr).ne')
      linear_combination (1+U)*more-g U*one
    let s := 2-u-U+u^2+U^2+u*U*(u+U)
    have pos : 0<s := by
      have x : 0<u := sub_pos.mpr lr; have y : 0<U := sub_pos.mpr lR
      have z : 0<2-u-U := by dsimp [u,U]; linarith
      dsimp only [s]; positivity
    have eq : (u-U)*s=0 := by dsimp only [s,g] at *; linear_combination ratio
    have same := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right pos.ne')
    have rr : r=R := by dsimp [u,U] at same; linarith
    subst R; dsimp only [u,U,v,V] at one; have k : 0<1+(1-r) := by linarith
    have aa := mul_right_cancel₀ pr.ne' (mul_right_cancel₀ k.ne' one)
    exact ⟨rfl,aa,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability.SharedPhaseWalkReplicas
