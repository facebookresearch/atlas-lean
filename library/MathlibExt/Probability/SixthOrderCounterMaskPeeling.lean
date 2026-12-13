/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Mixed sign-mask contrasts of a noisy counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76. Vadhan suggests signed frequency counters. The controlled pair masks,
background cumulants and order-six identifiability are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SixthOrderCounterMaskPeeling
open Finset

/-- **Mixed-pair contrasts of orders two, four and six for a signed counter.** Let
$x,y$ be the squared magnitudes at distinct keys, $p$ the product of their signed
mask responses, and $v,k$ the variance and fourth cumulant of the unmasked sum.
Take independent key signs, initially fair, and bias the two indicated signs independently.
Use a common independent symmetric background with finite sixth moment when contrasting raw
moments. Each coordinate is scaled to put the order-two contrast at $p$. Expanding even
powers against the two sign biases gives the displayed pair responses. The background
contributes to $v,k$; its sixth moment cancels in the contrast.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76. Vadhan discusses signed frequency counters. These three controlled pair
responses with a common independent symmetric background are defined here. -/
def signals (v k x y p : ℝ) :=
  (p,p*(6*v-4*(x+y)),p*(45*v^2+15*k-60*v*(x+y)+48*(x^2+y^2)+40*x*y))

private theorem triple {I : Type*} (a b : I → ℝ) (u v w : I) (uv : u ≠ v) (uw : u ≠ w)
    (vw : v ≠ w) (nz : ∀ i, a i ≠ 0 ∧ b i ≠ 0) (pair : ∀ i j, i ≠ j → a i * a j = b i * b j) :
    (∀ i,a i=b i) ∨ ∀ i,a i= -b i := by
  have ea := pair u v uv; have eb := pair u w uw; have ec := pair v w vw
  have sqr : (a u)^2=(b u)^2 := by
    apply mul_right_cancel₀ (mul_ne_zero (nz v).1 (nz w).1)
    calc a u^2*(a v*a w)=(a u*a v)*(a u*a w) := by ring
         _=(b u*b v)*(b u*b w) := by rw [ea,eb]
         _=b u^2*(a v*a w) := by rw [ec]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with z|z
  · left; intro i; by_cases e : u=i
    · rwa [←e]
    · apply mul_left_cancel₀ (nz u).1; exact (pair u i e).trans (by rw [z])
  · right; intro i; by_cases e : u=i
    · rwa [←e]
    · apply mul_left_cancel₀ (nz u).1; rw [z]; have g := pair u i e; rw [z] at g; linarith only [g]

/-- **Order six breaks the common squared-magnitude shift invisible at order four.**
Among finitely many keys, assume three distinct ones, with two different squared magnitudes
among them, and nonvanishing effective responses at every key. All off-diagonal controlled
readings identify every squared magnitude, both background parameters, and the signed responses
up to global reversal. At order four alone adding a common shift to all squared magnitudes and
$4/3$ times that shift to total variance leaves the response unchanged. This last statement is
about total, not background, variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, p. 76. Vadhan proposes a signed-sum sketch. The masked three-order
identification and fourth-order shift ambiguity are derived here. -/
theorem recover {I : Type*} [Fintype I] (x X a A : I → ℝ) (u v w : I)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (live : x v ≠ x w) (nz : ∀ i, a i ≠ 0 ∧ A i ≠ 0)
    (h H k K : ℝ) :
    let V := h+∑ i,x i; let B := H+∑ i,X i
    let C := k-2*∑ i,(x i)^2; let D := K-2*∑ i,(X i)^2
    ((∀ i j,i≠j → signals V C (x i) (x j) (a i*a j)=signals B D (X i) (X j) (A i*A j)) ↔
      x=X ∧ h=H ∧ k=K ∧ ((∀ i,a i=A i) ∨ ∀ i,a i= -A i)) ∧
      ∀ i j t,(signals (V+4*t/3) C (x i+t) (x j+t) (a i*a j)).2.1=
        (signals V C (x i) (x j) (a i*a j)).2.1 := by
  classical
  intro V B C D; refine ⟨⟨?_,?_⟩,by intros; dsimp [signals]; ring⟩
  · intro obs
    have pair i j (ne : i≠j) : a i*a j=A i*A j := congrArg Prod.fst (obs i j ne)
    have four i j (ne : i≠j) : 6*V-4*(x i+x j)=6*B-4*(X i+X j) := by
      have e := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (obs i j ne); dsimp only [signals] at e
      rw [←pair i j ne] at e; exact mul_left_cancel₀ (mul_ne_zero (nz i).1 (nz j).1) e
    let t := 3*(B-V)/4
    have shift i : X i=x i+t := by
      dsimp only [t]; by_cases z : i=u
      · subst i; linarith only [four u v uv,four v w vw,four u w uw]
      · linarith only [four i u z,four u v uv,four v w vw,four u w uw]
    have var : B=V+4*t/3 := by dsimp only [t]; ring
    let six := fun v k x y : ℝ ↦ 45*v^2+15*k-60*v*(x+y)+48*(x^2+y^2)+40*x*y
    have last i j (ne : i≠j) : six V C (x i) (x j)=six B D (X i) (X j) := by
      have e := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (obs i j ne); dsimp only [signals] at e
      rw [←pair i j ne] at e; exact mul_left_cancel₀ (mul_ne_zero (nz i).1 (nz j).1) e
    have e := last u v uv; have f := last u w uw
    rw [var,shift u,shift v] at e; rw [var,shift u,shift w] at f; dsimp only [six] at e f
    have zero : t*(x v-x w)=0 := by linear_combination (f-e)/56
    have z := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr live)
    have xeq : X=x := funext (fun i ↦ by simpa only [z,add_zero] using shift i)
    have bEq : B=V := by rw [var,z]; ring
    have dEq : C=D := by rw [z] at e; linear_combination e/15
    have eh : h=H := by dsimp only [V,B] at bEq; rw [xeq] at bEq; linarith only [bEq]
    have ek : k=K := by dsimp only [C,D] at dEq; rw [xeq] at dEq; linarith only [dEq]
    exact ⟨xeq.symm,eh,ek,triple a A u v w uv uw vw nz pair⟩
  · rintro ⟨rfl,rfl,rfl,sgn⟩ i j _; rcases sgn with z|z
    · rw [z i,z j]
    · rw [z i,z j,neg_mul_neg]

end MathlibExt.Probability.SixthOrderCounterMaskPeeling
