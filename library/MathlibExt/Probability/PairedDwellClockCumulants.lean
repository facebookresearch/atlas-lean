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
# Two-bank holding times with an unknown physical clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents walk steps by a transition matrix. The
two-stage holding-time model and its calibrated cumulant inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedDwellClockCumulants

/-- **Three cumulants of the sum of two geometric holding times and a common background.**
The two waits and the background are mutually independent. The background cumulants
$u,v,w$ are the same on every route. Write $t>0$ for the physical duration of one step
and $x,y$ for the two mean holding times *minus* $t/2$. A geometric wait on the
positive integers has physical mean $x+t/2$, variance $x^2-t^2/4$, and third cumulant
$2x^3-t^2x/2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan gives the transition-matrix description of a
walk. The two-stage geometric clock readout with a common timing background is defined here. -/
noncomputable def timing (t u v w x y : ℝ) : ℝ × ℝ × ℝ :=
  (x+y+t+u,x^2+y^2-t^2/2+v,2*x^3+2*y^3-t^2*(x+y)/2+w)

private theorem side {I : Type*} (x X : I → ℝ) (i j : I) (diff : x i ≠ x j)
    (a A b B : ℝ) (one : ∀ k, x k + a = X k + A) (two : ∀ k, x k ^ 2 + b = X k ^ 2 + B) :
    x=X := by
  let c := a-A
  have sh k : X k=x k+c := by dsimp [c]; linarith only [one k]
  have h := two i; have g := two j; rw [sh] at h g
  have zero : (x i-x j)*c=0 := by linear_combination (g-h)/2
  have same := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr diff)
  funext k; rw [sh,same,add_zero]

/-- **The third route cumulant identifies a clock scale hidden from the first two.**
Take all named cross-bank routes with distinct mean levels at two sites in each
reference bank. If two positive clock models agree on all three readings, their
step durations, all centered holding means and all three common backgrounds agree.
In contrast, the displayed affine and quadratic background adjustments preserve
both lower readings algebraically for any replacement duration $s$, even with every
route observed. Such a replacement need not describe a physically possible clock.
The algebraic inverse requires no assumptions about backgrounds beyond commonality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walks using their transition
probabilities. The two-bank cumulant inverse and the lower-order change of time unit are derived
here. -/
theorem identify {I J : Type*} (x X : I → ℝ) (y Y : J → ℝ) (i j : I) (k l : J)
    (left : x i ≠ x j) (right : y k ≠ y l) (t T u U v V w W : ℝ) (pt : 0 < t) (pT : 0 < T) :
    ((∀ a b,timing t u v w (x a) (y b)=timing T U V W (X a) (Y b)) ↔
      x=X ∧ y=Y ∧ t=T ∧ u=U ∧ v=V ∧ w=W) ∧
      ∀ a b s,let q := timing s (u+t-s) (v+(s^2-t^2)/2) w (x a) (y b)
        let p := timing t u v w (x a) (y b)
        p.1=q.1 ∧ p.2.1=q.2.1 := by
  constructor
  · constructor
    · intro obs
      have o a b := congrArg Prod.fst (obs a b)
      have h a b := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (obs a b)
      have q a b := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (obs a b)
      dsimp only [timing] at o h q
      have xl := side x X i j left (y k+t+u) (Y k+T+U) (y k^2-t^2/2+v) (Y k^2-T^2/2+V)
        (fun a ↦ by linarith only [o a k]) (fun a ↦ by linarith only [h a k])
      have yr := side y Y k l right (x i+t+u) (X i+T+U) (x i^2-t^2/2+v) (X i^2-T^2/2+V)
        (fun b ↦ by linarith only [o i b]) (fun b ↦ by linarith only [h i b])
      subst X; subst Y
      have z : (t^2-T^2)*(x i-x j)=0 := by linear_combination 2*(q j k-q i k)
      have sq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr left))
      have eq := (pow_left_inj₀ pt.le pT.le (by decide : 2≠0)).mp sq; subst T
      exact ⟨rfl,rfl,rfl,by linarith only [o i k],by linarith only [h i k],by linarith only [q i k]⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; exact fun _ _ ↦ rfl
  · intro a b s; dsimp [timing]; constructor <;> ring

end MathlibExt.Probability.PairedDwellClockCumulants
