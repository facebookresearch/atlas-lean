/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Blind calibration of two counters of a common random total

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent trials, pp. 22–23; §3.5.4, sample second moments, pp. 68–69. Vadhan considers
repeated independent trials and sample second moments. The two-counter experiment and moment-based
joint calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DualCounterThinningCalibration
open Polynomial

/-- **Generating polynomial of a thinned count.** Each of the latent tickets is
retained independently with the given probability. A single retained-ticket indicator has
generating polynomial $1-a+aX$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent trials, pp. 22–23; §3.5.4, sample second moments, pp. 68–69. Vadhan uses
independent binary trials. The finite count observation map is defined here. -/
noncomputable def thin (P : ℝ[X]) (a : ℝ) := P.comp (C (1-a)+C a*X)

/-- **Paired moments remove the unknown thinning rate.** Suppose two counters make
independent retention decisions given the same finite count, with positive retention rates
and positive latent mean. Their marginal generating polynomials determine their means and
second factorial moments. The paired raw product moment is the rate product times the latent
second raw moment. Subtracting the normalized marginal factorial moment from the normalized
paired raw moment gives the retention rate. Both rates and the entire latent polynomial are
therefore uniquely specified. This also covers deterministic positive latent counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent trials, pp. 22–23; §3.5.4, sample second moments, pp. 68–69. Vadhan analyzes
independent repetitions and second moments of sampled variables. The shared latent count,
calibration identities and paired identification are proved here. -/
theorem identify (P : ℝ[X]) (a b : ℝ) (pa : 0 < a) (pb : 0 < b)
    (mu : 0 < P.derivative.eval 1) :
    let first := fun R : ℝ[X] ↦ R.derivative.eval 1
    let second := fun R : ℝ[X] ↦ R.derivative.derivative.eval 1
    let cross := fun (R : ℝ[X]) (x y : ℝ) ↦ x*y*(second R+first R)
    let A := thin P a; let B := thin P b; let H := cross P a b
    (a=H/first B-second A/first A ∧ b=H/first A-second B/first B) ∧
      ∀ Q : ℝ[X],∀ x y : ℝ,thin Q x=A → thin Q y=B → cross Q x y=H → Q=P ∧ x=a ∧ y=b := by
  intro first second cross A B H
  have moment (R : ℝ[X]) (x : ℝ) : first (thin R x)=x*first R ∧ second (thin R x)=x^2*second R := by
    let L : ℝ[X] := C (1-x)+C x*X
    have deriv : L.derivative=C x := by simp [L]
    have e : L.eval 1=1 := by simp [L]
    have d : (thin R x).derivative=C x*(R.derivative.comp L) :=
      (derivative_comp R L).trans (by rw [deriv])
    constructor
    · dsimp [first]; rw [d,eval_mul,eval_C,eval_comp,e]
    · dsimp [second]
      rw [d,derivative_C_mul,derivative_comp,deriv,eval_mul,eval_C,
        eval_mul,eval_C,eval_comp,e]; ring
  have rates (R : ℝ[X]) (x y : ℝ) (nx : x≠0) (ny : y≠0) (nz : first R≠0) :
      x=cross R x y/first (thin R y)-second (thin R x)/first (thin R x) ∧
      y=cross R x y/first (thin R x)-second (thin R y)/first (thin R y) := by
    rw [(moment R x).1,(moment R y).1,(moment R x).2,(moment R y).2]; dsimp only [cross]
    constructor <;> field_simp [nx,ny,nz] <;> ring
  have yes := rates P a b pa.ne' pb.ne' mu.ne'; refine ⟨yes,?_⟩
  intro Q x y eq1 eq2 eq3; have ea := congrArg first eq1; have eb := congrArg first eq2
  change first (thin Q x)=first (thin P a) at ea; change first (thin Q y)=first (thin P b) at eb
  rw [(moment Q x).1,(moment P a).1] at ea; rw [(moment Q y).1,(moment P b).1] at eb
  have nz := (mul_ne_zero pa.ne' mu.ne') ∘ (fun e ↦ ea.symm.trans e)
  have nx := left_ne_zero_of_mul nz; have nq := right_ne_zero_of_mul nz
  have ny : y≠0 := by intro z; rw [z,zero_mul] at eb; exact (mul_ne_zero pb.ne' mu.ne') eb.symm
  obtain ⟨r,s⟩ := rates Q x y nx ny nq; rw [eq1,eq2,eq3] at r s
  have xa : x=a := r.trans yes.1.symm; have yb : y=b := s.trans yes.2.symm
  refine ⟨?_,xa,yb⟩; rw [xa] at eq1
  let L : ℝ[X] := C (1-a)+C a*X; let undo : ℝ[X] := C (a⁻¹)*(X-C (1-a))
  have inv : L.comp undo=X := by
    dsimp [L,undo]; simp only [add_comp,mul_comp,C_comp,X_comp]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ pa.ne',map_one]; ring
  have hit := congrArg (fun T : ℝ[X] ↦ T.comp undo) eq1
  change (Q.comp L).comp undo=(P.comp L).comp undo at hit
  simpa only [comp_assoc,inv,comp_X] using hit

end MathlibExt.Probability.DualCounterThinningCalibration
