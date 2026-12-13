/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Forced restarts versus within-tick replication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and error reduction, pp. 22–23. Vadhan uses independent repetitions for error
reduction. The latent difficulty refresh and the distinction between interventions are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.ForcedRestartSurvivalClockAlias

/-- **Failure-run mass under a two-level refresh clock.** The lower difficulty
$u$ has mixing mass $w$, the upper difficulty $v$ has mass $1-w$. The initial
level is drawn afresh. At each boundary, independently of the entire past, toss a fresh
Bernoulli coin with success probability $s$. On success keep the level; otherwise redraw
independently with weights $w,1-w$. Conditional on the entire latent path, trials use fresh
independent draws, each failing with probability equal to its current level. The recurrence
uses the trace and determinant of the
surviving two-state transition matrix and starts at unit mass before any trial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and error reduction, pp. 22–23. Vadhan repeats independent decisions. A latent
two-level environment and its refresh probability are defined here. -/
noncomputable def run (u v w s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => w*u+(1-w)*v
  | n+2 => (s*(u+v)+(1-s)*(w*u+(1-w)*v))*run u v w s (n+1)-s*u*v*run u v w s n

/-- **Forced run boundaries do not replace a within-tick repeat.** Both fits
have two strictly ordered failure probabilities strictly between zero and one;
the mixing weights and persistence probabilities are also strictly interior.
Conditional on the latent path, use fresh independent draws for all trials, including both
trials of a duplicate at a single tick. Their joint failure probability, together with the
one-, two- and three-tick run masses, identifies all four parameters. Without
the duplicate, the two displayed interior models agree on every failure-run
schedule with arbitrary forced independent restarts at the indicated boundaries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and error reduction, pp. 22–23. Vadhan reduces error by repetition. This
comparison of forced refresh and within-tick replication is proved here. -/
theorem identify (u v w s U V W S : ℝ)
    (h : 0 < u ∧ u < v ∧ v < 1 ∧ w ∈ Set.Ioo (0 : ℝ) 1 ∧ s ∈ Set.Ioo (0 : ℝ) 1)
    (H : 0 < U ∧ U < V ∧ V < 1 ∧ W ∈ Set.Ioo (0 : ℝ) 1 ∧ S ∈ Set.Ioo (0 : ℝ) 1) :
    let dup := fun (u v w : ℝ) ↦ w*u^2+(1-w)*v^2
    ((dup u v w=dup U V W ∧ ∀ n∈[1,2,3],run u v w s n=run U V W S n) ↔
      u=U ∧ v=V ∧ w=W ∧ s=S) ∧
    ∀ lengths : List ℕ,(lengths.map (run (1/4) (3/4) (1/2) (1/4))).prod=
      (lengths.map (run (1/8) (9/16) (1/7) (2/3))).prod := by
  intro dup
  constructor
  · refine ⟨?_,by rintro ⟨rfl,rfl,rfl,rfl⟩; simp⟩; rintro ⟨d,obs⟩
    let μ := run u v w s 1; let T := s*(u+v)+(1-s)*μ; let D := s*u*v
    let M := run U V W S 1; let t := S*(U+V)+(1-S)*M; let d' := S*U*V
    let a := run u v w s 2
    have m : μ=M := obs 1 (by simp)
    have step : a=T*μ-D := by dsimp [a,T,μ,D,run]; ring
    have step' : a=t*μ-d' := by rw [m]; dsimp [a]; rw [obs 2 (by simp)]; dsimp [t,M,d',run]; ring
    have third : T*a-D*μ=t*a-d'*μ := by
      calc T*a-D*μ = run u v w s 3 := rfl
           _ = run U V W S 3 := obs 3 (by simp)
           _ = t*a-d'*μ := by dsimp only [a]; rw [m,obs 2 (by simp)]; rfl
    have gain : dup u v w-μ^2=w*(1-w)*(u-v)^2 := by dsimp [dup,μ,run]; ring
    have pg : 0<dup u v w-μ^2 := gain ▸ mul_pos (mul_pos h.2.2.2.1.1 (sub_pos.mpr h.2.2.2.1.2))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr h.2.1.ne))
    have lag : a-μ^2=s*(dup u v w-μ^2) := by dsimp [a,μ,dup,run]; ring
    have lag' : a-μ^2=S*(dup u v w-μ^2) := by
      dsimp only [a]; rw [m,d,obs 2 (by simp)]; dsimp [dup,M,run]; ring
    have ss : s=S := mul_right_cancel₀ pg.ne' (lag.symm.trans lag'); subst S
    have tt : T=t := by
      apply mul_right_cancel₀ (lag ▸ mul_pos h.2.2.2.2.1 pg).ne'
      linear_combination third+μ*step-μ*step'
    have dd : D=d' := by rw [tt] at step; linarith only [step,step']
    have sum : u+v=U+V := by
      dsimp only [T,t] at tt
      rw [←m] at tt
      apply mul_left_cancel₀ h.2.2.2.2.1.ne'
      linear_combination tt
    have prod : u*v=U*V := by
      dsimp only [D,d'] at dd
      apply mul_left_cancel₀ h.2.2.2.2.1.ne'
      linear_combination dd
    have z : (u-U)*(u-V)=0 := by linear_combination u*sum-prod
    rcases mul_eq_zero.mp z with z|z
    · have e : u=U := sub_eq_zero.mp z; have f : v=V := by linarith only [sum,e]
      subst U; subst V; refine ⟨rfl,rfl,?_,rfl⟩; dsimp [μ,M,run] at m
      apply mul_right_cancel₀ (sub_ne_zero.mpr h.2.1.ne); linear_combination m
    · linarith only [z,sum,h.2.1,H.2.1]
  · intro l
    have all n : run (1/4) (3/4) (1/2) (1/4) n=run (1/8) (9/16) (1/7) (2/3) n := by
      induction n using Nat.twoStepInduction with
      | zero => rfl
      | one => norm_num [run]
      | more n ih jh => rw [run,run,jh,ih]; norm_num
    simp_rw [funext all]

end MathlibExt.Probability.ForcedRestartSurvivalClockAlias
