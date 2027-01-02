/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.QueryPartition

/-! # The linear second-moment bound for adaptive Bernoulli exploration -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality.BondProcedure

open StatMech MeasureTheory
open scoped NNReal

variable {E S : Type*} [Countable E] (P : BondProcedure E S) (a : S) (p : ℝ≥0) (hp : p ≤ 1)

/-- **Transition expectation on a state.** If the procedure queries a bond, integration on that
state gives its probability times the Bernoulli mixture with weights $1-p$ and $p$ of the two
updated rewards.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem transition_integral (n : ℕ) (s : S) {e : E} (hq : P.query s = some e) (f : S → ℝ) :
    let μ := bernoulliProductMeasure (E := E) p hp
    let C := P.stateEvent a n s
    ∫ ω in C, f (P.run a ω (n + 1)) ∂μ = μ.real C *
      ((1 - (p : ℝ)) * f (P.step s false) + p * f (P.step s true)) := by
  classical
  let μ := bernoulliProductMeasure (E := E) p hp
  let C := P.stateEvent a n s
  let O := {ω : E → Bool | ω e = true}
  let x := f (P.step s false)
  let y := f (P.step s true)
  have hm : MeasurableSet O :=
    (show Measurable (fun ω : E → Bool => ω e) from measurable_pi_apply e)
      (measurableSet_singleton true)
  have heq (ω : E → Bool) (hω : ω ∈ C) : f (P.run a ω (n+1)) =
      x + O.indicator (fun _ => y-x) ω := by
    have h := (show P.run a ω n = s from hω)
    simp only [run, h, hq]
    cases hbit : ω e with
    | false =>
      have hnot : ω ∉ O := fun he => Bool.false_ne_true (hbit.symm.trans he)
      rw [Set.indicator_of_notMem hnot]
      simp [x]
    | true => rw [Set.indicator_of_mem (show ω ∈ O from hbit)]; dsimp [x, y]; ring
  change (∫ ω in C, f (P.run a ω (n+1)) ∂μ) = μ.real C * ((1 - (p : ℝ)) * x + p * y)
  rw [setIntegral_congr_fun (P.measurable_stateEvent a n s) heq,
    integral_add (integrable_const _) ((integrable_const _).indicator hm), setIntegral_const,
    setIntegral_indicator hm, setIntegral_const, smul_eq_mul, smul_eq_mul,
    show μ.real (C ∩ O) = μ.real C * p from P.state_open_mass a p hp n s hq]
  dsimp only [x, y]
  ring

/-- **Adaptive Bernoulli imbalance has linear second moment.** Start a real reward at zero,
add $1-p$ for each affirmative answer and $-p$ for each negative answer, and freeze it on
halting. Under independent Bernoulli bonds the second moment after $m$ stages is at most
$p(1-p)m$, even though which bond is queried depends on the previous answers.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem centered_query_second_moment (z : S → ℝ) (hzero : z a = 0)
    (hstep : ∀ s e, P.query s = some e →
      z (P.step s true) = z s + (1 - p) ∧ z (P.step s false) = z s - p) (m : ℕ) :
    ∫ ω, (z (P.run a ω m))^2 ∂bernoulliProductMeasure p hp ≤ (p : ℝ) * (1 - p) * m := by
  classical
  let μ := bernoulliProductMeasure (E := E) p hp
  let Z (n : ℕ) (ω : E → Bool) := z (P.run a ω n) ^ 2
  let d := (p : ℝ) * (1 - p)
  have hd : 0 ≤ d := mul_nonneg p.2 (sub_nonneg.mpr hp)
  have hInt n : Integrable (Z n) μ := (P.memLp_state a μ n z).integrable_sq
  change ∫ ω, Z m ω ∂μ ≤ d*m
  induction m with
  | zero => simp [Z, run, hzero]
  | succ n ih =>
    let U := P.envelope a n
    let C := P.stateEvent a n
    have hint' : Integrable (fun ω => Z n ω + d) μ := (hInt n).add (integrable_const _)
    have hpart (f : (E → Bool) → ℝ) (hf : Integrable f μ) :
        ∫ ω, f ω ∂μ = ∑ s ∈ U, ∫ ω in C s, f ω ∂μ := by
      rw [← integral_biUnion_finset U (fun s _ => P.measurable_stateEvent a n s)
        (P.state_partition a n).2 (fun _ _ => hf.integrableOn),
        (P.state_partition a n).1, setIntegral_univ]
    have le' : ∫ ω, Z (n+1) ω ∂μ ≤ ∫ ω, Z n ω + d ∂μ := by
      rw [hpart _ (hInt _), hpart _ hint']
      apply Finset.sum_le_sum
      intro s _
      have htarget (ω : E → Bool) (hω : ω ∈ C s) : Z n ω + d = z s ^ 2 + d :=
        congrArg (fun t => z t ^ 2 + d) hω
      rw [setIntegral_congr_fun (P.measurable_stateEvent a n s) htarget,
        setIntegral_const, smul_eq_mul]
      cases hq : P.query s with
      | none =>
        have hhalt (ω : E → Bool) (hω : ω ∈ C s) : Z (n+1) ω = z s ^ 2 := by
          simp only [Z, run, show P.run a ω n = s from hω, hq]
        rw [setIntegral_congr_fun (P.measurable_stateEvent a n s) hhalt,
          setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) measureReal_nonneg
      | some e =>
        have hmass := P.transition_integral a p hp n s hq (fun t => z t ^ 2)
        change (∫ ω in C s, Z (n+1) ω ∂μ) = _ at hmass
        rw [hmass, (hstep s e hq).1, (hstep s e hq).2]
        dsimp [d]; exact le_of_eq (by ring)
    rw [integral_add (hInt n) (integrable_const _), integral_const] at le'
    rw [probReal_univ, one_smul] at le'
    rw [Nat.cast_succ, mul_add, mul_one]
    exact le'.trans (add_le_add ih le_rfl)

end MathlibExt.Probability.PercolationLocality.BondProcedure
