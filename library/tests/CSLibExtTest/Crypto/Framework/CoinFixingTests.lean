/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.CoinFixing
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.FrameworkTests.CoinFixing

open Cslib.Crypto.Framework Cslib.Probability.PMF
open scoped BigOperators

/-- An interface with a single query, answered by a bit. -/
private abbrev BitQuery : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- Programs over `BitQuery` with outputs in `Bool`, whose private draws are uniform bits. -/
private abbrev CoinProgram : Type :=
  (WithSample (coinFam (uniformOfFintype Bool)) BitQuery).FreeM Bool

/-- The handler answers with a fair bit and counts the queries in its state. -/
private noncomputable def fairBit (s : ℕ) (_ : BitQuery.A) : PMF (Bool × ℕ) :=
  (uniformOfFintype Bool).map fun b => (b, s + 1)

/-- The probability that the output is `true`, starting from state `0`. -/
private noncomputable def pr (c : CoinProgram) : ℝ :=
  (((PMF.pure 0).bind (runProbabilisticOracle fairBit c)).toOuterMeasure
    {p : Bool × ℕ | p.1 = true}).toReal

/-! ### Coins and oracle randomness together -/

/-- With coin `ω`, ask the query once and output the conjunction of the answer and `ω`. -/
private def andCoin (ω : Bool) : BitQuery.FreeM Bool :=
  .liftBind () fun b => .pure (b && ω)

private theorem pr_andCoin (ω : Bool) : pr (embed (andCoin ω)) = if ω then 1 / 2 else 0 := by
  change ((((PMF.pure 0).bind fun s => (fairBit s ()).bind fun p =>
    PMF.pure (p.1 && ω, p.2)).toOuterMeasure {p : Bool × ℕ | p.1 = true}).toReal) = _
  simp only [PMF.pure_bind, fairBit, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    Fintype.sum_bool, Function.comp, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
    uniformOfFintype_apply, Fintype.card_bool]
  cases ω <;> norm_num

-- The average identity computes the probability for the randomized program from the
-- probabilities 1/2 and 0 of its two deterministic restrictions.
private theorem pr_andCoin_random :
    pr (sampleThen PUnit.unit fun ω => embed (andCoin ω)) = 1 / 4 := by
  have h := (runProbabilisticOracle_coin_fixing andCoin fairBit (PMF.pure 0)
    {p : Bool × ℕ | p.1 = true}).2
  change pr _ = 𝔼 ω, pr (embed (andCoin ω)) at h
  rw [h, Fintype.expect_eq_sum_div_card, Fintype.sum_bool, pr_andCoin, pr_andCoin]
  norm_num

-- Here the coin given by the existence clause is `true`: the coin `false` gives probability 0,
-- below the randomized program's 1/4.
example : ∃ ω, pr (sampleThen PUnit.unit fun ω' => embed (andCoin ω')) ≤
    pr (embed (andCoin ω)) ∧ ω = true := by
  obtain ⟨ω, hω⟩ := (runProbabilisticOracle_coin_fixing andCoin fairBit (PMF.pure 0)
    {p : Bool × ℕ | p.1 = true}).1
  refine ⟨ω, hω, ?_⟩
  change pr _ ≤ pr _ at hω
  rw [pr_andCoin_random, pr_andCoin] at hω
  cases ω with
  | false => norm_num at hω
  | true => rfl

/-! ### A random initial state and an event on the final state -/

/-- The initial state is `0` or `1`, each with probability 1/2. -/
private noncomputable def initLaw : PMF ℕ :=
  (uniformOfFintype Bool).map fun b => if b then 1 else 0

/-- The probability that the output is `true` and the final state is `2`, from an initial state
drawn from `initLaw`. -/
private noncomputable def prTwo (c : CoinProgram) : ℝ :=
  ((initLaw.bind (runProbabilisticOracle fairBit c)).toOuterMeasure
    {p : Bool × ℕ | p.1 = true ∧ p.2 = 2}).toReal

private theorem prTwo_andCoin (ω : Bool) :
    prTwo (embed (andCoin ω)) = if ω then 1 / 4 else 0 := by
  change (((initLaw.bind fun s => (fairBit s ()).bind fun p =>
    PMF.pure (p.1 && ω, p.2)).toOuterMeasure {p : Bool × ℕ | p.1 = true ∧ p.2 = 2}).toReal) = _
  simp only [initLaw, fairBit, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    Fintype.sum_bool, Function.comp, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
    uniformOfFintype_apply, Fintype.card_bool]
  cases ω <;> norm_num

-- The average identity with a random initial state and an event that also looks at the final
-- state: the deterministic restrictions give 1/4 and 0, and the randomized program 1/8.
example : prTwo (sampleThen PUnit.unit fun ω => embed (andCoin ω)) = 1 / 8 := by
  have h := (runProbabilisticOracle_coin_fixing andCoin fairBit initLaw
    {p : Bool × ℕ | p.1 = true ∧ p.2 = 2}).2
  change prTwo _ = 𝔼 ω, prTwo (embed (andCoin ω)) at h
  rw [h, Fintype.expect_eq_sum_div_card, Fintype.sum_bool, prTwo_andCoin, prTwo_andCoin]
  norm_num

/-! ### An experiment that runs the program twice -/

/-- Run a program twice and output whether the two outputs differ. -/
private noncomputable def differ (c : CoinProgram) : CoinProgram :=
  c >>= fun b₁ => c >>= fun b₂ => pure (b₁ != b₂)

private theorem pr_differ_random :
    pr (differ (sampleThen PUnit.unit fun ω => embed (.pure ω))) = 1 / 2 := by
  change (((PMF.pure 0).bind fun s => (uniformOfFintype Bool).bind fun b₁ =>
    (uniformOfFintype Bool).bind fun b₂ => PMF.pure (b₁ != b₂, s)).toOuterMeasure
      {p : Bool × ℕ | p.1 = true}).toReal = _
  simp only [PMF.pure_bind, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool,
    PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, uniformOfFintype_apply, Fintype.card_bool]
  norm_num
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

private theorem pr_differ_fixed (ω : Bool) : pr (differ (embed (.pure ω))) = 0 := by
  change (((PMF.pure 0).bind fun s => PMF.pure (ω != ω, s)).toOuterMeasure
    {p : Bool × ℕ | p.1 = true}).toReal = _
  simp

-- With fresh coins for each of the two runs, the outputs differ with probability 1/2, and with
-- the coins fixed to either value they never differ: the existence conclusion fails for this
-- experiment, which runs the program twice.
example : ¬ ∃ ω : Bool, pr (differ (sampleThen PUnit.unit fun ω' => embed (.pure ω'))) ≤
    pr (differ (embed (.pure ω))) := by
  rintro ⟨ω, hω⟩
  rw [pr_differ_random, pr_differ_fixed] at hω
  norm_num at hω

end Cslib.Crypto.FrameworkTests.CoinFixing
