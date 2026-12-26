/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
import Mathlib.Tactic.NormNum

/-!
# Finite synthesis: a correlated prior and a subsidy

Two agents report bits. The first pays one when reports disagree and receives one when they
agree; the other pays nothing. Agreement has probability three quarters. Both have truthful
Bayesian incentives and interim participation. When reports disagree, both
ex-post participation and the dominant-strategy inequality fail for the first agent.
-/

open Convexity Finset MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis

private abbrev Types (_ : Bool) := Bool
private abbrev R := Reports Types
private def pair (a b : Bool) : R := fun i => if i then b else a

private theorem allProfiles : (univ : Finset R) =
    {pair false false, pair false true, pair true false, pair true true} := by decide

private theorem pff : pair false false ≠ pair false true := by decide
private theorem pft : pair false false ≠ pair true false := by decide
private theorem ptt : pair false false ≠ pair true true := by decide
private theorem ptf : pair false true ≠ pair true false := by decide
private theorem pftt : pair false true ≠ pair true true := by decide
private theorem pttt : pair true false ≠ pair true true := by decide

private noncomputable def priorWeight (r : R) : ℝ := if r false = r true then 3 / 8 else 1 / 8
private noncomputable def prior : StdSimplex ℝ R := StdSimplex.ofWeights priorWeight
  (fun r => by unfold priorWeight; split <;> norm_num)
  (by rw [allProfiles]; norm_num [priorWeight, pair, pff, pft, ptt, ptf, pftt, pttt])

private noncomputable def charge (r : R) (i : Bool) : ℝ :=
  if i then 0 else if r false = r true then -1 else 1
private noncomputable def val : ∀ i, Types i → Unit → ℝ := fun _ _ _ => 0
private noncomputable def contracts : Rule Types Unit := diracRule (fun _ => ()) charge

/-- All types have positive marginal mass; expected participation is not relying on a null type. -/
example (i : Bool) (s : Types i) :
    ∑ r ∈ univ.filter (fun r : R => r i = s), prior.weights r = 1 / 2 := by
  cases i <;> cases s <;> rw [allProfiles] <;>
    norm_num [prior, priorWeight, pair, Finset.sum_filter, pff, pft, ptt, ptf, pftt, pttt]

example : IsBayesIncentiveCompatible prior.weights prior.weights_nonneg prior.total_of_fintype
    (fun i r => payoff val i (r i)) contracts := by
  intro i s a
  cases i <;> cases s <;> cases a <;> unfold interimUtility <;> rw [allProfiles] <;>
    norm_num [contracts, charge, val, prior, priorWeight, pair, Finset.sum_filter,
      Function.update_apply, pff, pft, ptt, ptf, pftt, pttt]

example : InterimParticipates prior val contracts := by
  intro i s
  cases i <;> cases s <;> unfold interimUtility <;> rw [allProfiles] <;>
    norm_num [contracts, charge, val, prior, priorWeight, pair, Finset.sum_filter,
      pff, pft, ptt, ptf, pftt, pttt]

example : ¬ Participates val contracts := by
  intro h
  have := h false (pair false true)
  norm_num [contracts, charge, val, pair] at this

example : ¬ IsDominantStrategyIncentiveCompatible (payoff val) contracts := by
  intro h
  have := h false (pair false true) true
  norm_num [contracts, charge, val, pair, Function.update_apply] at this

/-- Under a point-mass prior even a never-truthful report remains a possible deviation. Here
the supported type pays one for truth and zero after misreporting. -/
example : ¬ IsBayesIncentiveCompatible
    (StdSimplex.single (R := ℝ) (pair false false)).weights
    (StdSimplex.single (R := ℝ) (pair false false)).weights_nonneg
    (StdSimplex.single (R := ℝ) (pair false false)).total_of_fintype
    (fun i r => payoff val i (r i))
    (diracRule (fun _ => ()) (fun r i => if r i then 0 else 1)) := by
  intro h
  have bad := h false false true
  unfold interimUtility at bad
  rw [allProfiles] at bad
  norm_num [Finset.sum_filter, Finsupp.single_apply, val, pair, Function.update_apply,
    pff, Ne.symm pff, pft, ptt, ptf, pftt, pttt] at bad

/-- Expected net collections, not the sum of the outcome values: the first agent's subsidy is
paid three quarters of the time. -/
example : objective prior (fun _ _ => 0) (fun _ _ => 1) contracts = -(1 / 2) := by
  unfold objective
  rw [allProfiles]
  norm_num [contracts, diracRule, charge, prior, priorWeight, pair, Fintype.sum_bool,
    pff, pft, ptt, ptf, pftt, pttt]

/-- A mixed lottery and a subsidy: expected value is two, not the maximum possible value eight. -/
example :
    let q : Bool → ℝ := fun o => if o then 1 / 4 else 3 / 4
    let hq : ∀ o, 0 ≤ q o := fun o => by cases o <;> norm_num [q]
    let h1 : ∑ o, q o = 1 := by norm_num [q, Fintype.sum_bool]
    payoff (T := fun _ : Unit => Bool) (fun _ s o => if s && o then 8 else 0)
      () true (StdSimplex.ofWeights q hq h1, fun _ => -1) = 3 := by
  norm_num [payoff, Fintype.sum_bool]

/-- Decoding two distinct mixed rows retains both the allocation at the selected report and
its signed charge: a subsidy at the Boolean report `true` and a positive charge at `false`. -/
example :
    let q : Reports (fun _ : Unit => Bool) → Bool → ℝ := fun r o =>
      if r () then (if o then 1 / 4 else 3 / 4) else (if o then 2 / 3 else 1 / 3)
    let t : Reports (fun _ : Unit => Bool) → Unit → ℝ := fun r _ => if r () then -2 else 3
    let hn : ∀ r o, 0 ≤ q r o := fun r o => by cases h : r () <;> cases o <;> norm_num [q, h]
    let hs : ∀ r, ∑ o, q r o = 1 := fun r => by
      cases h : r () <;> norm_num [q, h, Fintype.sum_bool]
    let f := ruleOfRows q t hn hs
    (f (fun _ => true)).1.weights true = 1 / 4 ∧ (f (fun _ => true)).2 () = -2 ∧
      (f (fun _ => false)).1.weights true = 2 / 3 ∧ (f (fun _ => false)).2 () = 3 := by
  simp [ruleOfRows]

/-- A lottery may be normalized but nevertheless select a forbidden outcome. -/
example : ¬ Respects (T := Types) (fun _ o => o = false)
    (diracRule (fun _ => true) (fun _ _ => 0)) := by
  intro h
  have bad := h (pair false false) true (by decide)
  simp [diracRule] at bad

/-- Even though the report `(true,true)` has zero mass under the point prior at `(false,false)`,
no valid direct rule can assign weight one to each of two outcomes there. -/
example :
    let r := pair true true
    (StdSimplex.single (R := ℝ) (pair false false)).weights r = 0 ∧
    ¬ ∃ f : Rule Types Bool, ∀ o, (f r).1.weights o = 1 := by
  dsimp only
  constructor
  · simp [ptt]
  · rintro ⟨f, hf⟩
    have h := (f (pair true true)).1.total_of_fintype
    norm_num [Fintype.sum_bool, hf] at h

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis
