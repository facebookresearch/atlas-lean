/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MultiRatePoissonTreeProcess
import Mathlib.Tactic.NormNum

@[expose] public section

open Cslib.Bioinformatics.Phylogenetics Phylogenetics.PoissonTreeProcess

namespace MultiRatePoissonTreeProcessTest

private def cherry (x : ℝ) : BranchLengthTree Unit := .node x (.leaf ()) x (.leaf ())

private def tree : BranchLengthTree Unit := .node 1 (cherry 1) 3 (cherry 3)

private def cut : Delimitation tree := .split (.stop _) (.stop _)

example : tree.LengthsPos := by norm_num [tree, cherry, BranchLengthTree.LengthsPos]

example : (cut.blocks .multi).map Multiset.card = [2, 2, 2] := by
  simp [cut, tree, cherry, Delimitation.blocks, Delimitation.speciation, Delimitation.species,
    branchLengths]

example : (cut.blocks .single).map fittedRate = [1 / 2, 1 / 2] := by
  norm_num [cut, tree, cherry, Delimitation.blocks, Delimitation.speciation, Delimitation.species,
    branchLengths, fittedRate]

example : (cut.blocks .multi).map fittedRate = [1 / 2, 1, 1 / 3] := by
  norm_num [cut, tree, cherry, Delimitation.blocks, Delimitation.speciation, Delimitation.species,
    branchLengths, fittedRate]

example : cut.rateCount .multi = 3 ∧ cut.rateCount .single = 2 := by
  norm_num [cut, tree, cherry, Delimitation.rateCount, Delimitation.blocks, Delimitation.speciation,
    Delimitation.species, branchLengths]

example : cut.correction .multi = 6 ∧ cut.correction .single = 2 := by
  norm_num [cut, tree, cherry, Delimitation.correction, Delimitation.rateCount, Delimitation.blocks,
    Delimitation.speciation, Delimitation.species, branchLengths]

-- The root stop is a single exponential, with no fitted speciation rate.
example : (Delimitation.stop tree).rateCount .multi = 1 := by
  norm_num [tree, cherry, Delimitation.rateCount, Delimitation.blocks, Delimitation.speciation,
    Delimitation.species, branchLengths]

-- Two samples, one estimated parameter: the denominator n − K − 1 vanishes.
example : (Delimitation.stop (cherry 1)).aicc .multi = none := by
  norm_num [cherry, Delimitation.aicc, Delimitation.rateCount, Delimitation.blocks,
    Delimitation.speciation, Delimitation.species, branchLengths]

-- At a singleton tip both blocks are empty and even a noncanonical positive rate is optimal.
example : Real.log (blockLikelihood 0 7) = blockProfile 0 ∧ fittedRate 0 = 1 := by
  simp [blockLikelihood, blockProfile, fittedRate]

example : cut.splitsAt [] = true ∧ cut.splitsAt [false] = false := by decide

example : Delimitation.SplitMove (.stop tree) cut := .root

example : Delimitation.nodeSupport (T := tree) ∅ [] = 0 := by
  simp [Delimitation.nodeSupport]

example : (Delimitation.stop (cherry 1)).correctedWeight = 0 := by
  rw [Delimitation.correctedWeight, Delimitation.aiccAtCount_rateCount]
  norm_num [cherry, Delimitation.aicc, Delimitation.rateCount, Delimitation.blocks,
    Delimitation.speciation, Delimitation.species, branchLengths]

-- A singleton + cherry delimitation of three tips: four unit-length edges, three blocks,
-- but just two identifiable rates. The criterion genuinely changes under block counting.
private def triplet : BranchLengthTree Unit := .node 1 (.leaf ()) 1 (cherry 1)
private def singletonCherry : Delimitation triplet := .split (.stop _) (.stop _)

private theorem singletonCherry_scores :
    (singletonCherry.blocks .multi).map Multiset.card = [2, 0, 2] ∧
    singletonCherry.rateCount .multi = 2 ∧ singletonCherry.aicc .multi = some 24 ∧
    singletonCherry.aiccAtCount .multi (singletonCherry.blocks .multi).length = none := by
  norm_num [singletonCherry, triplet, cherry, Delimitation.aiccAtCount, Delimitation.aicc,
    Delimitation.aic, Delimitation.correction, Delimitation.rateCount, Delimitation.profile,
    blockProfile, Delimitation.blocks, Delimitation.speciation, Delimitation.species, branchLengths]

-- The count is a rule for every candidate (not a single number shared by all cuts).
private def allListed (d : Delimitation triplet) : ℕ := (d.blocks .multi).length

private theorem singletonCherry_weights :
    0 < singletonCherry.correctedWeight ∧ singletonCherry.correctedWeight allListed = 0 := by
  obtain ⟨_, _, hs, ha⟩ := singletonCherry_scores
  constructor
  · simpa only [Delimitation.correctedWeight, Delimitation.aiccAtCount_rateCount, hs,
      Option.elim_some] using Real.exp_pos (-(24 : ℝ) / 2)
  · simp only [Delimitation.correctedWeight, allListed, ha, Option.elim_none]

-- When it is the only candidate, a defined score selects the cut; no score cannot select it.
example : Delimitation.IsBest {singletonCherry} singletonCherry ∧
    ¬ Delimitation.IsBest {singletonCherry} singletonCherry allListed := by
  obtain ⟨_, _, hs, ha⟩ := singletonCherry_scores
  simp [Delimitation.IsBest, allListed, hs, ha]

-- The root splits in this cut. Its singleton candidate set gives support one versus zero.
example : Delimitation.nodeSupport {singletonCherry} [] = 1 ∧
    Delimitation.nodeSupport {singletonCherry} [] allListed = 0 := by
  classical
  have hp : singletonCherry.splitsAt [] = true := rfl
  obtain ⟨hw, hz⟩ := singletonCherry_weights
  simp [Delimitation.nodeSupport, Finset.filter_singleton, hp, hw.ne', hz]

-- The same legal proposal has a positive-weight current state for both conventions. It can
-- be accepted by the default rule but the all-block rule assigns the proposed cut zero weight.
example : let root := Delimitation.stop triplet
    0 < root.correctedWeight allListed ∧ 0 < root.acceptance singletonCherry ∧
      root.acceptance singletonCherry allListed = 0 := by
  let root := Delimitation.stop triplet
  change 0 < root.correctedWeight allListed ∧ 0 < root.acceptance singletonCherry ∧
    root.acceptance singletonCherry allListed = 0
  have n : (branchLengths triplet).card = 4 := by norm_num [triplet, cherry, branchLengths]
  have k : root.rateCount .multi = 1 := by
    norm_num [root, triplet, cherry, Delimitation.rateCount, Delimitation.blocks,
      Delimitation.speciation, Delimitation.species, branchLengths]
  have a : allListed root = 2 := by
    simp [allListed, root, Delimitation.blocks, Delimitation.species]
  have hw : 0 < root.correctedWeight := by
    rw [Delimitation.correctedWeight, Delimitation.aiccAtCount_rateCount]
    simp [Delimitation.aicc, k, n, Real.exp_pos]
  have move : Delimitation.SplitMove root singletonCherry := .root
  obtain ⟨hp, hz⟩ := singletonCherry_weights
  refine ⟨?_, lt_min zero_lt_one (mul_pos (div_pos hp hw) (div_pos
    (Delimitation.proposal_pos_of_neighbor (.inr move))
    (Delimitation.proposal_pos_of_neighbor (.inl move)))), ?_⟩
  · simp [Delimitation.correctedWeight, a, Delimitation.aiccAtCount, n, Real.exp_pos]
  · simp [Delimitation.acceptance, hz]

-- The root stop can split to `cut`; the reverse merge is also proposed with positive mass.
example : 0 < (Delimitation.stop tree).proposal cut ∧ 0 < cut.proposal (.stop tree) :=
  ⟨Delimitation.proposal_pos_of_neighbor (.inl .root),
    Delimitation.proposal_pos_of_neighbor (.inr .root)⟩

-- A positive-weight proposal on the four-tip tree can actually be accepted.
example : 0 < (Delimitation.stop tree).acceptance cut := by
  have n : (branchLengths tree).card = 6 := by norm_num [tree, cherry, branchLengths]
  have weight (d : Delimitation tree) (hk : d.rateCount .multi + 1 < 6) :
      0 < d.correctedWeight := by
    simp [Delimitation.correctedWeight, Delimitation.aicc, n, hk, Real.exp_pos]
  have hw₁ : 0 < (Delimitation.stop tree).correctedWeight := weight _ (by
    norm_num [tree, cherry, Delimitation.rateCount, Delimitation.blocks, Delimitation.speciation,
      Delimitation.species, branchLengths])
  have hw₂ : 0 < cut.correctedWeight := weight _ (by
    norm_num [cut, tree, cherry, Delimitation.rateCount, Delimitation.blocks,
      Delimitation.speciation, Delimitation.species, branchLengths])
  exact lt_min zero_lt_one (mul_pos (div_pos hw₂ hw₁) (div_pos
    (Delimitation.proposal_pos_of_neighbor (.inr .root))
    (Delimitation.proposal_pos_of_neighbor (.inl .root))))

-- A two-tip tree has just two cuts. Each has one legal move and one unavailable move type.
example : let root : Delimitation (cherry 1) := .stop _
    let full : Delimitation (cherry 1) := .split (.stop _) (.stop _)
    root.proposal full = 1 / 2 ∧ root.proposal root = 1 / 2 ∧
      full.proposal root = 1 / 2 ∧ full.proposal full = 1 / 2 := by
  classical
  dsimp only
  let z : Delimitation (cherry 1) := .stop _
  let o : Delimitation (cherry 1) := .split (.stop _) (.stop _)
  change z.proposal o = _ ∧ z.proposal z = _ ∧ o.proposal z = _ ∧ o.proposal o = _
  have hall : Delimitation.allCuts (cherry 1) = {z, o} := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro _
      dsimp only [z, o, cherry]
      cases d with
      | stop => exact Or.inl rfl
      | split l r => cases l; cases r; exact Or.inr rfl
    · exact fun _ => Delimitation.mem_allCuts d
  have hzz : ¬ z.SplitMove z := by
    intro h
    dsimp only [z, cherry] at h
    cases h
  have hoz : ¬ o.SplitMove z := by
    intro h
    dsimp only [o, z, cherry] at h
    cases h
  have hzo : z.SplitMove o := .root
  have hoo : ¬ o.SplitMove o := by
    intro h
    dsimp only [o, cherry] at h
    cases h with
    | left _ h => cases h
    | right _ h => cases h
  have hne : o ≠ z := by
    intro h
    dsimp only [o, z, cherry] at h
    cases h
  norm_num [Delimitation.proposal, Delimitation.moveMass, Delimitation.moveTargets, hall,
    Finset.filter_insert, Finset.filter_singleton, hzz, hoz, hzo, hoo, hne, Ne.symm hne]

-- No moves exist at a single tip: the entire row mass stays there.
example (a : Unit) : (Delimitation.stop (.leaf a)).proposal (.stop _) = 1 := by
  simpa [Delimitation.allCuts] using (Delimitation.proposal_stochastic (.stop (.leaf a))).2

-- Skipping the intermediate cut and splitting a grandchild too is not a single move.
private def twoSplits : Delimitation tree := .split (.split (.stop _) (.stop _)) (.stop _)

example : (Delimitation.stop tree).proposal twoSplits = 0 ∧
    (Delimitation.stop tree).acceptance twoSplits = 0 := by
  have hf : ¬ Delimitation.SplitMove (.stop tree) twoSplits := by intro h; cases h
  have hr : ¬ Delimitation.SplitMove twoSplits (.stop tree) := by intro h; cases h
  have hne : twoSplits ≠ .stop tree := by intro h; cases h
  exact ⟨Delimitation.proposal_eq_zero_of_non_neighbor hne hf hr,
    Delimitation.acceptance_eq_zero_of_non_neighbor hne ⟨hf, hr⟩⟩

end MultiRatePoissonTreeProcessTest
