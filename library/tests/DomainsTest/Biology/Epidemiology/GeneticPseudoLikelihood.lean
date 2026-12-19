/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GeneticPseudoLikelihood
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for the genetic pseudo-likelihood of a transmission ancestry

Four sampled cases on three aligned positions, with nucleotides coded `0, 1, 2, 3`. Case `0` has
no sampled ancestor; cases `1` and `3` descend from `0`, one generation apart, and case `2` from
`1`, two generations apart. Case `1` has not been sequenced, and case `2` cannot be compared at
the last position.

* Case `3` is compared with its sequenced ancestor `0` over one generation: three comparable
  positions, one difference, `Ω¹ = μ (1 - μ) ^ 2`.
* Case `2` has an unsequenced ancestor, so it is compared with `0`, three generations up: two
  comparable positions, one difference, `Ω¹ = μ (1 - μ) ^ 5`.
* Case `1` is not sequenced and case `0` has no ancestor: neither has a value.
* Negative witness: at `μ = 1/2`, the value for case `2` is not the one with `κ = 2`, the
  generations to its unsequenced ancestor alone.
-/

namespace DomainsTest.Biology.Epidemiology.GeneticPseudoLikelihood

open Domains.Biology.Epidemiology.GeneticPseudoLikelihood

/-- The closest sampled ancestors. -/
def anc : Fin 4 → Option (Fin 4) := ![none, some 0, some 1, some 0]

/-- The generations separating each case from its closest sampled ancestor. -/
def gen : Fin 4 → ℕ+ := ![1, 1, 2, 1]

/-- The sequences: case `1` has none, and case `2` cannot be compared at position `2`. -/
def seqs : Fin 4 → Option (Fin 3 → Option (Fin 4)) :=
  ![some ![some 0, some 1, some 2], none, some ![some 0, some 3, none],
    some ![some 1, some 1, some 2]]

example : sequencedAncestor anc gen seqs (Fintype.card (Fin 4)) 3 = some (0, 1) := by
  decide

-- The ancestor of case `2` is not sequenced, so the walk goes on to case `0`, `2 + 1` generations
-- up.
example : sequencedAncestor anc gen seqs (Fintype.card (Fin 4)) 2 = some (0, 3) := by
  decide

example : comparableSites ![some (0 : Fin 4), some 3, none] ![some 0, some 1, some 2] = 2 ∧
    differences ![some (0 : Fin 4), some 3, none] ![some 0, some 1, some 2] = 1 := by
  decide

example (μ : ℝ) : geneticPseudoLikelihood anc gen seqs μ 3 = some (μ * (1 - μ) ^ 2) := by
  rw [geneticPseudoLikelihood_eq_some (α := anc) (κ := gen) (seq := seqs) μ (i := 3) (j := 0)
    (k := 1) (s := ![some 1, some 1, some 2]) (t := ![some 0, some 1, some 2]) rfl (by decide) rfl]
  have hd : differences ![some (1 : Fin 4), some 1, some 2] ![some 0, some 1, some 2] = 1 := by
    decide
  have hl : comparableSites ![some (1 : Fin 4), some 1, some 2] ![some 0, some 1, some 2] = 3 := by
    decide
  rw [hd, hl, pow_one]

example (μ : ℝ) : geneticPseudoLikelihood anc gen seqs μ 2 = some (μ * (1 - μ) ^ 5) := by
  rw [geneticPseudoLikelihood_eq_some (α := anc) (κ := gen) (seq := seqs) μ (i := 2) (j := 0)
    (k := 3) (s := ![some 0, some 3, none]) (t := ![some 0, some 1, some 2]) rfl (by decide) rfl]
  have hd : differences ![some (0 : Fin 4), some 3, none] ![some 0, some 1, some 2] = 1 := by
    decide
  have hl : comparableSites ![some (0 : Fin 4), some 3, none] ![some 0, some 1, some 2] = 2 := by
    decide
  rw [hd, hl, pow_one]

example (μ : ℝ) : geneticPseudoLikelihood anc gen seqs μ 1 = none := by
  simp [geneticPseudoLikelihood, seqs]

example (μ : ℝ) : geneticPseudoLikelihood anc gen seqs μ 0 = none := by
  have h : sequencedAncestor anc gen seqs 4 0 = none := by decide
  simp [geneticPseudoLikelihood, h]

-- Negative witness: case `2` is compared over three generations, not over the two that separate
-- it from its unsequenced ancestor.
example : geneticPseudoLikelihood anc gen seqs (1 / 2) 2 ≠
    some (1 / 2 * (1 - 1 / 2) ^ (2 * 2 - 1)) := by
  rw [geneticPseudoLikelihood_eq_some (α := anc) (κ := gen) (seq := seqs) _ (i := 2) (j := 0)
    (k := 3) (s := ![some 0, some 3, none]) (t := ![some 0, some 1, some 2]) rfl (by decide) rfl]
  have hd : differences ![some (0 : Fin 4), some 3, none] ![some 0, some 1, some 2] = 1 := by
    decide
  have hl : comparableSites ![some (0 : Fin 4), some 3, none] ![some 0, some 1, some 2] = 2 := by
    decide
  rw [hd, hl]
  norm_num

end DomainsTest.Biology.Epidemiology.GeneticPseudoLikelihood
