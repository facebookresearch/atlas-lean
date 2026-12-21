/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SpectralWalkSampler
import Mathlib.Data.Fin.VecNotation
meta import MathlibExt.InformationTheory.SpectralWalkSampler
meta import Mathlib.Data.Fin.VecNotation

/-! # Four vertices, two moves, four seed bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.2, Theorems 4.22–4.23, pp. 98–101, concern concentration
and asymptotic sampler budgets. These finite path-count and rounding tests are supplied here.
The bipartite example tests path sampling, not a claim that it has small absolute contraction. -/

namespace SpectralWalkSamplerTests

open MathlibExt.InformationTheory.SpectralWalkSampler MathlibExt.Combinatorics.SpectralExpander
open Finset

private abbrev V := Fin 2 → Bool
private def G : SimpleGraph V where
  Adj u v := u 0 ≠ v 0
  symm := ⟨fun _ _ h ↦ Ne.symm h⟩
  loopless := ⟨fun _ h ↦ h rfl⟩
private local instance : DecidableRel G.Adj := fun u v ↦ inferInstanceAs (Decidable (u 0 ≠ v 0))
private def ports (v : V) : (Fin 1 → Bool) ≃ G.neighborSet v where
  toFun a := ⟨![!(v 0), a 0], by change v 0 ≠ !(v 0); cases v 0 <;> decide⟩
  invFun w := fun _ ↦ w.val 1
  left_inv a := by funext i; fin_cases i; rfl
  right_inv w := by
    apply Subtype.ext; funext i; fin_cases i
    · have h : v 0 ≠ w.val 0 := w.property
      change (!(v 0)) = w.val 0
      cases hv : v 0 <;> cases hw : w.val 0 <;> simp_all
    · rfl
private lemma reg : G.IsRegularOfDegree 2 := fun v ↦ by
  rw [← G.card_neighborSet_eq_degree, ← Fintype.card_congr (ports v)]; decide

-- The first bit must alternate. The other bit is read from the start or the next label.
-- Revisiting the initial vertex is allowed and is counted as a further visit.
#guard sample G ports 2 ![true, false, false, false] ==
  ![![true, false], ![false, false], ![true, false]]

-- For the bounded test that reads the second bit, absolute deviation 1/2 occurs on exactly
-- the two constant second-bit patterns (four of sixteen seeds); all-true uses two seeds.
private def extreme (w : Fin 3 → V) := ∀ i, w i 1 = w 0 1
private instance : DecidablePred extreme := fun w ↦
  inferInstanceAs (Decidable (∀ i, w i 1 = w 0 1))

example : walkProb G 2 reg (by decide) 2 extreme = 1 / 4 := by
  have h := (walk_fraction G reg ports 2 extreme).symm
  have count : #{z | extreme (sample G ports 2 z)} = 4 := by decide +kernel
  exact h.trans (by rw [count]; norm_num)

example : #{z | ∀ i, sample G ports 2 z i 1 = true} = 2 := by decide +kernel

-- The walk average also handles non-Boolean values. On the displayed walk all second
-- bits are false; the empirical mean is 1/4 whereas the uniform mean is 1/2.
example : deviation (fun v : V ↦ if v 1 then 3 / 4 else 1 / 4)
    (sample G ports 2 ![true, false, false, false]) = -(1 / 4) := by
  have hp : sample G ports 2 ![true, false, false, false] =
      ![![true, false], ![false, false], ![true, false]] := by decide +kernel
  have hf : #{v : V | v 1 = true} = 2 := by decide +kernel
  have hn : #{v : V | v 1 = false} = 2 := by decide +kernel
  rw [hp, deviation, Fin.sum_univ_three]; norm_num [sum_ite, hf, hn, V]

-- A guard against confusing natural and base-two logarithms, or moves and visits.
example : samples 1 1 (2 / Real.exp 1) = 4 := by
  simp [samples, Real.log_exp]

end SpectralWalkSamplerTests
