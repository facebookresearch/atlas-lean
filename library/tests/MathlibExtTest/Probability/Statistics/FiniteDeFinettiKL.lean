/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.FiniteDeFinettiKL
import Mathlib.Tactic

/-! # Finite de Finetti KL bounds at small sample sizes -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory ProbabilityTheory.FiniteDeFinetti Set
open scoped ENNReal
namespace MathlibExtTest.Probability.FiniteDeFinettiKL

private abbrev perm3 := cond (uniformOn (Set.univ : Set (Fin 3 → Fin 3))) {x | Function.Injective x}
private abbrev takeTwo := Fin.castLEEmb (by decide : 2 ≤ 3)

-- For two iid uniform draws from three labels, the no-collision chance is 6/9; for the permutation
-- marginal it is 1.
example : klDiv (perm3.map (fun x i ↦ x (takeTwo i))) (empiricalIID perm3 2) =
    ENNReal.ofReal (Real.log (3 / 2)) := by
  have h := (permutation_empiricalIID_exact takeTwo).2
  convert h using 3; norm_num [Nat.descFactorial_succ]

-- At full length the loss is log(27/6). This endpoint is not a limiting statement.
example : klDiv perm3 (empiricalIID perm3 3) = ENNReal.ofReal (Real.log (9 / 2)) := by
  have h := (permutation_empiricalIID_exact (Function.Embedding.refl (Fin 3))).2
  change klDiv (perm3.map id) _ = _ at h
  rw [Measure.map_id] at h; convert h using 3; norm_num [Nat.descFactorial_succ]

-- For an exchangeable law, a single empirical iid resample reproduces the marginal exactly, even on
-- a real alphabet.
example (P : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure P]
    (h : ∀ σ : Equiv.Perm (Fin 3), P.map (fun x i ↦ x (σ i)) = P) (e : Fin 1 ↪ Fin 3) :
    P.map (fun x i ↦ x (e i)) = empiricalIID P 1 := by
  have le := klDiv_empiricalIID_le P h e
  apply klDiv_eq_zero_iff.1; apply le_antisymm _ bot_le
  simpa [Nat.descFactorial_succ] using le

-- Mixing does not evade the lower bound. The parameter can carry any probability law.
example {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) [IsProbabilityMeasure π]
    (K : Kernel Θ (Fin 3)) [IsMarkovKernel K] (P : Measure (Fin 2 → Fin 3))
    [IsProbabilityMeasure P] (hit : P {x | Function.Injective x} = 1) :
    ENNReal.ofReal (Real.log (3 / 2)) ≤ klDiv P (π.bind fun t ↦ Measure.pi fun _ : Fin 2 ↦ K t) := by
  convert le_klDiv_iidMixture_of_injective P hit π K using 3; norm_num [Nat.descFactorial_succ]

end MathlibExtTest.Probability.FiniteDeFinettiKL
