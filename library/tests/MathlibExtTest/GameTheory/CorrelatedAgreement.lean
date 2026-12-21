/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.CorrelatedAgreement
import Mathlib.Algebra.BigOperators.Fin

/-!
# Correlated agreement: truthful, flipped, and uninformative channels

Both marginals of the first fixture are fair, but same-task pairs agree three times as often as
they disagree. The second fixture has negative association and unequal row and column marginals.
It evaluates the fixed score outside the source's positive-correlation assumption. A raw table
of total mass one half shows why the zero-payment theorem requires a normalized signal law.
-/

namespace MathlibExtTest.GameTheory.CorrelatedAgreement

open MathlibExt.GameTheory.CorrelatedAgreement
open MathlibExt.GameTheory.Regret

private noncomputable def prior (s : Fin 2 × Fin 2) : ℝ := if s.1 = s.2 then 3/8 else 1/8

private noncomputable def truth : Fin 2 → unitInterval := ![0, 1]
private noncomputable def flipBit : Fin 2 → unitInterval := ![1, 0]

private theorem normalized : IsSimplex prior := (isSimplex_iff _).mpr
  ⟨fun s => by unfold prior; split <;> norm_num, by
    rw [Fintype.sum_prod_type]; norm_num [Fin.sum_univ_two, prior]⟩

example : expectedPayment prior truth truth = 1 / 4 := by
  rw [expectedPayment_eq normalized]; norm_num [prior, truth]

example : expectedPayment prior flipBit flipBit = 1 / 4 := by
  norm_num [expectedPayment, Fin.sum_univ_two, agreementProb, prior, flipBit]

example : expectedPayment prior truth flipBit = -(1 / 4) := by
  norm_num [expectedPayment, Fin.sum_univ_two, agreementProb, prior, truth, flipBit]

example (a : Fin 2 → unitInterval) (k : unitInterval) :
    expectedPayment prior (fun _ => k) a = 0 ∧ expectedPayment prior a (fun _ => k) = 0 :=
  ⟨expectedPayment_eq_zero_of_constant normalized _ _ (Or.inl rfl),
   expectedPayment_eq_zero_of_constant normalized _ _ (Or.inr rfl)⟩

private noncomputable def asymmetric (s : Fin 2 × Fin 2) : ℝ :=
  ![![(1 : ℝ)/10, 4/10], ![3/10, 2/10]] s.1 s.2

example : expectedPayment asymmetric truth truth = -(1 / 5) := by
  norm_num [expectedPayment, Fin.sum_univ_two, agreementProb, asymmetric, truth]

example : expectedPayment (fun _ => (1 : ℝ) / 8)
    (fun _ => (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) truth = 1 / 8 := by
  norm_num [expectedPayment, Fin.sum_univ_two, agreementProb, truth]

example : expectedPayment asymmetric truth (fun _ => 1) = 0 := by
  norm_num [expectedPayment, Fin.sum_univ_two, agreementProb, asymmetric, truth]

example : agreementProb (1/4) (2/3) = 5/12 := by norm_num [agreementProb]

end MathlibExtTest.GameTheory.CorrelatedAgreement
