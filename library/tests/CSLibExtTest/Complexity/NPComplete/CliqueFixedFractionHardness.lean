/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueFixedFractionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- With a non-reduced fraction, the same map must accept the empty conjunction and reject
-- both the single empty clause and a truncated input. All three have zero literal occurrences.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    cliqueFixedFractionDec 2 4 (f (encodeCNF [])) = true ∧
    cliqueFixedFractionDec 2 4 (f (encodeCNF [[]])) = false ∧
    cliqueFixedFractionDec 2 4 (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_cliqueFixedFraction 2 4 (by decide) (by decide)
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction
