/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CoveringByCliquesMemNP

/-!
# COVERING BY CLIQUES membership tests

Use the same NP verifier on a sparse graph with a descending edge and on an input listing that
edge twice, once in each direction.
-/

namespace CSLibExtTest.Complexity.NPComplete.CoveringByCliquesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CoveringByCliques

example :
    let yes := bitEncode ((100, [(97, 2)], 1) : CoveringByCliquesInstance)
    let no := bitEncode ((100, [(97, 2), (2, 97)], 1) : CoveringByCliquesInstance)
    ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
      (∃ w : List Bool, w.length ≤ p.eval yes.length ∧ V (yes, w) = true) ∧
      ¬ ∃ w : List Bool, w.length ≤ p.eval no.length ∧ V (no, w) = true := by
  obtain ⟨p, V, hV, h⟩ := coveringByCliques_mem_NP
  refine ⟨p, V, hV, (h _).mp ?_, mt (h _).mpr ?_⟩
  · simp only [coveringByCliquesDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by unfold WellFormed; decide, 1, le_rfl, fun _ => {v | v.val = 97 ∨ v.val = 2},
      fun _ => ?_, fun u v huv => ⟨0, ?_⟩⟩
    · intro u hu v hv hne
      change u.val = 97 ∨ u.val = 2 at hu
      change v.val = 97 ∨ v.val = 2 at hv
      refine ⟨hne, ?_⟩
      change (u.val, v.val) ∈ [(97, 2)] ∨ (v.val, u.val) ∈ [(97, 2)]
      simp only [List.mem_singleton, Prod.mk.injEq, ne_eq, Fin.ext_iff] at hne ⊢
      grind
    · have he : (u.val, v.val) ∈ [(97, 2)] ∨ (v.val, u.val) ∈ [(97, 2)] := huv.2
      simp only [List.mem_singleton, Prod.mk.injEq, Set.mem_ofPred_eq] at he ⊢
      grind
  · simp [coveringByCliquesDec, bitDecode_bitEncode, WellFormed]

end CSLibExtTest.Complexity.NPComplete.CoveringByCliquesMemNP
