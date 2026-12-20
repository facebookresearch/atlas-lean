/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegistersMemNP

/-!
# The verifier on graphs consisting entirely of isolated vertices

The empty program suffices even when the binary vertex count is large. The bound must
nevertheless be positive, and undecodable inputs have no accepting short certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.CodeGenerationWithUnlimitedRegistersMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegisters

private abbrev isolated (n k : ℕ) : CodeGenerationWithUnlimitedRegistersInstance := (n, [], k)

private theorem isolated_iff (n k : ℕ) :
    codeGenerationWithUnlimitedRegistersDec (bitEncode (isolated n k)) = true ↔ 0 < k := by
  classical
  simp only [codeGenerationWithUnlimitedRegistersDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun h => h.1.2.2.2.2.2, fun hk => ⟨?_, ?_⟩⟩
  · have noArc (x y : Fin n) : ¬ Relation.TransGen (Graph (isolated n k)).Adj x y := by
      intro h
      cases h with
      | single h => simp [Graph, isolated] at h
      | tail _ h => simp [Graph, isolated] at h
    refine ⟨by simp, by simp, fun v => noArc v v, ?_, by simp, hk⟩
    intro v
    simp [Graph, isolated]
  · let s : Registers n := fun r => if h : r < n then some ⟨r, h⟩ else none
    refine ⟨[], Nat.zero_le _, fun _ => s, ?_, ?_, fun j => Fin.elim0 j, ?_⟩
    · simp [IsLeaf, Graph, isolated]
    · intro u _
      refine ⟨u.val, by simp [s, isolated, u.isLt], ?_⟩
      intro r hr
      change s r = some u at hr
      unfold s at hr
      split at hr
      · exact congrArg Fin.val (Option.some.inj hr)
      · contradiction
    · exact fun v _ => ⟨0, v.val, by simp [s, isolated, v.isLt]⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ n k, (∃ w : List Bool, w.length ≤ p.eval (bitEncode (isolated n k)).length ∧
      V (bitEncode (isolated n k), w) = true) ↔ 0 < k) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ V ([true], w) = true := by
  obtain ⟨p, V, hv, correct⟩ := codeGenerationWithUnlimitedRegisters_mem_NP
  refine ⟨p, V, hv, fun n k => (correct _).symm.trans (isolated_iff n k), ?_⟩
  have bad : bitDecode (α := CodeGenerationWithUnlimitedRegistersInstance) [true] = none := rfl
  exact mt (correct [true]).mpr (by simp [codeGenerationWithUnlimitedRegistersDec, bad])

end CSLibExtTest.Complexity.NPComplete.CodeGenerationWithUnlimitedRegistersMemNP
