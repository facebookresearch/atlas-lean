/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SymbolicDynamics.MissingPatternEntropyGap
import MathlibExt.TheoryOfComputation.FullShiftEntropy

/-!
# Tests for the missing-pattern entropy gap

On the group with two elements, with the constant sequence of the whole group as right Følner
sequence and the whole group as the single tile, the configurations `G → Bool` other than the
constant `true` one have entropy less than `log 2`, while the full shift has entropy exactly
`log 2`, so the missing pattern cannot be dropped.
-/

namespace MathlibExtTest.Dynamics.SymbolicDynamics.MissingPatternEntropyGap

open Cslib.FolnerPatternEntropyWanted MathlibExt.Dynamics.SymbolicDynamics
open scoped Pointwise

private abbrev G := Multiplicative (ZMod 2)

-- Every configuration except the constant `true` one.
private def notAllTrue : Set (G → Bool) := {x | x ≠ fun _ => true}

private theorem isETiling_univ_one :
    MetaMathlibExt.IsETiling (Finset.univ : Finset G) {1} :=
  ⟨Finset.univ_nonempty, Set.pairwiseDisjoint_singleton _ _, Finset.univ, by simp⟩

private theorem notAllTrue_missing : ∀ t ∈ ({1} : Set G),
    patternSet notAllTrue (t • (Finset.univ : Finset G)) ⊂ Set.univ := by
  intro t _
  refine Set.ssubset_univ_iff.mpr fun h => ?_
  obtain ⟨x, hx, hxp⟩ :
      (fun _ => true : ↥(t • (Finset.univ : Finset G)) → Bool) ∈
        patternSet notAllTrue (t • Finset.univ) := h ▸ Set.mem_univ _
  refine hx (funext fun g => ?_)
  have hg : g ∈ t • (Finset.univ : Finset G) :=
    Finset.mem_smul_finset.mpr ⟨t⁻¹ * g, Finset.mem_univ _, by simp [smul_eq_mul]⟩
  exact congrFun hxp ⟨g, hg⟩

example : patternEntropy (fun _ => (Finset.univ : Finset G)) notAllTrue < Real.log 2 := by
  have h := patternEntropy_lt_log_card_of_missing_pattern (A := Bool) (by simp)
    (fun _ => (Finset.univ : Finset G)) RightFolner.isRightFolnerSequence_univ notAllTrue
    ⟨fun _ => false, fun h => Bool.false_ne_true (congrFun h 1)⟩ Finset.univ {1} isETiling_univ_one
    notAllTrue_missing
  simpa using h

example : patternEntropy (fun _ => (Finset.univ : Finset G)) (Set.univ : Set (G → Bool)) =
    Real.log 2 := by
  simpa using Cslib.FullShiftEntropyWanted.folner_full_shift_entropy_eq_log_card (A := Bool)
    (fun _ => (Finset.univ : Finset G)) RightFolner.isRightFolnerSequence_univ

end MathlibExtTest.Dynamics.SymbolicDynamics.MissingPatternEntropyGap
