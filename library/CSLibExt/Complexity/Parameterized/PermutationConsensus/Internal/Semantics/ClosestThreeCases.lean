/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestRelativeAssembled

/-! # Closest Three Cases -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv MetaMathlibExt.BitstringEncoding

/- The remaining block-interchange metric fact, phrased on the common anchored alphabet. -/
def BlockIdentityLaw : Prop :=
  ∀ n d (p : Perm (Fin n)),
    within (.moves .blockInterchange) (permWord p) (permWord (1 : Perm (Fin n))) d = true ↔
      moveCount ((successor p)⁻¹*referenceCycle n) ≤ 2*d

/- The same raw-input machine statement for all three moves, with the block metric
fact isolated from the finite-control implementation. -/
theorem closest_time_from_block_identity (hblock : BlockIdentityLaw) (m : Move)
    (hm : m = .swap ∨ m = .shortBlock ∨ m = .blockInterchange) :
    ∃ (k states c : ℕ) (p : Polynomial ℕ) (tm : _root_.Turing.MultiTapeTM k Bool (Fin states)),
      ∀ w,
        let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
        tm.Computes w [language (.moves m) .closest none w] ∧
          tm.RunsInTime w (p.eval w.length * (d + 2) ^ (c * (d + 1))) := by
  rcases hm with rfl | rfl | rfl
  · exact closest_swap_time
  · exact closest_shortBlock_time
  · exact relative_mode_time true (fun n d _ => block_pair_metric_of_identity d (hblock n d))

end Cslib.Complexity.PermutationConsensus.ClosestSearch
