/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Interface5

/-!
# Translating a wire preserves its number of internal vertices
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Layout

open Streets Lanes

example (b : List Bool) (u : Positions.Box 1 1) (t : Token (flags b u))
    (q : Switch.Kind) (v : Z) :
    let g := diagram 1 1 b
    let i := (q, lineAt b u t)
    (((Cable.bundles v route).paths g).mid i).length =
      (((Cable.bundles 0 route).paths g).mid i).length := by
  obtain ⟨_, hf⟩ := local_words
  have hv := (hf 1 1 b u t q v).2.1
  have hz := (hf 1 1 b u t q 0).2.1
  dsimp only
  rw [hv, hz, List.length_map, List.length_map]
