/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.EdgeCostPotential

/-! The cancellation includes the root exactly once even when there are no edges. -/

example (f : Option Empty → ℤ) :
    (∑ v, ((∑ w : {w : Empty // Empty.elim w = v}, ((0 : ℤ) + f (some w.val))) +
      (∑ _ : {e : Empty // Empty.elim e = v}, (0 : ℤ)) - f v)) = -f none := by
  simpa using Digraph.sum_outgoing_sub_potential (V := Empty) (E := Empty)
    Empty.elim Empty.elim (fun _ => (0 : ℤ)) (fun _ => 0) f
