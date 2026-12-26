/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.HamiltonianBook.Ray

namespace MetaMathlibExt.FiveColor.HamiltonianBook

variable {V : Type} {G : SimpleGraph V} (D : Drawing G) {a b c : V}

-- Opposite sides contribute zero, regardless of the slopes.
example (hab : G.Adj a b) (hac : G.Adj a c) (hb : D.x b < D.x a) (hc : D.x a < D.x c)
    {t u : ℝ} (ht : Near D a b t) (hu : Near D a c u) :
    rayEdge D a c t (D.height a b t) + rayEdge D a b u (D.height a c u) = 0 := by
  have hne : b ≠ c := fun e => (hb.trans hc).ne (congrArg D.x e)
  simpa [tick, hb.not_gt, hc.not_gt] using paired_rays hab hac hne ht hu

end MetaMathlibExt.FiveColor.HamiltonianBook
