/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.DoubleSpiralComponents
import Mathlib.Topology.Subpath
import Mathlib.Tactic

noncomputable section
open Set Metric Topology LimitSpiral

-- A continuous path cannot meet both limit circles, even at intermediate times.
example {x y : locus} (p : Path x y) (s t : unitInterval) (a b : Circle)
    (ha : p s = rim false a) (hb : p t = rim true b) : False := by
  obtain ⟨e, _, h, _⟩ := components
  have eq := ZerothHomotopy.sound (p.subpath s t)
  rw [ha, hb] at eq
  have q := congrArg e eq; rw [h, h] at q; contradiction

end
