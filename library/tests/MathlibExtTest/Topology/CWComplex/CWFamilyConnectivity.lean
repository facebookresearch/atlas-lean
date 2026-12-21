/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.CWFamilyConnectivity
import Mathlib.Tactic

noncomputable section
open Set TopCat DiskFamily Topology

-- For a path-connected CW complex X of dimension at most n, vanishing of the homotopy groups
-- π₁, …, πₙ at one basepoint forces *every* map out of X to be freely nullhomotopic, with no
-- connectivity hypothesis at all on its target.
example {X Y : TopCat.{0}} (c : TopCat.CWComplex X) (n : ℕ) (dim : ∀ γ : c.Cells, γ.j ≤ n)
    [PathConnectedSpace X] (x₀ : X) (πzero : ∀ k, 0 < k → k ≤ n → Subsingleton (π_ k X x₀))
    (f : C(X, Y)) : f.Nullhomotopic := by
  have : ContractibleSpace X := DiskFamily.contractible c n dim x₀ πzero
  exact (id_nullhomotopic X).comp_right f

end
