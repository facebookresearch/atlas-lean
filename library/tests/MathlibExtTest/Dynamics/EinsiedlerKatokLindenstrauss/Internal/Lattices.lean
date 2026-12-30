/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Lattices

import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

namespace MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Lattices

-- The space of unimodular lattices is Hausdorff, locally compact, second countable, regular and
-- metrizable, and weak limits of measures on it are unique.
example : T2Space X := inferInstance

example : LocallyCompactSpace X := inferInstance

example : SecondCountableTopology X := inferInstance

example : RegularSpace X := inferInstance

example : TopologicalSpace.MetrizableSpace X := inferInstance

example : HasOuterApproxClosed X := inferInstance

-- `SL₃(ℤ)` is closed in `SL₃(ℝ)`.
example : IsClosed (Γ : Set G) := inferInstance

-- Mahler's criterion: lattices without nonzero vectors shorter than `1 / 2` form a compact set.
example : IsCompact (K (1 / 2)) := isCompact_K (by norm_num)

end MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Lattices
