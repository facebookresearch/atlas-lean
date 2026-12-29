/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.LatticeComparison

open MathlibExt.OrbitSeries MvPolynomial
open MathlibExt.GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

-- No invertibility of the group order in the coefficient field is needed.
example (G : Subgroup (GL (Fin 2) (ZMod 2))) [Fintype G] [DecidableEq G] (c : Frame G) :
    ∃ e, PoleJet (hilbert (homogeneousSubmodule (Fin 2) (ZMod 2)) -
        ∑ i, PowerSeries.X ^ c.d i * poincareSeries G) 2 0 e ∧
      PoleJet (hilbert (columnPiece G) -
        ∑ i, PowerSeries.X ^ c.d i * hilbert (homogeneousSubmodule (Fin 2) (ZMod 2)))
        2 0 (Fintype.card G * e) := c.comparison (fixed_data G)
