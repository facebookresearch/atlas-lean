/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.StochasticOLGRecursiveEquilibrium

/-!
# Tests for recursive equilibrium in stochastic overlapping-generations economies

Through the specification of `IsRecursiveEquilibrium`, for any economy and candidate data:

* data with a spot price that is not positive at some state are not a recursive equilibrium;
* in a recursive equilibrium, the first good's spot price is `1` at every state;
* in a recursive equilibrium, the state that follows a state after a shock records that shock.
-/

open WantedExt.Economics.StochasticOLGRecursiveEquilibriumWanted

namespace DomainsTest.Economics.StochasticOLGRecursiveEquilibrium

variable (E : StochasticOLGEconomy) (D : RecursiveEquilibriumData E)

-- A spot price that is not positive at some state rules out a recursive equilibrium.
example (z : D.Z) (i : Fin E.C) (h : D.spot z i ≤ 0) : ¬ (IsRecursiveEquilibrium E D).1 :=
  fun hP => absurd (((IsRecursiveEquilibrium E D).2.1 hP).spot_pos z i) (not_lt.mpr h)

-- In a recursive equilibrium, the first good's spot price is `1` at every state.
example (hP : (IsRecursiveEquilibrium E D).1) (z : D.Z) : D.spot z ⟨0, E.hC⟩ = 1 :=
  ((IsRecursiveEquilibrium E D).2.1 hP).spot_norm z

-- In a recursive equilibrium, the successor of a state after a shock records that shock.
example (hP : (IsRecursiveEquilibrium E D).1) (z : D.Z) (s' : Fin E.S) :
    D.shock (D.trans z s') = s' :=
  ((IsRecursiveEquilibrium E D).2.1 hP).shock_trans z s'

end DomainsTest.Economics.StochasticOLGRecursiveEquilibrium
