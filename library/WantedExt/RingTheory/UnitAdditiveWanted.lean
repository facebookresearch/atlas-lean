/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

public section

namespace WantedExt.RingTheory.UnitAdditiveWanted

/-- **Unit-additive rings.** A commutative ring $R$ with identity is unit-additive
exactly when, for every pair of units $u,v \in R$, the sum $u+v$ is a unit
whenever it is not nilpotent. The zero ring, in which $0=1$, is unit-additive.

Source: Neil Epstein, *Fundamental algebraic sets and locally unit-additive rings*,
Journal of Pure and Applied Algebra **229** (2025), no. 11, article 108112,
§3.1, p. 6. -/
def_wanted unitAdditivity (R : Type*) [CommRing R] :
    { P : Prop //
      (P ↔ ∀ u v : R, IsUnit u → IsUnit v →
        u + v ∉ nilradical R → IsUnit (u + v)) ∧
      ((0 : R) = 1 → P) }

end WantedExt.RingTheory.UnitAdditiveWanted
