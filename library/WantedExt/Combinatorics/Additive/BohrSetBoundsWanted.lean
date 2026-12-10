/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Additive.BohrSet

/-!
# Volume and doubling bounds for Bohr sets

Targets for two size bounds for the closed Bohr sets in
`MathlibExt.Combinatorics.BohrSet.bohrSet`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.BohrSet

/-- **Volume lower bound for a Bohr set.** In a finite abelian group `G`, the Bohr set
with frequency set `Γ` and radius `ρ`, where `0 < ρ ≤ 1 / 2`, has size at least
`(ρ / 2) ^ Γ.card * |G|`. Both cardinalities are compared as real numbers.

Source: ATLAS, *Volume lower bound and doubling inequality for Bohr sets*, part (1)
(article `af_b60b9aa34bc350e18f97ba2b`). The article cites Tao and Vu, *Additive Combinatorics*,
§4.4, https://doi.org/10.1017/cbo9780511755149, and Bourgain, *On triples in arithmetic
progression*, §2, https://doi.org/10.1007/s000390050105.
-/
public theorem_wanted bohrSet_ncard_lower_bound {G : Type*} [AddCommGroup G] [Finite G]
    (Γ : Finset (G →+ UnitAddCircle)) (ρ : ℝ) (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 2) :
    (ρ / 2) ^ Γ.card * (Nat.card G : ℝ) ≤ ((bohrSet Γ ρ).ncard : ℝ)

/-- **Radius-doubling bound for a Bohr set.** In a finite abelian group, for a fixed
frequency set `Γ` and `0 < ρ ≤ 1 / 2`, doubling the radius enlarges the Bohr set by a
factor of at most `4 ^ Γ.card`.

Source: ATLAS, *Volume lower bound and doubling inequality for Bohr sets*, part (2)
(article `af_b60b9aa34bc350e18f97ba2b`). The article cites Tao and Vu, *Additive Combinatorics*,
§4.4, https://doi.org/10.1017/cbo9780511755149, and Bourgain, *On triples in arithmetic
progression*, §2, https://doi.org/10.1007/s000390050105.
-/
public theorem_wanted bohrSet_ncard_double_le {G : Type*} [AddCommGroup G] [Finite G]
    (Γ : Finset (G →+ UnitAddCircle)) (ρ : ℝ) (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 2) :
    (bohrSet Γ (2 * ρ)).ncard ≤ 4 ^ Γ.card * (bohrSet Γ ρ).ncard

end MathlibExt.Combinatorics.BohrSet
