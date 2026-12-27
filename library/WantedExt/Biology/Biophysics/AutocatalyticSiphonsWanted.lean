/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.AutocatalyticSiphons

/-!
# Persistence of reaction networks without drainable siphons

A positive reaction network with real complexes, finitely many species and finitely many
reactions, none of whose nonempty siphons is drainable, is persistent: for all positive rate
constants, no solution of the mass-action system started in the open positive orthant has an
omega-limit point on the boundary of the orthant.

## References

* [A. Deshpande and M. Gopalkrishnan,
  *Autocatalysis in reaction networks*][deshpande2014autocatalysis]
-/

public section

namespace WantedExt.Biology.Biophysics.AutocatalyticSiphonsWanted

open MathlibExt.Biology.Dynamics Domains.Biology.Biophysics.AutocatalyticSiphons

/-- **Reaction networks without drainable siphons are persistent.** Let $G$ be a positive
reaction network with real complexes, finitely many species and finitely many reactions. If no
nonempty siphon of $G$ is drainable, then $G$ is persistent: for all rate constants $k > 0$ and
every solution $x$ of the mass-action system with $x(0) \in \mathbb{R}_{>0}^S$, every
omega-limit point of $x$ has all coordinates positive.

Source: [A. Deshpande and M. Gopalkrishnan, *Autocatalysis in reaction networks*
(Theorem 6.2 and Remark 6.3)][deshpande2014autocatalysis]. -/
theorem_wanted isPersistent_of_forall_isSiphon_not_isDrainable {S ρ : Type*} [Fintype S]
    [Fintype ρ] (N : RealExponentNetwork S ρ) (hN : IsPositive N)
    (h : ∀ T : Finset S, T.Nonempty → IsSiphon N T → ¬ IsDrainable N T) : IsPersistent N

end WantedExt.Biology.Biophysics.AutocatalyticSiphonsWanted
