/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing

namespace WantedExt.RingTheory.GoldmanDomainWanted

/-- **Goldman domain.** Let $D$ be a commutative integral domain with identity and $K$ its
field of fractions, with $D$ identified with its image in $K$. Then $D$ is a Goldman domain
(or G-domain) when $K$ is finitely generated as a $D$-algebra, that is, when there are
$t_1, \ldots, t_m \in K$ such that $K = D[t_1, \ldots, t_m]$.

Sources: Dario Spirito, *Isolated points of the Zariski space*, New York Journal of
Mathematics 28 (2022), 800-823, §4, p. 806, https://nyjm.albany.edu/j/2022/28-32p.pdf;
Robert W. Gilmer, Jr., *The pseudo-radical of a commutative ring*, Pacific Journal of
Mathematics 19 (1966), 275-284, §3, Lemma 3(c), p. 278,
https://msp.org/pjm/1966/19-2/pjm-v19-n2-p10-s.pdf. -/
public def_wanted IsGoldmanDomain (D : Type*) [CommRing D] [IsDomain D] :
    { p : Prop // p ↔ Algebra.FiniteType D (FractionRing D) }

end WantedExt.RingTheory.GoldmanDomainWanted
