/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import MathlibExt.GroupTheory.TorsionFreeAbelianDirectSumCancellation

/-!
# The integer group ring of a torsion-free abelian group

The group ring `ℤ[P]` of a commutative group `P` is `MonoidAlgebra ℤ P`. Torsion-freeness of `P`
is the predicate `IsTorsionFreeAddGroup` of the module
`MathlibExt.GroupTheory.TorsionFreeAbelianDirectSumCancellation`, applied to `Additive P`, so that
`n • a` there is the power `a ^ n` in `P`.
-/

@[expose] public section

namespace WantedExt.GroupTheory.IntegralGroupRingTorsionFreeDomainWanted

open MathlibExt.GroupTheory.TorsionFreeAbelianDirectSumCancellationKourovka17Problem21Wanted
  (IsTorsionFreeAddGroup)

/-- **The integer group ring of a torsion-free abelian group is a domain.** Let $P$ be an abelian
group, written multiplicatively, that is torsion-free: for every natural number $n \ne 0$ and every
$a \in P$, $a^n = 1$ implies $a = 1$. No finite generation is assumed. The group ring
$\mathbb Z[P]$, of finitely supported integer coefficients on $P$ with $[g][h] = [gh]$ extended by
bilinearity, is an integral domain.

Source: S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15
(2002), 497–529, §2, the assertion before (2.9) (not read; unverified). -/
public theorem_wanted isDomain_monoidAlgebra_int {P : Type*} [CommGroup P]
    (hP : IsTorsionFreeAddGroup (Additive P)) : IsDomain (MonoidAlgebra ℤ P)

end WantedExt.GroupTheory.IntegralGroupRingTorsionFreeDomainWanted
