/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.HahnSeries.Summable

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Logic.HahnTotalResidueWanted

universe u v

/-- **Total residue defines the Hahn constants.** Let $k$ be a field and $\Gamma$ an abelian group
equipped with a translation-invariant total order. Write $K = k((t^\Gamma))$ for the Hahn field of
formal sums $\sum_{q \in \Gamma} c_q t^q$ with coefficients in $k$ and well-ordered support, with
coefficientwise addition and convolution multiplication. Identify $k$ with the subfield of constant
series, and let $\mathrm{res} : K \to k$ send each series to its coefficient at exponent $0$. Then
$x \in K$ is constant if and only if $\mathrm{res}(xy) = \mathrm{res}(x)\mathrm{res}(y)$ for every
$y \in K$, where the product on the right is taken in $k$; the defining formula uses no parameters.

Source: K. Kartas, *Valued fields with a total residue map*, Journal of Mathematical Logic 24(3)
(2024), article 2450005, doi:10.1142/S0219061324500053; arXiv:2203.02374v2, Lemma 2.1.1, p. 9. -/
public theorem_wanted totalResidue_defines_constants
    {Γ : Type u} {k : Type v}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field k]
    (x : HahnSeries Γ k) :
    x ∈ (HahnSeries.C : k →+* HahnSeries Γ k).fieldRange ↔
      ∀ y : HahnSeries Γ k, (x * y).coeff 0 = x.coeff 0 * y.coeff 0

end WantedExt.Logic.HahnTotalResidueWanted
