/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.SetTheory.Ordinal.Basic

public section

namespace WantedExt.RingTheory.OrdinalValuedEuclideanNormWanted

universe u v

/-- **Ordinal-valued Euclidean norm.** Let $R$ be a commutative integral domain. An assignment
$\varphi$ of ordinals to the nonzero elements of $R$ is a Euclidean norm exactly when, for
every $n,d\in R$ with $d\ne 0$ and no $z\in R$ satisfying $n=dz$, there is a $q\in R$
such that $\varphi(n-qd)<\varphi(d)$. In this case $n-qd\ne 0$ for every $q\in R$, so
neither side of the comparison requires a value at zero.

The integral-domain assumption restricts the input class to integral domains, as on the page;
the construction does not use it.

Source: Chris J. Conidis, Pace P. Nielsen and Vandy Tombs, “Transfinitely valued Euclidean
domains have arbitrary indecomposable order type,” Communications in Algebra 47 (2019),
no. 3, 1105–1113; locations in arXiv:1703.02631v2, §1, Definition 1.1, p. 1. -/
def_wanted isOrdinalValuedEuclideanNorm (R : Type u) [CommRing R] [_h : IsDomain R] :
    {P : ({x : R // x ≠ 0} → Ordinal.{v}) → Prop //
      ∀ φ, P φ ↔
        ∀ (n d : R) (hd : d ≠ 0), (¬ ∃ z : R, n = d * z) →
          ∃ (hr : ∀ t : R, n - t * d ≠ 0) (q : R),
            φ ⟨n - q * d, hr q⟩ < φ ⟨d, hd⟩}

end WantedExt.RingTheory.OrdinalValuedEuclideanNormWanted
