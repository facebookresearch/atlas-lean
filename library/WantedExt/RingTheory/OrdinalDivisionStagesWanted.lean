/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.SetTheory.Ordinal.Basic

public section

namespace WantedExt.RingTheory.OrdinalDivisionStagesWanted

universe u v

/-- **Ordinal division stages.** For a commutative integral domain $R$, define the sets
$S_\alpha(R)$ by transfinite recursion. For every $d \in R$, including $d = 0$, one has
$d \in S_\alpha(R)$ if and only if for every $n \in R$ with $d \nmid n$ there are a
$q \in R$ and an ordinal $\beta < \alpha$ such that $(n - qd) \in S_\beta(R)$.
Here $d \mid n$ means that $n = dz$ for some $z \in R$.
The integral-domain hypothesis is the page’s setting; the defining condition itself uses only
the ring operations.

Source: Chris J. Conidis, Pace P. Nielsen and Vandy Tombs, “Transfinitely valued Euclidean
domains have arbitrary indecomposable order type,” Communications in Algebra 47 (2019),
no. 3, 1105–1113; arXiv:1703.02631v2, §3, equation (3.1), p. 3. -/
def_wanted ordinalDivisionStages (R : Type u) [CommRing R] [_h : IsDomain R] :
    { S : Ordinal.{v} → Set R //
      ∀ (α : Ordinal.{v}) (d : R), d ∈ S α ↔
        ∀ n : R, ¬ (d ∣ n) →
          ∃ (q : R) (β : Ordinal.{v}), β < α ∧ (n - q * d) ∈ S β }

end WantedExt.RingTheory.OrdinalDivisionStagesWanted
