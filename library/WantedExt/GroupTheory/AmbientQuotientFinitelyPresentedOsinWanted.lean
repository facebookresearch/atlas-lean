/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite presentation of the ambient quotient

Osin, proof of Theorem 2.4: let `m ≥ 2` and let `n > 2 ^ 48` be odd and composite. If `G` is a
finitely presented group, `K ≤ G` is a copy of the free Burnside group `B(m, n)`, and `N` is the
normal closure in `K` of some finite subset of `K`, then the quotient of `G` by the normal closure
in `G` of `N` is finitely presented.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

namespace MathlibExt.GroupTheory.AmbientQuotientFinitelyPresentedOsinWanted

/-!
Source: D. Osin, On the universal theory of torsion and lacunary hyperbolic groups, Groups –
Complexity – Cryptology 1 (2009), no. 2, doi:10.1515/GCC.2009.311; arXiv:0903.3978v2, proof of
Theorem 2.4 (finite presentation of the first quotient), p. 4.

Finitely presented is Mathlib's `Group.IsFinitelyPresented`; "the smallest normal subgroup of `K`
containing some finite subset" is Mathlib's `Subgroup.IsFinitelyNormallyGenerated`; a copy of
`B(m, n)` is `Nonempty (FreeBurnsideGroup m n ≃* K)`; the normal closure in `G` of `N` is the
normal closure of `N` mapped into `G` along the inclusion of `K`.
-/

-- The free Burnside group on `m` generators of exponent `n`, as in Osin's statement.
private abbrev FreeBurnsideGroup (m n : ℕ) : Type :=
  FreeGroup (Fin m) ⧸ Subgroup.normalClosure {g | ∃ x, x ^ n = g}

/-- **Finite presentation of the ambient quotient.** For every integer $m \ge 2$ and every odd
composite integer $n > 2^{48}$: if $G$ is a finitely presented group, $K \le G$ is a subgroup
isomorphic to the free Burnside group $B(m, n)$, and $N$ is the normal closure in $K$ of some
finite subset of $K$, then the quotient of $G$ by the normal closure in $G$ of $N$ is finitely
presented.

Source: D. Osin, *On the universal theory of torsion and lacunary hyperbolic groups*,
Groups – Complexity – Cryptology 1 (2009), no. 2, proof of Theorem 2.4 (finite presentation of
the first quotient), https://arxiv.org/abs/0903.3978. -/
private def ambientQuotientFinitelyPresented : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ^ 48 < n → Odd n → ¬ n.Prime →
    ∀ (G : Type) [Group G], Group.IsFinitelyPresented G →
      ∀ (K : Subgroup G), Nonempty (FreeBurnsideGroup m n ≃* K) →
        ∀ (N : Subgroup K), N.IsFinitelyNormallyGenerated →
          Group.IsFinitelyPresented (G ⧸ Subgroup.normalClosure (N.map K.subtype))

/-- **Finite presentation of the ambient quotient (Osin).** The statement above holds: for
$m \ge 2$ and odd composite $n > 2^{48}$, whenever $G$ is finitely presented and $K \le G$ is a
copy of $B(m, n)$, the quotient of $G$ by the normal closure of any finitely normally generated
subgroup $N$ of $K$ is finitely presented.

Source: D. Osin, *On the universal theory of torsion and lacunary hyperbolic groups*,
Groups – Complexity – Cryptology 1 (2009), no. 2, proof of Theorem 2.4 (finite presentation of
the first quotient), https://arxiv.org/abs/0903.3978. -/
public theorem_wanted ambientQuotientFinitelyPresented_holds : ambientQuotientFinitelyPresented

end MathlibExt.GroupTheory.AmbientQuotientFinitelyPresentedOsinWanted
