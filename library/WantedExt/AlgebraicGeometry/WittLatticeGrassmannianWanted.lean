/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.WittLatticeFamilies

/-!
# Bounded Witt-lattice projective representation request

For fixed rank `n` and bound `N`, the request is to represent the bounded Witt-lattice functor
on perfect `𝔽_p`-algebras by the perfection of a projective scheme of finite presentation.
The point bijections must be natural for the given base change of lattices.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.WittLatticeGrassmannian

open MathlibExt.AlgebraicGeometry.WittLatticeFamilies

/-- Projectivity of the Witt vector affine Grassmannian (Bhatt–Scholze, Theorem 1.1): for a prime
$p$, $n, N ∈ ℕ$ and the given base change of Witt lattices (`BaseChange`): a projective
$𝔽_p$-scheme $X$ of finite presentation with a perfection $X^{perf}$ (`PerfectionModel`), together
with bijections, natural in the perfect $𝔽_p$-algebra $R$ for that base change, between the Witt
lattices $L ⊆ W(R)[1/p]^n$ with $p^N W(R)^n ⊆ L ⊆ p^{-N} W(R)^n$ and the morphisms
$\mathrm{Spec}\,R → X^{perf}$ over $𝔽_p$ (`Representation`). -/
public def_wanted boundedPerfectProjectiveRepresentation
    (p : ℕ) [Fact p.Prime] (n N : ℕ) [B : BaseChange p n] :
    Representation p n N

end WantedExt.AlgebraicGeometry.WittLatticeGrassmannian
