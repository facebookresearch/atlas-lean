/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.WittFramingComparisonModels
public import MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Witt-disc torsor quotient comparison

Let `p` be prime, `k` a perfect field of characteristic `p`, and `B` a complete discrete valuation
ring finite over `W(k)` with uniformizer `π` and residue field identified with `k`. For a smooth
affine finitely presented group scheme `G` over `B` with geometrically connected fibres, the
remaining request identifies points of the fpqc quotient of the Witt loop group by its positive
loops with isomorphism classes of torsors framed on the punctured disc. It specifies the frame
of a loop class and naturality for the supplied restriction functors.

## References

* [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
  (arXiv:1407.8519v3, Lemma 1.3, pp. 8–9)][zhu2014affinegrassmannians] (not read; unverified).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.WittDiscQuotient

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.WittFramingComparisonModels

/-- The Witt vector affine Grassmannian classifies framed torsors (Zhu, Lemma 1.3): let $p$ be a
prime, $k$ a field of characteristic $p$, `C` coefficient data making the domain $B$ a $π$-adically
complete discrete valuation ring, finite over $W(k)$, with uniformizer $π$ and perfect residue field
identified with $k$, $G$ an affine, smooth, finitely presented group scheme over $B$ with
geometrically connected fibres, and `D` given restriction data. Then for every perfect $k$-algebra
$R$ there is a bijection between the $R$-points of the fpqc quotient $LG/L^+G$ and the isomorphism
classes of $G$-torsors on the Witt disc of $R$ with a trivialization on the punctured disc. It sends
the class of a loop $g ∈ LG(R)$ to the trivial torsor whose trivialization is left multiplication by
$g$, and it is natural in $R$ for the restrictions of `D` (`TorsorQuotientComparison`). -/
public def_wanted discTorsorQuotientComparison
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)
    (C : CoefficientData p k B pi)
    (G : Over (Spec (.of B))) [GrpObj G] [IsAffineHom G.hom]
    [LocallyOfFinitePresentation G.hom] [Smooth G.hom] [GeometricallyConnected G.hom]
    (D : RestrictionData p k B pi G) : TorsorQuotientComparison p k B pi G D

end WantedExt.AlgebraicGeometry.WittDiscQuotient
