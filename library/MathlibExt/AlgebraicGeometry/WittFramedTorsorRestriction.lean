/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Functoriality
public import MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Pullback of framed torsors on Witt discs

Let `p` be prime and `k` a field of characteristic `p`. Let `B` be a complete discrete valuation
ring finite over `W(k)`, with uniformizer `π` and perfect residue field identified with `k`.
For a smooth affine finitely presented group scheme `G` over `B` with geometrically connected
fibres, every map of perfect `k`-algebras induces a restriction functor on framed Witt-disc
torsors. The functors preserve the punctured-disc trivializations and respect identities and
composition up to isomorphism.

## References

* [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
  (arXiv:1407.8519v3, Lemma 1.3, pp. 8–9)][zhu2014affinegrassmannians] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.WittDiscQuotient

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.WittFramingComparisonModels
open MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

-- The frozen signature retains the characteristic, coefficient, and geometric hypotheses;
-- restriction of the torsor and its frame uses only the maps of the two tests.
set_option linter.unusedVariables false in
/-- Restriction of framed torsors on Witt discs: let $p$ be a prime, $k$ a field of characteristic
$p$, `C` coefficient data making the domain $B$ a $π$-adically complete discrete valuation ring,
finite over $W(k)$, with uniformizer $π$ and perfect residue field identified with $k$, and $G$ an
affine, smooth, finitely presented group scheme over $B$ with geometrically connected fibres. Then
for every map of perfect $k$-algebras $R → S$ there is a restriction functor from $G$-torsors on the
Witt disc of $R$ with a trivialization on the punctured disc to those of $S$, preserving the torsor
actions and the trivializations, with isomorphisms expressing compatibility with identities and
composition (`RestrictionData`). -/
@[nolint unusedArguments]
public def framedTorsorRestrictionData
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)
    (C : CoefficientData p k B pi)
    (G : Over (Spec (.of B))) [GrpObj G] [IsAffineHom G.hom]
    [LocallyOfFinitePresentation G.hom] [Smooth G.hom] [GeometricallyConnected G.hom] :
    RestrictionData p k B pi G :=
  discData (p := p) (k := k) G pi

end WantedExt.AlgebraicGeometry.WittDiscQuotient
