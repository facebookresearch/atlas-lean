/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.DieudonneFrobeniusProjectionModels
public import MathlibExt.AlgebraicGeometry.CrystallineFrobeniusNormalization

/-!
# Source-normalized native crystalline Frobenius comparison

Fix Frobenius-compatible PD stages, a $p$-divisible group over the semiperfect base $R$, and a
Cartier dual tower with Frobenius and Verschiebung maps. `crystallineFrobeniusSourceComparison`
asks for continuous and exact restriction along Frobenius reindexing on the full crystalline site,
with compatible comparisons of the structure sheaves, group sheaves and local Ext classes.

## References

* [P. Berthelot, L. Breen and W. Messing, *Théorie de Dieudonné cristalline
  II*][berthelot-breen-messing1982] (not read; unverified).
* [P. Scholze and J. Weinstein, *Moduli of p-divisible groups*
  (§§3.1 and 4.1)][scholze-weinstein-moduli-v2] (not read; unverified).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.CrystallineFrobeniusNormalization

open _root_.AlgebraicGeometry
open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open MathlibExt.RingTheory.SemiperfectCrystallinePeriodRings
open MathlibExt.AlgebraicGeometry.SemiperfectCrystallinePDStages
open MathlibExt.AlgebraicGeometry.PDivisibleGroupSchemes
open MathlibExt.AlgebraicGeometry.PDivisibleCartierTowerModels
open MathlibExt.AlgebraicGeometry.PDivisibleCartierGroupMaps
open MathlibExt.AlgebraicGeometry.PDCrystallineFrobeniusMaps
open MathlibExt.AlgebraicGeometry.CrystallineFrobeniusSourceComparison
open MathlibExt.AlgebraicGeometry.NormalizedDieudonneFrobenius
open MathlibExt.AlgebraicGeometry.DieudonneFrobeniusProjectionModels

/-- Comparison of the crystalline Dieudonné module of a $p$-divisible group with that of its
Frobenius twist: let $p$ be a prime, $R$ a semiperfect ring of characteristic $p$, $A$ the universal
PD hull of $W(R^\flat) \to R$ with its identification of residue ring with $R$, $F_0$ a PD
endomorphism of $A$ lifting the Witt vector Frobenius, and φ its completion on $A_{\mathrm{cris}}$,
with divided powers on the finite stages of $A_{\mathrm{cris}}$ compatible with φ (`PDStages`,
`Compatibility`), and let $G$ be a $p$-divisible group over $R$ with a Cartier dual tower and
Frobenius and Verschiebung maps on it (`CartierFrobeniusVerschiebung`). Then on every object of the
full PD crystalline site, restriction along Frobenius reindexing is continuous and exact, and
identifies the restricted structure sheaf with the structure sheaf and the restricted group sheaf of
the dual tower of $G$ with that of the dual tower of its Frobenius twist, compatibly with sections
and finite group points; and the Frobenius-reindexed crystalline $\mathcal{E}xt^1$ module of $G$ is
isomorphic to that of its Frobenius twist, compatibly with these identifications on every local
$\mathcal{E}xt$ class (`SourceComparison`). -/
public def_wanted crystallineFrobeniusSourceComparison
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (hR : IsSemiperfect p R) (A : UniversalEnvelope p R) (E : ResidueIdentification A)
    (P : PDStages p R A E) (F₀ : HullFrobenius (A := A)) (φ : CompletedFrobenius F₀)
    (C : Compatibility p R A E P F₀ φ) (G : PDivisibleGroup (Spec (.of R)) p)
    (D : CartierDualTower p R G) (Q : CartierFrobeniusVerschiebung p R G D) :
    SourceComparison p R A E P F₀ φ C G D Q

end WantedExt.AlgebraicGeometry.CrystallineFrobeniusNormalization
