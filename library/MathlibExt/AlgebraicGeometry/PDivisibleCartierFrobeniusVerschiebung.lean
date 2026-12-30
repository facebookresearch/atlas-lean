/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.TowerProducts

/-!
# Cartier-normalized Frobenius and Verschiebung

For a prime `p`, a commutative ring `R` of characteristic `p`, a `p`-divisible group `G` over
`Spec R` and a chosen Cartier dual tower `DG`, the relative Frobenius `F : G ⟶ G⁽ᵖ⁾` and
Verschiebung `V : G⁽ᵖ⁾ ⟶ G` compose in either order to multiplication by `p` on the respective
tower. Under the identification of the dual of `G⁽ᵖ⁾` with the Frobenius pullback of `DG`,
the Cartier dual of `V` is the relative Frobenius of `DG`.

## References

* [P. Berthelot, L. Breen and W. Messing,
  *Théorie de Dieudonné cristalline II*][berthelot-breen-messing1982] (not read; unverified).
* [P. Scholze and J. Weinstein, *Moduli of p-divisible groups*
  (arXiv:1211.6357v2, §§3.1, 4.1)][scholze-weinstein1211-6357v2] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.PDivisibleCartierGroupMaps

open _root_.AlgebraicGeometry _root_.CategoryTheory
open MathlibExt.CartierFV MathlibExt.AlgebraicGeometry
open PDivisibleGroupSchemes PDivisibleCartierTowerModels PDivisibleCartierGroupMaps
open PDivisibleCartierFrobeniusVerschiebung PDivisibleBaseChangeModels

/-- Let $p$ be a prime, $R$ a commutative ring of characteristic $p$, $G$ a $p$-divisible group over
$\operatorname{Spec} R$ and $D_G$ a chosen Cartier dual tower of $G$. Then there are Frobenius and
Verschiebung data for $G$ normalized by Cartier duality (`CartierFrobeniusVerschiebung`): the
Frobenius twist $G^{(p)}$ with the relative Frobenius $F : G \to G^{(p)}$ and a Verschiebung
$V : G^{(p)} \to G$ with $V \circ F = p$ and $F \circ V = p$; a Cartier dual tower of $G^{(p)}$
whose levels are identified with the Frobenius base change of the levels of the dual of $G$; and the
Cartier dual maps of $F$ and $V$, the dual of $V$ being, under this identification, the relative
Frobenius of the dual of $G$. -/
public def cartierGroupFrobeniusVerschiebung
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (G : PDivisibleGroup (Spec (.of R)) p) (DG : CartierDualTower p R G) :
    CartierFrobeniusVerschiebung p R G DG := by
  let U := primeFieldBase p R
  let v := towerVerschiebung p R G
  let Q : FrobeniusVerschiebung p U G := {
    twist := baseChange G (frobBase p R)
    frobenius n := (relativeNat p U).app (G.levels.obj n)
    frobenius_source n := (Category.comp_id _).trans (relativeNat_level p U G n)
    frobenius_group n := @relativeNat_group p _ U (G.levels.obj n) (G.group n).toMonObj
    verschiebung := v.levels.app
    verschiebung_group := v.group
    frobenius_naturality n m h := (relativeNat p U).naturality (G.levels.map (homOfLE h))
    verschiebung_naturality n m h := v.levels.naturality (homOfLE h)
    first_product := firstLevel p R G
    second_product := secondLevel p R G }
  let T := dualTwist p R G DG
  exact {
    source := Q
    dualTwist := T
    dualFrobenius := cartierDualTowerMap p R G Q.twist.group (frobeniusHom p R G Q) DG T
    dualVerschiebung := dualTowerVerschiebung p R G DG
    dualTwistLevels := (baseChange DG.group (frobBase p R)).levels
    verschiebung_source := towerFrobenius_source p U DG.group }

end WantedExt.AlgebraicGeometry.PDivisibleCartierGroupMaps
