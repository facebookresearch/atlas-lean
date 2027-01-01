/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupAction.CanonicalOrbit.Weyl

/-!
# Transporter coordinates for actions with a chosen point
-/

@[expose] public noncomputable section
open CategoryTheory MulAction
universe u
namespace CanonicalOrbit

variable {G X Y : Type u} [Group G] [MulAction G X] [MulAction G Y]
variable [IsPretransitive G X] [IsPretransitive G Y]

-- Upgrade the stock orbit-stabilizer map to an isomorphism of actions.
def chart (x : X) : orbit (stabilizer G x) ≅ Action.ofMulAction G X :=
  let e : (G ⧸ stabilizer G x) ≃ X := Equiv.ofBijective (ofQuotientStabilizer G x)
    ⟨injective_ofQuotientStabilizer G x, fun y => by
      obtain ⟨g, rfl⟩ := exists_smul_eq G x y
      exact ⟨(g : G ⧸ stabilizer G x), rfl⟩⟩
  Action.mkIso e.toIso (fun g => ConcreteCategory.hom_ext _ _
    (fun t => ofQuotientStabilizer_smul G x g t))

/-- **Transporter coordinates for equivariant maps of transitive sets.** Fix points $x,y$ in
transitive left $G$-sets $X,Y$ and write $H,K$ for their stabilizers. Equivariant maps from
$X$ to $Y$ correspond bijectively to the cosets $aK$ with $a^{-1}Ha\subseteq K$. The map
marked by $aK$ takes $gx$ to $(ga)y$.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §4, printed p. 24, orbit-stabilizer description and second lemma. The coordinates
for two arbitrary marked transitive actions are derived here. -/
def transitiveMaps (x : X) (y : Y) : Arrow (stabilizer G x) (stabilizer G y) ≃
    (Action.ofMulAction G X ⟶ Action.ofMulAction G Y) :=
  decode.trans (Iso.homCongr (chart (G := G) x) (chart (G := G) y))

lemma transitive_read (x : X) (y : Y) (a g : G) (ha) :
    (transitiveMaps x y (ofRep a ha)).hom (g • x) = (g * a) • y := by
  let i := chart (G := G) x
  have e : i.inv.hom (g • x) = (g : G ⧸ stabilizer G x) :=
    ConcreteCategory.congr_hom (Action.hom_inv_hom i) (g : G ⧸ stabilizer G x)
  change (chart (G := G) y).hom.hom ((decode (ofRep a ha)).hom (i.inv.hom (g • x))) = _
  rw [e, move_read]; rfl

/-- **The equivariant automorphism group of a transitive set.** Choose a point $x$ of a
transitive left $G$-set $X$ and let $H$ be its stabilizer. Then $N_G(H)/H$ is isomorphic to
the group of all equivariant automorphisms of $X$, not just those fixing $x$. The point
selects the coordinates; the automorphism for the coset of $n$ sends $gx$ to $(gn^{-1})x$.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised online edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 3, §4, first lemma, printed p. 24, for the abstract group isomorphism. May's formula
uses right multiplication by $n$. With ordinary function composition these translations
reverse multiplication, so the isomorphism here uses $n^{-1}$ instead. -/
@[no_expose] def transitiveAut (x : X) :
    (N (stabilizer G x) ⧸ (stabilizer G x).subgroupOf (N (stabilizer G x))) ≃*
      Aut (Action.ofMulAction G X) :=
  (weylEquiv _).trans (Aut.autMulEquivOfIso (chart x))

lemma transitiveAut_read (x : X) (n : N (stabilizer G x)) (g : G) :
    (transitiveAut x (QuotientGroup.mk n)).asIso.hom.hom (g • x) = (g * n.val⁻¹) • x := by
  let i := chart (G := G) x
  have e : i.inv.hom (g • x) = (g : G ⧸ stabilizer G x) :=
    ConcreteCategory.congr_hom (Action.hom_inv_hom i) (g : G ⧸ stabilizer G x)
  change i.hom.hom (((weylEquiv _ (QuotientGroup.mk n)).asIso.hom.hom) (i.inv.hom (g • x))) = _
  rw [e, weyl_mk]; rfl

end CanonicalOrbit
