/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.Transfer.MonomialInvariants.Descent
public import MathlibExt.AlgebraicTopology.Transfer.MonomialInvariants.Prufer
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.SingleObj

/-!
# Monomial action on a classifying space of a power of the Prüfer group

Let $P=\mathbb Q_p/\mathbb Z_p$ as a discrete group. The scalars on its points are written
inversely to the left action on polynomial coordinates, since cohomology is contravariant.
-/

public noncomputable section
open CategoryTheory Opposite SimplicialOrbitTransfer
open scoped Simplicial
namespace MonomialTransfer

variable {p n d : ℕ} [hp : Fact p.Prime]
abbrev Vector (p n : ℕ) [Fact p.Prime] := Fin n → Prufer.Group p
abbrev BarGroup (p n : ℕ) [Fact p.Prime] := Multiplicative (Vector p n)
abbrev BG (p n : ℕ) [Fact p.Prime] : SSet := nerve (SingleObj (BarGroup p n))

private abbrev scalarUnit (u : rootsOfUnity d (ZMod p)) :=
  (Prufer.liftScalar p) (u.val⁻¹ : (ZMod p)ˣ).val

def onPoints (g : W p n d) : Vector p n →+ Vector p n where
  toFun v i := scalarUnit (g.left i) • v (g.right.symm i)
  map_zero' := by funext i; exact smul_zero _
  map_add' _ _ := by funext i; exact smul_add ..

private lemma points_one : onPoints (1 : W p n d) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext; intro v; funext i
  change (Prufer.liftScalar p) (1 : ZMod p) • v i = v i; rw [map_one, one_smul]

private lemma points_mul (g h : W p n d) : onPoints (g * h) = (onPoints g).comp (onPoints h) := by
  apply AddMonoidHom.ext; intro v; funext i
  let y := v (h.right.symm (g.right.symm i))
  let a := (g.left i).val
  let b := (h.left (g.right.symm i)).val
  change Prufer.liftScalar p ((a * b)⁻¹ : (ZMod p)ˣ).val • y =
    Prufer.liftScalar p (a⁻¹).val • (Prufer.liftScalar p (b⁻¹).val • y)
  rw [mul_inv_rev, Units.val_mul, map_mul, mul_comm, mul_smul]

/-- **Monomial symmetries of the finite product of Prüfer groups act on its classifying space.**
Take the nerve of the one-object category of the product of $n$ Prüfer groups. A permutation
reindexes the factors and independent inverse Teichmüller units scale them. These operations
act on the whole nerve and commute with every face and degeneracy map.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Examples 3G.5–6, printed pp. 324–325, for the finite action
on the product. The marked action on the p-adic quotient and its nerve is derived here. -/
def barAction : W p n d →* End (BG p n) where
  toFun g := .of (nerveMap (SingleObj.mapHom _ _ (onPoints g).toMultiplicative))
  map_one' := by rw [points_one]; rfl
  map_mul' g h := by rw [points_mul]; rfl

@[expose] def bar : Space (W p n d) where
  obj m := ⟨(BG p n).obj m, (((evaluation _ _).obj m).mapEnd (BG p n)).comp barAction⟩
  map u := ⟨(BG p n).map u, fun g => ((barAction g).asHom.naturality u).symm⟩
  map_id m := Action.hom_ext _ _ ((BG p n).map_id m)
  map_comp u v := Action.hom_ext _ _ ((BG p n).map_comp u v)

abbrev borelModel (p n d : ℕ) [Fact p.Prime] := borel (bar (p := p) (n := n) (d := d))

abbrev barPoint (p n : ℕ) [Fact p.Prime] := SingleObj.star (BarGroup p n)

lemma bar_edge (g : W p n d) (v : Vector p n) :
    (bar.obj (op ⦋1⦌)).ρ g (ComposableArrows.mk₁ (show barPoint p n ⟶ barPoint p n from
      Multiplicative.ofAdd v)) = ComposableArrows.mk₁
      (show barPoint p n ⟶ barPoint p n from Multiplicative.ofAdd (onPoints g v)) :=
  nerveMap_app_mk₁ ..

/-- **Restriction determines even cohomology on the monomial Borel model.** On the free
simplicial replacement of the Prüfer product, suppose linear coordinates identify cohomology in
degree $2t$ with homogeneous polynomials of degree $t$. Assume also that in these coordinates
pullback by each group element $g$ is polynomial substitution by $g^{-1}$. For $n<p$ and $d$
dividing $p-1$,
restriction from the Borel quotient identifies its degree-$2t$ classes with polynomials of weight
$t$ in the elementary-power generators. Evaluating that unique polynomial gives the restricted
class.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the polynomial coordinates
of the Borel construction. The explicit comparison from upstairs coordinates is derived here. -/
theorem borel_coordinates (t : ℕ) (div : d ∣ p - 1) (tame : n < p)
    (up : H (ZMod p) (forgetSpace (freeSpace bar)) (2 * t) ≃ₗ[ZMod p] Input p n t)
    (cov : ∀ (g : W p n d) z, (up (moved (freeSpace bar) _ (2 * t) g z)).val =
      subst g⁻¹ (up z).val) :
    ∃ e : H (ZMod p) (borelModel p n d) (2 * t) ≃ₗ[ZMod p] Output p n d t,
      ∀ z, polys (ZMod p) n d (e z).val = (up (restriction (freeSpace bar) _ _ z)).val :=
  ⟨descent _ t up cov div tame, descent_read _ t up cov div tame⟩

end MonomialTransfer
