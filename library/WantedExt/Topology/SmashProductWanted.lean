/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Topology.Category.PointedTopCat
public import MathlibExt.Topology.Compactness.WeakHausdorffSpace
public import Mathlib.Topology.CWComplex.Abstract.Basic

@[expose] public section

open CategoryTheory
open scoped Topology TopCat

universe u

namespace MathlibExt.Topology.SmashProductWanted

/-- Based compactly generated weak Hausdorff spaces. -/
abbrev BasedSpace :=
  { X : PointedTopCat.{u} //
    CompactlyGeneratedSpace X.right ∧ WeakHausdorffSpace X.right }

/-- **Coordinate wedge of based spaces.** For based compactly generated weak Hausdorff spaces
$(X,x_0)$ and $(Y,y_0)$, the coordinate wedge is the subset of $X\times Y$ consisting of the pairs
$(x,y)$ such that $y=y_0$ or $x=x_0$. -/
def wedge (X Y : BasedSpace.{u}) : Set (X.val.right × Y.val.right) :=
  { p | p.2 = Y.val.hom PUnit.unit ∨ p.1 = X.val.hom PUnit.unit }

/-- A basepoint is a vertex when it lies in a zero-dimensional cell. -/
def IsBasedAtVertex (X : PointedTopCat.{u}) (c : TopCat.CWComplex X.right) : Prop :=
  ∃ γ : c.Cells, γ.j = 0 ∧ ∃ t : 𝔻 γ.j, γ.ι t = X.hom PUnit.unit

/-- The CW product topology is the final topology for products of characteristic maps
of closed cells, each product of disks carrying its usual product topology. -/
@[instance_reducible]
noncomputable def cwProductTopology (X Y : PointedTopCat.{u})
    (c : TopCat.CWComplex X.right) (d : TopCat.CWComplex Y.right) :
    TopologicalSpace (X.right × Y.right) :=
  ⨆ (γ : c.Cells) (δ : d.Cells),
    TopologicalSpace.coinduced
      (fun p : (𝔻 γ.j) × (𝔻 δ.j) => (γ.ι p.1, δ.ι p.2)) inferInstance

/-- For each pair of based compactly generated weak Hausdorff spaces $(X,x_0),(Y,y_0)$, the data
give a based compactly generated weak Hausdorff space $S(X,Y)$ and a surjection
$q:X\times Y\to S(X,Y)$. Write $W=X\times\{y_0\}\cup\{x_0\}\times Y$. Two pairs have the same image
exactly when they are equal or both lie in $W$. The basepoint fibre is $W$, and $S(X,Y)$ has the
quotient topology induced by $q$ from $k(X\times Y)$. For based continuous maps $f:X\to X'$ and
$g:Y\to Y'$, the data give a based continuous map taking $q(x,y)$ to $q'(f(x),g(y))$. For CW
structures on $X$ and $Y$ with both basepoints vertices, the topology of $k(X\times Y)$ is the final
topology for products of the two structures' closed-disk characteristic maps. -/
structure SmashProductData where
  /-- The pointed smash product of each pair of inputs. -/
  obj : BasedSpace.{u} → BasedSpace.{u} → PointedTopCat.{u}
  /-- The smash product is compactly generated. -/
  compactlyGenerated (X Y : BasedSpace.{u}) : CompactlyGeneratedSpace (obj X Y).right
  /-- The smash product is weak Hausdorff. -/
  weakHausdorff (X Y : BasedSpace.{u}) : WeakHausdorffSpace (obj X Y).right
  /-- The projection from the underlying product to the smash product. -/
  quotient (X Y : BasedSpace.{u}) : X.val.right × Y.val.right → (obj X Y).right
  /-- Every smash-product point is represented by a product point. -/
  surjective (X Y : BasedSpace.{u}) : Function.Surjective (quotient X Y)
  /-- Exactly the wedge is collapsed; all other equivalence classes are singletons. -/
  eq_iff (X Y : BasedSpace.{u}) (p p' : X.val.right × Y.val.right) :
    quotient X Y p = quotient X Y p' ↔
      p = p' ∨ (p ∈ wedge X Y ∧ p' ∈ wedge X Y)
  /-- The topology is the quotient of the compactly generated product topology. -/
  quotient_topology (X Y : BasedSpace.{u}) :
    (inferInstance : TopologicalSpace (obj X Y).right) =
      TopologicalSpace.coinduced (quotient X Y)
        (TopologicalSpace.compactlyGenerated.{u} (X.val.right × Y.val.right))
  /-- The collapsed wedge is precisely the basepoint's fiber. -/
  basepoint_iff (X Y : BasedSpace.{u}) (p : X.val.right × Y.val.right) :
    quotient X Y p = (obj X Y).hom PUnit.unit ↔ p ∈ wedge X Y
  /-- Two based continuous maps induce a based continuous map of smash products. -/
  map {X X' Y Y' : BasedSpace.{u}} (f : X.val ⟶ X'.val) (g : Y.val ⟶ Y'.val) :
    obj X Y ⟶ obj X' Y'
  /-- The induced map acts on representatives by the coordinatewise product. -/
  map_quotient {X X' Y Y' : BasedSpace.{u}} (f : X.val ⟶ X'.val)
      (g : Y.val ⟶ Y'.val) (p : X.val.right × Y.val.right) :
    (map f g).right (quotient X Y p) = quotient X' Y' (f.right p.1, g.right p.2)
  /-- For CW inputs based at vertices, the compactly generated product has its CW topology. -/
  cw_topology (X Y : BasedSpace.{u}) (c : TopCat.CWComplex X.val.right)
      (d : TopCat.CWComplex Y.val.right)
      (hX : IsBasedAtVertex X.val c) (hY : IsBasedAtVertex Y.val d) :
    TopologicalSpace.compactlyGenerated.{u} (X.val.right × Y.val.right) =
      cwProductTopology X.val Y.val c d

/-- The smash product of based compactly generated weak Hausdorff spaces is again a based
compactly generated weak Hausdorff space. It is
`k(X × Y) / (X × {y₀} ∪ {x₀} × Y)`, with the quotient topology and the collapsed wedge
as basepoint. Products of based continuous maps descend to based continuous maps on these
quotients. For CW complexes based at vertices, `k(X × Y)` carries the CW product topology,
specified by products of closed-cell characteristic maps.

Sources: M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13
(2000), §6.1, Definition 6.1.1 and the following smash-product formula,
https://doi.org/10.1090/S0894-0347-99-00320-3; A. Hatcher, *Algebraic Topology*,
Chapter 0, “Smash Product,” and Appendix, Theorem A.6,
https://pi.math.cornell.edu/~hatcher/AT/AT.pdf. -/
def_wanted smashProduct : SmashProductData.{u}

end MathlibExt.Topology.SmashProductWanted
