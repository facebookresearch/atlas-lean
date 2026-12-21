/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import MathlibExt.AlgebraicTopology.BasedCWComplex

/-!
# Reduced generalized cohomology theories

A reduced cohomology theory on based CW complexes is a family of contravariant functors
$\tilde h^q$, $q\in\mathbb Z$, from the based homotopy category to abelian groups, with natural
suspension isomorphisms $\tilde h^q(X)\cong\tilde h^{q+1}(S^1\wedge X)$, zero on the one-point
space, exact on the sequence $\tilde h^q(X/A)\to\tilde h^q(X)\to\tilde h^q(A)$ of a subcomplex
containing the basepoint, and turning wedges into products. There is no dimension axiom.

## References

* [A. Hatcher, *Algebraic Topology* (§4.E, pp. 448–449)][hatcher2022online].
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set Topology.CWComplex

universe u v

namespace BasedCWComplex

/-- **Reduced generalized cohomology theory.** A reduced cohomology theory on based CW
complexes consists of contravariant functors $\tilde h^q$, one for each integer $q$, from the
based homotopy category of based CW complexes to abelian groups, together with isomorphisms
$\sigma_X:\tilde h^q(X)\cong\tilde h^{q+1}(S^1\wedge X)$ to the reduced suspension, natural in
based maps $f:X\to Y$, such that:
* $\tilde h^q$ of the one-point space is zero;
* for each subcomplex $A$ of $X$ containing the basepoint, the sequence
  $\tilde h^q(X/A)\to\tilde h^q(X)\to\tilde h^q(A)$ induced by the quotient map
  $X\to X/A$ and the inclusion $A\to X$ is exact at $\tilde h^q(X)$;
* for each family $(X_i)_{i\in I}$, indexed by a type in the universe of the spaces, the
  homomorphism $\tilde h^q(\bigvee_i X_i)\to\prod_i\tilde h^q(X_i)$ whose components are
  induced by the summand inclusions $X_i\to\bigvee_i X_i$ is bijective.

There is no dimension axiom.

Source: [A. Hatcher, *Algebraic Topology* (§4.E, p. 448)][hatcher2022online]: functors $h^n$,
$n\in\mathbb Z$, on CW complexes with a basepoint $0$-cell and basepoint-preserving maps, with
natural isomorphisms $h^n(X)\approx h^{n+1}(\Sigma X)$, satisfying the based homotopy axiom (i),
here built into the based homotopy category, exactness (ii) and the wedge axiom (iii). Hatcher
does not list the vanishing on a point as an axiom;
[A. Hatcher, *Algebraic Topology* (§4.E, p. 449, comment (1))][hatcher2022online] derives it
from the wedge axiom. -/
structure ReducedCohomologyTheory where
  /-- The functor $\tilde h^q$ of each integer degree $q$. -/
  H : ℤ → HomotopyCategory.{u}ᵒᵖ ⥤ AddCommGrpCat.{v}
  /-- The suspension isomorphism $\tilde h^q(X)\cong\tilde h^{q+1}(S^1\wedge X)$. -/
  suspensionIso (q : ℤ) (X : BasedCWComplex.{u}) :
    (H q).obj (op (toHomotopyCategory.obj X)) ≅
      (H (q + 1)).obj (op (toHomotopyCategory.obj X.suspension))
  /-- The suspension isomorphisms are natural in based maps. -/
  suspensionIso_naturality (q : ℤ) {X Y : BasedCWComplex.{u}} (f : X ⟶ Y) :
    (H q).map (toHomotopyCategory.map f).op ≫ (suspensionIso q X).hom =
      (suspensionIso q Y).hom ≫ (H (q + 1)).map (toHomotopyCategory.map (suspensionMap f)).op
  /-- The groups of the one-point space vanish. -/
  isZero_point (q : ℤ) : IsZero ((H q).obj (op (toHomotopyCategory.obj point)))
  /-- Exactness of $\tilde h^q(X/A)\to\tilde h^q(X)\to\tilde h^q(A)$ at $\tilde h^q(X)$. -/
  exact (q : ℤ) (X : BasedCWComplex.{u}) (A : Subcomplex (univ : Set X.Carrier))
    (hA : X.basepoint ∈ A) :
    Function.Exact ((H q).map (toHomotopyCategory.map (X.quotientMap A hA)).op).hom
      ((H q).map (toHomotopyCategory.map (X.subcomplexInclusion A hA)).op).hom
  /-- The wedge axiom: the summand inclusions induce a bijection to the product. -/
  wedge_bijective (q : ℤ) {I : Type u} (X : I → BasedCWComplex.{u}) :
    Function.Bijective fun (y : (H q).obj (op (toHomotopyCategory.obj (wedge X)))) (i : I) =>
      ((H q).map (toHomotopyCategory.map (wedgeInclusion X i)).op).hom y

end BasedCWComplex
