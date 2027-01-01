/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ParabolicSheafCategories
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.Global

/-!
# Groupification of a Deligne–Faltings line functor

For a Deligne–Faltings structure on a sheaf of commutative monoids, the line at each chart
weight is the sheaf of homomorphisms `L_b ⟶ L_a` for its chosen fraction `a/b`. Every other
representative gives a canonically isomorphic Hom sheaf, with comparison independent of the
common refinement and compatible with products and étale pullbacks. The positive lines retain
the original sections; no section is inverted.

## References

* [N. Borne and A. Vistoli, *Parabolic sheaves on logarithmic schemes*
  (arXiv:1001.0466v2, §§4–5)][BorneVistoliParabolicV2] (not read; unverified).
-/

@[expose] public noncomputable section

open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves
open MathlibExt.AlgebraicGeometry.ParabolicSheafCategories

universe u

set_option linter.style.longLine false in
/-- Extend the actual DF line functor to actual groupification weights,
with full cartesian/unit/multiplication/section comparisons. -/
def groupifiedDeligneFaltings (X : Scheme.{u})
    (A : MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.MonoidSheaf X) (D : Structure A) : GroupifiedDF D :=
  FractionDescent.groupified D

end
