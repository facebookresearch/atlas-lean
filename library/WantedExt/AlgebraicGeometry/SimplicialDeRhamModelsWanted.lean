/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

/-!
# Wanted actual affine graded mixed de Rham assembly

* Given a simplicial algebra `A`, assemble its simplicial forms and ordinary de Rham differential.
* Given a replacement functor `Q` and a simplicial model on `Q(A)`, assemble the affine model
  with weights and mixed differential given by shifted Moore normalization.
* Given models on `A` and `B` and an algebra map `f : A ⟶ B`, construct a map of simplicial forms
  that sends generators to their images under `f` and commutes with the de Rham differential.

## References

* [T. Pantev, B. Toën, M. Vaquié and G. Vezzosi, *Shifted Symplectic Structures*
  (arXiv:1111.3209v4, §1.1, Definitions 1.7–1.8)][ptvvShiftedSymplecticV4] (not read; unverified).
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

universe u

/-- Assemble actual simplicial forms and their ordinary de Rham maps. -/
def_wanted simplicial_deRham_model (k : Type u) [CommRing k] (A : SAlg k) :
  SimplicialDRModel A

/-- The actual simplicial de Rham map sends every displayed generator to its image. -/
def_wanted simplicial_deRham_map (k : Type u) [CommRing k] (A B : SAlg k)
    (M : SimplicialDRModel A) (N : SimplicialDRModel B) (f : A ⟶ B) :
  SimplicialDRMap M N f
