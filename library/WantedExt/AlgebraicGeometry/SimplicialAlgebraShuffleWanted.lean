/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

/-!
# Wanted functoriality of the normalized shuffle algebra

Construct a functor on simplicial commutative algebras whose objects satisfy the fixed
shuffle formula and whose morphisms are the prescribed maps of normalized complexes.

## References

* [S. Eilenberg and J. A. Zilber, *On Products of Complexes*
  (§2)][eilenbergZilber1953products] (not read; unverified).
* [B. Toën and M. Vaquié, *Moduli of objects in dg-categories*
  (§2.1)][toenVaquie0503269v5] (not read; unverified).
-/

namespace WantedExt.AlgebraicGeometry.SimplicialAlgebraShuffleWanted

open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u

/-- Assemble the same normalization on every actual simplicial-algebra map. -/
def_wanted simplicial_shuffle_dg_algebra_functor (k : Type u) [CommRing k] :
  ShuffleAlgebraFunctor k

end WantedExt.AlgebraicGeometry.SimplicialAlgebraShuffleWanted
