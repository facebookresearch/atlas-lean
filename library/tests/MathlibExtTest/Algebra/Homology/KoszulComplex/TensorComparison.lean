/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.KoszulComplex.TensorComparison

/-!
# Koszul comparison in degrees zero and two

Check the factor two on a coordinate pair and identify the
empty wedge with the empty tensor.
-/

open KoszulComplex Module TensorPower

variable {A D L : Type*} [CommRing A] [CommRing D] [AddCommGroup L] [Module D L]
  (p : A →+* D) (b : Basis (Fin 3) D L)

example (s : Set.powersetCard (Fin 3) 2) :
    exteriorProjection D L 2
        (tensorComparison p b 2 ((Finsupp.basisSingleOne :
          Basis (Fin 3) A (Fin 3 →₀ A)).exteriorPower 2 s)) =
      (2 : D) • b.exteriorPower 2 s := by
  rw [tensorComparison_projection]
  norm_num [Nat.factorial]

example (e : Fin 0 → Fin 3) :
    tensorComparison p b 0 (exteriorPower.ιMulti A 0 (fun i => Finsupp.single (e i) 1)) =
      PiTensorProduct.tprod D (fun i => b (e i)) := by
  rw [tensorComparison_single, exteriorPower.toTensorPower_zero_ιMulti]
