/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundleModels
public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.FrameCoordinates

/-!
# The associated permutation module

For a finite constant `H`-torsor `P` over a smooth quotient over a field `k`, the permutation
action `r : H →* Equiv.Perm (Fin n)` defines a rank-`n` vector bundle on the quotient. Its
canonical frame on `P` satisfies the inverse-permutation law on every scheme-valued test.

## References

[V. Voevodsky, *Reduced power operations in motivic cohomology*
(Construction 5.3, v1)][Voevodsky2001ReducedPowerOperations] (not read; unverified).
-/

set_option autoImplicit false
noncomputable section

open _root_.CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.MotivicPermutationBundleModels
open MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
namespace MotivicPermutationDescent

variable {k H : Type} [Field k] [Group H] [Fintype H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))

/-- The permutation frame obeys the component-weighted descent identity. -/
public lemma descent : (pframe P r).IsDescent r := by
  intro T g u j s
  unfold PermutationFrame.actionSection
  exact sections_of_morphism P r g u (P.actPoint T g u) (P.actPoint_projection T g u) _ j
    (descent_morphism P r g u j) s

end MotivicPermutationDescent

end

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicPermutationBundleWanted

open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.MotivicPermutationBundleModels

/-- Construct the actual quotient module and its representation-normalized linear descent. -/
def associatedPermutationModule (k H : Type) [Field k] [Group H] [Fintype H]
    [C : ConstantGroupGeometry (k := k) (H := H)]
    (P : FreeQuotient (k := k) (H := H)) (n : ℕ)
    (r : H →* Equiv.Perm (Fin n)) : AssociatedPermutationModule P r :=
  { MotivicPermutationDescent.pframe P r with descent := MotivicPermutationDescent.descent P r }

end WantedExt.AlgebraicGeometry.MotivicPermutationBundleWanted
