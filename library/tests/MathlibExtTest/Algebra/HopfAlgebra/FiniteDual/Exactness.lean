/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.HopfAlgebra.FiniteDual.Exactness

/-! # The identity quotient and its augmentation fiber -/

open CategoryTheory MathlibExt

-- In the identity quotient the fiber algebra is the base ring. This specialization needs
-- neither a basis for the Hopf algebra nor a field assumption on the base.
example (R H : Type) [CommRing R] [CommRing H] [HopfAlgebra R H] [Coalgebra.IsCocomm R H]
    [Module.Finite R H] [Module.Projective R H] :
    (ConvolutionDual.map R (Bialgebra.counitBialgHom R H)).toAlgHom.toRingHom.Flat := by
  let ε := Bialgebra.counitBialgHom R H
  have hε : Function.Surjective ε := fun r =>
    ⟨algebraMap R H r, (Bialgebra.counitAlgHom R H).commutes r⟩
  exact (FiniteCartierDuality.dualFiberAndFlat (BialgHom.id R H) ε
    (IsPushout.of_id_fst (f := CommRingCat.ofHom ε.toAlgHom.toRingHom)) hε
    (fun _ => rfl) (LinearMap.id : H →ₗ[H] H) rfl).2
