/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Tail

/-!
# Stabilization at the threshold
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology
open DGCyclicMixedModels DGCyclicHodgeModels DGCyclicHodgeConvergence

universe u

variable {k : Type u} [Field k] {A : DGAlgebra k} (M : HochschildMixedModel A)

example : threshold (-2) 1 (-1) = 7 := by decide

example (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) (p q b : ℤ)
    (hb : ∀ i : ℤ, b < i → IsZero (M.total.complex.homology i)) :
    IsIso (homologyMap (into H (p - threshold p q b + 1)) (p + q)) := by
  obtain ⟨_, hp, hm⟩ := threshold_spec (le_refl (threshold p q b))
  exact into_iso H _ _ hp hb hm
