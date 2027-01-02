/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AdicCompletion.SecondIdeal

/-!
# The canonical map to the completed ring, the zero ideal, and principal ideals
-/

open AdicCompletion

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

/- The map from `R` that generates the image ideal is the canonical one. -/
example (r : R) : algebraMap R (AdicCompletion I R) r = of I R r := rfl

/- The completion of the zero ideal is zero. -/
example [IsNoetherianRing R] : LinearMap.range (map I (⊥ : Ideal R).subtype) = ⊥ :=
  (injective_and_range_map_subtype_ideal I ⊥).2.trans Ideal.map_bot

/- For a principal ideal, the completion of `aM` is the multiple of the completion of `M` by `a`. -/
example [IsNoetherianRing R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (a : R) (x : AdicCompletion I M) :
    (∃ y, map I (Ideal.span {a} • (⊤ : Submodule R M)).subtype y = x) ↔ ∃ z, a • z = x := by
  exact (SetLike.ext_iff.mp ((injective_and_range_map_subtype_smul_top I (Ideal.span {a}) M).2.1.trans
    (Submodule.ideal_span_singleton_smul a ⊤)) x).trans
      (by simp [Submodule.mem_smul_pointwise_iff_exists])
