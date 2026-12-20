/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionNaturality

/-!
# Sharp injectivity and surjectivity of scalar boundaries

The scalar snake boundary need not require a zero middle torsion object to be
monic, or a zero middle quotient object to be epic. Its exact neighboring short
complexes give the sharper criteria: the map from middle torsion to final torsion
is zero, respectively the map from the first quotient to the middle quotient is
zero. These are conditions on the original induced maps, not on whole objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  (R : ShortComplex C) (hR : R.ShortExact) (n : ℤ)

/-- The scalar boundary is monic exactly when the induced final torsion-row map is zero. -/
theorem boundary_mono_iff_torsion_map_zero :
    Mono (boundary R hR n) ↔ (torsionRow R n).g = 0 := by
  let S := snakeInput R hR n
  constructor
  · intro hm
    letI := hm
    apply (cancel_mono (boundary R hR n)).1
    exact S.L₀_g_δ.trans (Limits.zero_comp).symm
  · intro hg
    exact (S.L₁'.exact_iff_mono hg).1 S.L₁'_exact

/-- The scalar boundary is epic exactly when the induced first quotient-row map is zero. -/
theorem boundary_epi_iff_quotient_map_zero :
    Epi (boundary R hR n) ↔ (quotientRow R n).f = 0 := by
  let S := snakeInput R hR n
  constructor
  · intro he
    letI := he
    apply (cancel_epi (boundary R hR n)).1
    exact S.δ_L₃_f.trans (Limits.comp_zero).symm
  · intro hf
    exact (S.L₂'.exact_iff_epi hf).1 S.L₂'_exact

/-- Vanishing of these two actual induced maps makes the scalar boundary invertible. -/
theorem boundary_isIso_of_neighbor_maps_zero
    (hker : (torsionRow R n).g = 0) (hcoker : (quotientRow R n).f = 0) :
    IsIso (boundary R hR n) := by
  haveI := (boundary_mono_iff_torsion_map_zero R hR n).2 hker
  haveI := (boundary_epi_iff_quotient_map_zero R hR n).2 hcoker
  exact isIso_of_mono_of_epi _

/-- An invertible scalar boundary forces both neighboring actual maps to vanish. -/
theorem boundary_isIso_iff_neighbor_maps_zero :
    IsIso (boundary R hR n) ↔
      (torsionRow R n).g = 0 ∧ (quotientRow R n).f = 0 := by
  constructor
  · intro hi
    letI := hi
    exact ⟨(boundary_mono_iff_torsion_map_zero R hR n).1 inferInstance,
      (boundary_epi_iff_quotient_map_zero R hR n).1 inferInstance⟩
  · rintro ⟨hker, hcoker⟩
    exact boundary_isIso_of_neighbor_maps_zero R hR n hker hcoker

end CategoryTheory.ShortComplex.ScalarTorsion
