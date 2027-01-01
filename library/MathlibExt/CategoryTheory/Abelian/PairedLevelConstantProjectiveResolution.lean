/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import MathlibExt.CategoryTheory.Abelian.PairedLevelProjectiveExact

/-!
# A specified projective resolution of the paired-level constant diagram

The actual free representable complex, its augmentation, and the proved
pointwise exactness assemble into the native `ProjectiveResolution` record.
No hypothesis of projectivity, augmentation epicity, or a homology
identification is supplied by the caller.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace CategoryTheory.PairedLevelProjectiveComplex

open CategoryTheory Limits

private theorem complex_d_succ (n : ℕ) : complex.d (n + 1) n = d n :=
  ChainComplex.of_d obj d n

/-- The constant augmentation is the actual chain map to the native single complex. -/
def π : complex ⟶ (ChainComplex.single₀ (PL ⥤ AddCommGrpCat)).obj constant :=
  (ChainComplex.toSingle₀Equiv complex constant).symm
    ⟨augmentation, by
      have hd : complex.d 1 0 = d 0 := ChainComplex.of_d obj d 0
      exact Eq.trans (congrArg (fun f : obj 1 ⟶ obj 0 => f ≫ augmentation) hd)
        d_augmentation⟩

/-- Exactness of the actual consecutive maps gives positive-degree exactness. -/
theorem complex_exactAt_succ (n : ℕ) : complex.ExactAt (n + 1) := by
  apply (HomologicalComplex.exactAt_iff' complex (n + 2) (n + 1) n (by simp) (by simp)).2
  change (ShortComplex.mk (complex.d (n + 2) (n + 1)) (complex.d (n + 1) n)
    (complex.d_comp_d (n + 2) (n + 1) n)).Exact
  simp only [complex_d_succ]
  exact consecutive_exact n

/-- The actual constant augmentation is a quasi-isomorphism in every degree. -/
instance π_quasiIso : QuasiIso π := by
  constructor
  rintro (_ | n)
  · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
      (complex.shape 0 0 (by simp)) rfl rfl]
    have hπ : π.f 0 = augmentation := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
    change (ShortComplex.mk (complex.d 1 0) (π.f 0) _).Exact ∧ Epi (π.f 0)
    simp only [complex_d_succ, hπ]
    exact ⟨augmentation_exact, augmentation_epi⟩
  · exact (quasiIsoAt_iff_exactAt' π (n + 1)
      (ChainComplex.exactAt_succ_single_obj constant n)).2 (complex_exactAt_succ n)

/-- The specified native projective resolution of the actual constant diagram. -/
def resolution : ProjectiveResolution constant where
  complex := complex
  projective n := by
    change Projective (obj n)
    exact CategoryTheory.PairedLevelProjectiveComplex.projective n
  π := π
  quasiIso := π_quasiIso

end CategoryTheory.PairedLevelProjectiveComplex
