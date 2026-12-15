/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Particles.StandardModel.SingletOctetColorComponents
import Mathlib.Tactic.NormNum

/-!
# Trace projections for quark–antiquark color

## i. Overview

In the matrix model of the three-color quark–antiquark pair, the scalar and traceless components
are extracted by complementary complex linear maps. The normalized representation decomposition
itself is already proved by `WantedExt.Physics.singlet_octet_color_components`.

## ii. Key results

- `colorSingletProjection` and `colorOctetProjection`: the two extraction maps.
- `colorProjection_finranks`: their ranges have complex dimensions one and eight.
- `colorProjection_orthogonal`: the ranges are orthogonal for the Hilbert–Schmidt pairing.

## iii. Table of contents

- A. Extraction maps and projection identities

## iv. References

- [N. Brambilla, A. Pineda, J. Soto and A. Vairo, *Effective-field theories for heavy quarkonium*
  (arXiv:hep-ph/0410047v2, equation (48), p. 37)][brambilla2005heavyquarkonium].
-/

@[expose] public section

namespace PhyslibExt.Particles.StandardModel

open scoped Matrix

local notation "ColorMatrix" => Matrix (Fin 3) (Fin 3) ℂ

/-! ## A. Extraction maps and projection identities -/

/-- **Singlet projection of a quark–antiquark color matrix.** Identify a three-color pair with a
complex $3\times3$ matrix $X$ by sending the pair of basis indices $(i,j)$ to $E_{ij}$. Its singlet
part is $P_1(X)=(\operatorname{tr} X/3)I_3$, the projection onto the scalar line. With the
Hilbert–Schmidt pairing, this is the component along $I_3/\sqrt 3$.

Source: [N. Brambilla, A. Pineda, J. Soto and A. Vairo,
*Effective-field theories for heavy quarkonium*
(arXiv:hep-ph/0410047v2, (48), p. 37, scalar trace term)][brambilla2005heavyquarkonium]. -/
noncomputable def colorSingletProjection : ColorMatrix →ₗ[ℂ] ColorMatrix where
  toFun X := (Matrix.trace X / 3) • 1
  map_add' X Y := by rw [Matrix.trace_add, add_div, add_smul]
  map_smul' c X := by
    simp only [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, RingHom.id_apply]

/-- **Octet projection of a quark–antiquark color matrix.** For a complex $3\times3$ color matrix
$X$, its octet part is $P_8(X)=X-(\operatorname{tr} X/3)I_3$, the traceless component. This is the
residual after removing the scalar trace term, not a second independent decomposition.

Source: [N. Brambilla, A. Pineda, J. Soto and A. Vairo,
*Effective-field theories for heavy quarkonium*
(arXiv:hep-ph/0410047v2, (48), p. 37, generator term)][brambilla2005heavyquarkonium]. -/
noncomputable def colorOctetProjection : ColorMatrix →ₗ[ℂ] ColorMatrix :=
  LinearMap.id - colorSingletProjection

lemma colorSingletProjection_apply (X : ColorMatrix) :
    colorSingletProjection X = (Matrix.trace X / 3) • 1 := rfl

lemma colorOctetProjection_apply (X : ColorMatrix) :
    colorOctetProjection X = X - colorSingletProjection X := rfl

private lemma trace_one_color : Matrix.trace (1 : ColorMatrix) = 3 := by
  rw [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]

lemma trace_colorSingletProjection (X : ColorMatrix) :
    Matrix.trace (colorSingletProjection X) = Matrix.trace X := by
  rw [colorSingletProjection_apply, Matrix.trace_smul, trace_one_color, smul_eq_mul]
  exact div_mul_cancel₀ _ (by norm_num)

lemma trace_colorOctetProjection (X : ColorMatrix) : Matrix.trace (colorOctetProjection X) = 0 := by
  rw [colorOctetProjection_apply, Matrix.trace_sub, trace_colorSingletProjection, sub_self]

lemma colorSingletProjection_idempotent :
    colorSingletProjection.comp colorSingletProjection = colorSingletProjection := by
  apply LinearMap.ext
  intro X
  change colorSingletProjection (colorSingletProjection X) = colorSingletProjection X
  rw [colorSingletProjection_apply (colorSingletProjection X), trace_colorSingletProjection]
  rfl

lemma colorOctetProjection_idempotent :
    colorOctetProjection.comp colorOctetProjection = colorOctetProjection := by
  apply LinearMap.ext
  intro X
  change colorOctetProjection (colorOctetProjection X) = colorOctetProjection X
  rw [colorOctetProjection_apply (colorOctetProjection X),
    colorSingletProjection_apply (colorOctetProjection X), trace_colorOctetProjection]
  simp

lemma colorProjection_add : colorSingletProjection + colorOctetProjection = LinearMap.id := by
  rw [colorOctetProjection, add_sub_cancel]

lemma colorSingletProjection_range :
    LinearMap.range colorSingletProjection = Submodule.span ℂ ({1} : Set ColorMatrix) := by
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨Matrix.trace Y / 3, rfl⟩
  · intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    refine ⟨c • 1, ?_⟩
    rw [colorSingletProjection_apply, Matrix.trace_smul, trace_one_color, smul_eq_mul,
      mul_div_cancel_right₀ _ (by norm_num : (3 : ℂ) ≠ 0)]

lemma colorOctetProjection_range :
    LinearMap.range colorOctetProjection = LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ) := by
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    exact LinearMap.mem_ker.mpr (trace_colorOctetProjection Y)
  · intro h
    have hX : Matrix.trace X = 0 := LinearMap.mem_ker.mp h
    refine ⟨X, ?_⟩
    simp [colorOctetProjection_apply, colorSingletProjection_apply, hX]

-- Reuse the dimensions of these exact subspaces in the existing representation decomposition.
lemma colorProjection_finranks :
    Module.finrank ℂ (LinearMap.range colorSingletProjection) = 1 ∧
      Module.finrank ℂ (LinearMap.range colorOctetProjection) = 8 := by
  rw [colorSingletProjection_range, colorOctetProjection_range]
  exact WantedExt.Physics.singlet_octet_color_components.2.2.1.2

lemma colorProjection_orthogonal (X Y : ColorMatrix) :
    Matrix.trace ((colorSingletProjection X)ᴴ * colorOctetProjection Y) = 0 := by
  rw [colorSingletProjection_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_colorOctetProjection, smul_zero]

end PhyslibExt.Particles.StandardModel
