/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Intertwining
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.SpecialCases

/-!
# Singlet and octet color components of a quark–antiquark pair

The quark–antiquark color representation of `SU(3)` decomposes as `3 ⊗ conjugate 3 = 1 ⊕ 8`.

## i. Overview

At fixed external coordinates, the three-color quark–antiquark representation of `SU(3)` decomposes
as `3 ⊗ conjugate 3 = 1 ⊕ 8`, with the normalized singlet and octet components `S I₃ / √3` and
`∑ a, Oᵃ Tᵃ / √T_F` built from the Gell-Mann matrices. This module proves the trace normalization of
the generators, the membership of the components in the scalar line and the traceless subspace,
their complementarity and dimensions, the squared Hilbert–Schmidt norms and orthogonality, and the
representation equivalence with trivial singlet action and octet conjugation action.

## ii. Key results

- `WantedExt.Physics.singlet_octet_color_components`: the singlet and octet decomposition, with the
  generators' trace normalization, the components' squared norms and orthogonality, and the
  representation equivalence.

## iii. Table of contents

- A. The singlet and octet decomposition

## iv. References

- D. Tong, *The Standard Model*, §3.1.4, Eq. (3.25),
  https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf.
- N. Brambilla, A. Pineda, J. Soto and A. Vairo, *Effective-field theories for heavy quarkonium*,
  Eqs. (48) and (59), https://arxiv.org/pdf/hep-ph/0410047v2.

-/

namespace WantedExt.Physics

open scoped Matrix TensorProduct

/-! ## A. The singlet and octet decomposition -/

private noncomputable abbrev gmMat (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1

private noncomputable abbrev colorT (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) • gmMat a

private theorem trace_gmMat_mul (a b : Fin 8) :
    Matrix.trace (gmMat a * gmMat b) = if a = b then (2 : ℂ) else 0 := by
  have h := SULieAlgebra.adjointContr_gellMannMatrices
    (SULieAlgebra.GellMannIndex.equivThree.symm a)
    (SULieAlgebra.GellMannIndex.equivThree.symm b)
  have htr := SULieAlgebra.ofReal_adjointContr_tmul
    (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a))
    (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm b))
  simp only [h,
    Function.Injective.eq_iff SULieAlgebra.GellMannIndex.equivThree.symm.injective] at htr
  split_ifs at htr ⊢ with hab <;> simpa using htr.symm

private theorem part1 (a b : Fin 8) :
    Matrix.trace (colorT a * colorT b) = if a = b then ((1 / 2 : ℝ) : ℂ) else 0 := by
  have h := trace_gmMat_mul a b
  change Matrix.trace (((1 / 2 : ℂ) • gmMat a) * ((1 / 2 : ℂ) • gmMat b)) = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, h, smul_eq_mul]
  split_ifs with hab <;> push_cast <;> ring

private noncomputable def singLin : ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun S := (S / (Real.sqrt 3 : ℂ)) • 1
  map_add' S₁ S₂ := by simp only [add_div, add_smul]
  map_smul' r S := by simp only [smul_eq_mul, mul_div_assoc, mul_smul, RingHom.id_apply]

private noncomputable def octLin : (Fin 8 → ℂ) →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun O := ∑ a, (O a / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • colorT a
  map_add' O₁ O₂ := by
    simp only [Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' r O := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul, ← Finset.smul_sum,
      RingHom.id_apply]

private theorem singLin_apply (S : ℂ) : singLin S = (S / (Real.sqrt 3 : ℂ)) • 1 := rfl

private theorem octLin_apply (O : Fin 8 → ℂ) :
    octLin O = ∑ a, (O a / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • colorT a := rfl

private noncomputable abbrev Lsub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  Submodule.span ℂ ({1} : Set (Matrix (Fin 3) (Fin 3) ℂ))

private noncomputable abbrev Ksub : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)

private theorem trace_colorT (a : Fin 8) : Matrix.trace (colorT a) = 0 := by
  change Matrix.trace ((1 / 2 : ℂ) • gmMat a) = 0
  simp only [Matrix.trace_smul, SULieAlgebra.trace_val_eq_zero, smul_zero]

private theorem trace_octLin (O : Fin 8 → ℂ) : Matrix.trace (octLin O) = 0 := by
  rw [octLin_apply, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [Matrix.trace_smul, trace_colorT, smul_zero]

private theorem part2 (S : ℂ) (O : Fin 8 → ℂ) : singLin S ∈ Lsub ∧ octLin O ∈ Ksub := by
  constructor
  · rw [singLin_apply]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  · change octLin O ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply]
    exact trace_octLin O

private theorem Lsub_finrank : Module.finrank ℂ Lsub = 1 := by
  change Module.finrank ℂ ↥(Submodule.span ℂ ({1} : Set (Matrix (Fin 3) (Fin 3) ℂ))) = 1
  exact finrank_span_singleton one_ne_zero

private theorem trace_range_eq_top :
    (Matrix.traceLinearMap (Fin 3) ℂ ℂ).range = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  have h3 : Matrix.trace ((y / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = y := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
    exact div_mul_cancel₀ y (by norm_num)
  rw [← Matrix.traceLinearMap_apply (Fin 3) ℂ ℂ] at h3
  exact LinearMap.mem_range.mpr ⟨_, h3⟩

private theorem Ksub_finrank : Module.finrank ℂ Ksub = 8 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)
  have h1 : Module.finrank ℂ ↥(Matrix.traceLinearMap (Fin 3) ℂ ℂ).range = 1 := by
    rw [trace_range_eq_top]
    have htop := LinearEquiv.finrank_eq (Submodule.topEquiv :
      ↥(⊤ : Submodule ℂ ℂ) ≃ₗ[ℂ] ℂ)
    rw [Module.finrank_self] at htop
    exact htop
  have h9 : Module.finrank ℂ (Matrix (Fin 3) (Fin 3) ℂ) = 9 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  rw [h1, h9] at h
  change Module.finrank ℂ ↥(LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)) = 8
  omega

private theorem LK_isCompl : IsCompl Lsub Ksub := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxL hxK
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxL
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply] at hxK
    subst hc
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Nat.cast_ofNat] at hxK
    have hc0 : c = 0 := by
      have h3 : (3 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hxK).resolve_right h3
    rw [hc0, zero_smul]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro M
    rw [Submodule.mem_sup]
    refine ⟨((Matrix.trace M) / 3) • 1, ?_, M - ((Matrix.trace M) / 3) • 1, ?_, ?_⟩
    · exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
      have h3 : (3 : ℂ) ≠ 0 := by norm_num
      rw [div_mul_cancel₀ _ h3, sub_self]
    · abel

private theorem part3 :
    IsCompl Lsub Ksub ∧ Module.finrank ℂ Lsub = 1 ∧ Module.finrank ℂ Ksub = 8 :=
  ⟨LK_isCompl, Lsub_finrank, Ksub_finrank⟩

private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp

private theorem ofReal_half : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by
  push_cast
  ring

private theorem star_colorT (a : Fin 8) : star (colorT a) = colorT a := by
  change star ((1 / 2 : ℂ) • gmMat a) = (1 / 2 : ℂ) • gmMat a
  simp only [star_smul, SULieAlgebra.star_val_eq, star_div₀, star_one, star_ofNat]

private theorem sqrt3_sq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h2 : (((Real.sqrt 3) ^ 2 : ℝ):ℂ) = ((3:ℝ):ℂ) := by exact_mod_cast h
  push_cast at h2
  rw [← pow_two]
  exact h2

private theorem sqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

private theorem sqrtTF_sq :
    (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = 1 / 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1 / 2 by norm_num)
  have h2 : (((Real.sqrt (1 / 2)) ^ 2 : ℝ):ℂ) = ((1 / 2 : ℝ):ℂ) := by exact_mod_cast h
  push_cast at h2
  rw [← pow_two]
  exact h2

private theorem sqrtTF_ne : (Real.sqrt (1 / 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

private theorem hs_sing (S : ℂ) :
    Matrix.trace ((singLin S)ᴴ * singLin S) = star S * S := by
  have hs3 := sqrt3_sq
  change Matrix.trace ((((S / (Real.sqrt 3 : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ) *
      (((S / (Real.sqrt 3 : ℂ)) • 1))) = _
  rw [← Matrix.star_eq_conjTranspose, star_smul, star_one]
  simp only [Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
  rw [star_div₀, star_ofReal, ← mul_assoc, div_mul_div_comm, hs3,
    div_mul_cancel₀ _ (by norm_num : (3:ℂ) ≠ 0)]
  ring

private theorem star_smul_colorT (c : ℂ) (b : Fin 8) :
    star (c • colorT b) = star c • colorT b := by
  rw [star_smul, star_colorT]

private theorem trace_octTerm_mul (d c : ℂ) (b a : Fin 8) :
    Matrix.trace ((d • colorT b) * (c • colorT a)) =
      d * c * (if b = a then ((1 / 2 : ℝ) : ℂ) else 0) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, part1]
  ring

private theorem hs_oct (O : Fin 8 → ℂ) :
    Matrix.trace ((octLin O)ᴴ * octLin O) = ∑ a, star (O a) * O a := by
  have hsT := sqrtTF_sq
  change Matrix.trace ((∑ b, (O b / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • colorT b)ᴴ *
      (∑ a, (O a / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • colorT a)) = _
  simp only [← Matrix.star_eq_conjTranspose, star_sum, star_smul_colorT]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, trace_octTerm_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [ofReal_half]
  apply Finset.sum_congr rfl
  intro b _
  rw [star_div₀, star_ofReal, div_mul_div_comm, hsT]
  exact div_mul_cancel₀ _ (by norm_num)

private theorem hs_orth (S : ℂ) (O : Fin 8 → ℂ) :
    Matrix.trace ((singLin S)ᴴ * octLin O) = 0 := by
  change Matrix.trace ((((S / (Real.sqrt 3 : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ) *
      octLin O) = 0
  rw [← Matrix.star_eq_conjTranspose, star_smul, star_one]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
  rw [trace_octLin, smul_zero]

private theorem part4 (S : ℂ) (O : Fin 8 → ℂ) :
    Matrix.trace ((singLin S)ᴴ * singLin S) = star S * S ∧
    Matrix.trace ((octLin O)ᴴ * octLin O) = (∑ a, star (O a) * O a) ∧
    Matrix.trace ((singLin S)ᴴ * octLin O) = 0 :=
  ⟨hs_sing S, hs_oct O, hs_orth S O⟩

private theorem trace_colorT_octTerm (c : ℂ) (a b : Fin 8) :
    Matrix.trace (colorT a * (c • colorT b)) =
      c * (if a = b then ((1 / 2 : ℝ) : ℂ) else 0) := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, part1]

private theorem octLin_coeff (O : Fin 8 → ℂ) (a : Fin 8) :
    Matrix.trace (colorT a * octLin O) = (O a / (Real.sqrt (1 / 2 : ℝ) : ℂ)) *
      ((1 / 2 : ℝ) : ℂ) := by
  rw [octLin_apply]
  simp only [Finset.mul_sum, Matrix.trace_sum, trace_colorT_octTerm,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem octLin_inj : Function.Injective octLin := by
  intro O₁ O₂ h
  have h0 : octLin (O₁ - O₂) = 0 := by rw [map_sub, h, sub_self]
  have hTF : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_half]
    norm_num
  have hsT_ne : (Real.sqrt (1 / 2 : ℝ) : ℂ) ≠ 0 := sqrtTF_ne
  have hsub : O₁ - O₂ = 0 := by
    funext a
    have hza := octLin_coeff (O₁ - O₂) a
    rw [h0, mul_zero, Matrix.trace_zero] at hza
    have h1 : ((O₁ - O₂) a / (Real.sqrt (1 / 2 : ℝ) : ℂ)) * ((1 / 2 : ℝ) : ℂ) = 0 :=
      hza.symm
    have h2 : (O₁ - O₂) a / (Real.sqrt (1 / 2 : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp h1).resolve_right hTF
    have h3 : (O₁ - O₂) a = 0 := by
      rw [div_eq_zero_iff] at h2
      exact h2.resolve_right hsT_ne
    simpa using h3
  exact sub_eq_zero.mp hsub

private theorem octLin_le_K : octLin.range ≤ Ksub := by
  intro x hx
  obtain ⟨O, rfl⟩ := LinearMap.mem_range.mp hx
  exact (part2 0 O).2

private theorem octLin_range : octLin.range = Ksub := by
  apply Submodule.eq_of_le_of_finrank_eq octLin_le_K
  have h8 : Module.finrank ℂ ↥octLin.range = 8 := by
    have e : (Fin 8 → ℂ) ≃ₗ[ℂ] ↥octLin.range :=
      LinearEquiv.ofInjective octLin octLin_inj
    have h := LinearEquiv.finrank_eq e
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  rw [h8, Ksub_finrank]

private theorem trace_singLin (S : ℂ) :
    Matrix.trace (singLin S) = (S / (Real.sqrt 3 : ℂ)) * 3 := by
  rw [singLin_apply, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, Nat.cast_ofNat]

private noncomputable def F : ℂ × (Fin 8 → ℂ) →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  singLin.comp (LinearMap.fst ℂ ℂ (Fin 8 → ℂ)) +
    octLin.comp (LinearMap.snd ℂ ℂ (Fin 8 → ℂ))

private theorem F_apply (S : ℂ) (O : Fin 8 → ℂ) : F (S, O) = singLin S + octLin O :=
  rfl

private theorem F_inj : Function.Injective F := by
  intro p q h
  obtain ⟨S₁, O₁⟩ := p
  obtain ⟨S₂, O₂⟩ := q
  simp only [F_apply] at h
  have htr := congrArg Matrix.trace h
  simp only [Matrix.trace_add, trace_octLin, trace_singLin, add_zero] at htr
  have hS : S₁ = S₂ := by
    have hdiv : S₁ / (Real.sqrt 3 : ℂ) = S₂ / (Real.sqrt 3 : ℂ) :=
      mul_right_cancel₀ (by norm_num : (3:ℂ) ≠ 0) htr
    have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne
    have hcon := congrArg (· * (Real.sqrt 3 : ℂ)) hdiv
    rw [div_mul_cancel₀ _ hs3_ne, div_mul_cancel₀ _ hs3_ne] at hcon
    exact hcon
  subst hS
  have hO : octLin O₁ = octLin O₂ := add_left_cancel_iff.mp h
  have hOeq : O₁ = O₂ := octLin_inj hO
  subst hOeq
  rfl

private theorem F_surj : Function.Surjective F := by
  intro M
  have hM : M ∈ Lsub ⊔ Ksub := by
    have htop : Lsub ⊔ Ksub = ⊤ := LK_isCompl.sup_eq_top
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨y, hyL, z, hzK, hyz⟩ := Submodule.mem_sup.mp hM
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hyL
  have hzR : z ∈ octLin.range := by
    rw [octLin_range]
    exact hzK
  obtain ⟨O, hO⟩ := LinearMap.mem_range.mp hzR
  refine ⟨(c * (Real.sqrt 3 : ℂ), O), ?_⟩
  rw [F_apply, hO]
  have hS : singLin (c * (Real.sqrt 3 : ℂ)) = c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [singLin_apply]
    congr 1
    rw [div_eq_iff sqrt3_ne]
  rw [hS, hc, hyz]

private theorem F_bij : Function.Bijective F := ⟨F_inj, F_surj⟩

private noncomputable def Fequiv : (ℂ × (Fin 8 → ℂ)) ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  LinearEquiv.ofBijective F F_bij

private theorem Fequiv_apply (S : ℂ) (O : Fin 8 → ℂ) :
    Fequiv (S, O) = singLin S + octLin O := rfl

private noncomputable abbrev Gsub := Matrix.specialUnitaryGroup (Fin 3) ℂ

private theorem U_inv_mul (U : Gsub) :
    (((U⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) * (U : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
  U.2.1.1

private theorem U_mul_inv (U : Gsub) :
    (U : Matrix (Fin 3) (Fin 3) ℂ) * (((U⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
  U.2.1.2

private noncomputable def conjMap (U : Gsub) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun M := (U : Matrix (Fin 3) (Fin 3) ℂ) * M * ((U⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ)
  map_add' M N := by simp only [mul_add, add_mul]
  map_smul' r M := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

private theorem conjMap_apply (U : Gsub) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    conjMap U M = (U : Matrix (Fin 3) (Fin 3) ℂ) * M *
      ((U⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ) := rfl

private theorem conjMap_mem_K (U : Gsub) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hM : M ∈ Ksub) : conjMap U M ∈ Ksub := by
  change conjMap U M ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)
  rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, conjMap_apply]
  have hM0 : Matrix.trace M = 0 := by
    have hker := LinearMap.mem_ker.mp hM
    rwa [Matrix.traceLinearMap_apply] at hker
  have htrace : Matrix.trace ((U : Matrix (Fin 3) (Fin 3) ℂ) * M *
      ((U⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ)) = Matrix.trace M := by
    calc _ = Matrix.trace (((U⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ) *
          ((U : Matrix (Fin 3) (Fin 3) ℂ) * M)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((((U⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ) *
          (U : Matrix (Fin 3) (Fin 3) ℂ)) * M)) := by rw [← mul_assoc]
      _ = Matrix.trace M := by rw [U_inv_mul, Matrix.one_mul]
  rw [htrace]
  exact hM0

private noncomputable def conjLin (U : Gsub) : Ksub →ₗ[ℂ] Ksub where
  toFun x := ⟨conjMap U (x : Matrix (Fin 3) (Fin 3) ℂ), conjMap_mem_K U _ x.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private theorem conjLin_coe (U : Gsub) (x : Ksub) :
    ((conjLin U x : Ksub) : Matrix (Fin 3) (Fin 3) ℂ) =
      conjMap U (x : Matrix (Fin 3) (Fin 3) ℂ) := rfl

private theorem conjMap_one (M : Matrix (Fin 3) (Fin 3) ℂ) : conjMap 1 M = M := by
  have h1 : (((1 : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) = 1 := rfl
  have h1i : ((((1 : Gsub))⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
    change star (((1 : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) = 1
    rw [h1, star_one]
  rw [conjMap_apply, h1, h1i, Matrix.mul_one, Matrix.one_mul]

private theorem conjMap_mul (U V : Gsub) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    conjMap (U * V) M = conjMap U (conjMap V M) := by
  have hmul : (((U * V : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) =
      (U : Matrix (Fin 3) (Fin 3) ℂ) * (V : Matrix (Fin 3) (Fin 3) ℂ) := rfl
  have hinv : ((((U * V : Gsub))⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ) =
      (((V⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) *
        (((U⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) := by
    calc ((((U * V : Gsub))⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ)
        = star (((U * V : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) := rfl
      _ = star ((U : Matrix (Fin 3) (Fin 3) ℂ) * (V : Matrix (Fin 3) (Fin 3) ℂ)) := by
          rw [hmul]
      _ = star (V : Matrix (Fin 3) (Fin 3) ℂ) * star (U : Matrix (Fin 3) (Fin 3) ℂ) :=
          star_mul _ _
      _ = (((V⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) *
          (((U⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) := rfl
  simp only [conjMap_apply]
  rw [hmul, hinv]
  simp only [mul_assoc]

private theorem conjLin_one_apply (x : Ksub) : conjLin 1 x = x := by
  apply Subtype.ext
  change conjMap 1 (x : Matrix (Fin 3) (Fin 3) ℂ) = (x : Matrix (Fin 3) (Fin 3) ℂ)
  exact conjMap_one _

private theorem conjLin_mul_apply (U V : Gsub) (x : Ksub) :
    conjLin (U * V) x = conjLin U (conjLin V x) := by
  apply Subtype.ext
  change conjMap (U * V) (x : Matrix (Fin 3) (Fin 3) ℂ) =
    conjMap U (conjMap V (x : Matrix (Fin 3) (Fin 3) ℂ))
  exact conjMap_mul U V _

private theorem octLin_mem_K (O : Fin 8 → ℂ) : octLin O ∈ Ksub := (part2 0 O).2

private theorem Ek_bij :
    Function.Bijective (octLin.codRestrict Ksub octLin_mem_K) := by
  constructor
  · intro O₁ O₂ h
    have h2 := congrArg Subtype.val h
    exact octLin_inj h2
  · intro y
    have hyR : (y : Matrix (Fin 3) (Fin 3) ℂ) ∈ octLin.range := by
      rw [octLin_range]
      exact y.property
    obtain ⟨O, hO⟩ := LinearMap.mem_range.mp hyR
    exact ⟨O, Subtype.ext hO⟩

private noncomputable def Ek : (Fin 8 → ℂ) ≃ₗ[ℂ] Ksub :=
  LinearEquiv.ofBijective (octLin.codRestrict Ksub octLin_mem_K) Ek_bij

private theorem Ek_coe (O : Fin 8 → ℂ) : (Ek O : Matrix (Fin 3) (Fin 3) ℂ) = octLin O :=
  rfl

private noncomputable def sigmaRep : Representation ℂ Gsub (Fin 8 → ℂ) where
  toFun U := Ek.symm.toLinearMap.comp ((conjLin U).comp Ek.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro O
    change Ek.symm (conjLin 1 (Ek O)) = O
    rw [conjLin_one_apply, LinearEquiv.symm_apply_apply]
  map_mul' U V := by
    apply LinearMap.ext
    intro O
    change Ek.symm (conjLin (U * V) (Ek O)) =
      Ek.symm (conjLin U (Ek (Ek.symm (conjLin V (Ek O)))))
    rw [conjLin_mul_apply, LinearEquiv.apply_symm_apply]

private theorem octLin_sigma (U : Gsub) (O : Fin 8 → ℂ) :
    octLin (sigmaRep U O) = (U : Matrix (Fin 3) (Fin 3) ℂ) * octLin O *
      ((U⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h1 : Ek (sigmaRep U O) = conjLin U (Ek O) :=
    LinearEquiv.apply_symm_apply _ _
  have h2 := congrArg (Subtype.val : Ksub → Matrix (Fin 3) (Fin 3) ℂ) h1
  rw [Ek_coe, conjLin_coe, Ek_coe, conjMap_apply] at h2
  exact h2

private noncomputable abbrev rho : Representation ℂ Gsub (Fin 3 → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (Matrix.specialUnitaryGroup (Fin 3) ℂ).subtype

private noncomputable abbrev pairMat :
    ((Fin 3 → ℂ) ⊗[ℂ] Module.Dual ℂ (Fin 3 → ℂ)) ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  ((TensorProduct.comm ℂ (Fin 3 → ℂ) (Module.Dual ℂ (Fin 3 → ℂ))).trans
    (dualTensorHomEquiv ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).trans LinearMap.toMatrix'

private theorem toMatrix_rho (U : Gsub) :
    LinearMap.toMatrix' (rho U) = (U : Matrix (Fin 3) (Fin 3) ℂ) :=
  LinearMap.toMatrix'_toLin' _

private theorem pairMat_tmul (x : Fin 3 → ℂ) (ψ : Module.Dual ℂ (Fin 3 → ℂ)) :
    pairMat (x ⊗ₜ[ℂ] ψ) =
      LinearMap.toMatrix' (dualTensorHomEquiv ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) (ψ ⊗ₜ[ℂ] x)) := by
  change ((TensorProduct.comm ℂ _ _).trans _).trans _ (x ⊗ₜ[ℂ] ψ) = _
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.comm_tmul]

private theorem pairMat_conj (U : Gsub)
    (x : (Fin 3 → ℂ) ⊗[ℂ] Module.Dual ℂ (Fin 3 → ℂ)) :
    pairMat ((rho.tprod rho.dual) U x) =
      (U : Matrix (Fin 3) (Fin 3) ℂ) * pairMat x *
        (((U⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) := by
  induction x using TensorProduct.inductionOn with
  | tmul v φ =>
    have hdual : (rho.dual) U φ = φ.comp (rho (U⁻¹ : Gsub)) := by
      rw [Representation.dual_apply, Module.Dual.transpose_apply]
    have hmap : (rho.tprod rho.dual) U (v ⊗ₜ[ℂ] φ) =
        (rho U v) ⊗ₜ[ℂ] ((rho.dual) U φ) := by
      rw [Representation.tprod_apply]
      exact TensorProduct.map_tmul _ _ _ _
    have hhom : dualTensorHomEquiv ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)
          (((rho.dual) U φ) ⊗ₜ[ℂ] (rho U v)) =
        (rho U).comp ((dualTensorHomEquiv ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)
          (φ ⊗ₜ[ℂ] v)).comp (rho (U⁻¹ : Gsub))) := by
      ext w
      simp only [dualTensorHomEquiv_tmul, LinearMap.comp_apply, hdual, map_smul]
    rw [hmap, pairMat_tmul, pairMat_tmul, hhom, LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_comp, toMatrix_rho, toMatrix_rho, mul_assoc]
  | add x y hx hy =>
    have hmap : (rho.tprod rho.dual) U (x + y) =
        (rho.tprod rho.dual) U x + (rho.tprod rho.dual) U y :=
      map_add _ _ _
    rw [hmap, map_add, hx, hy, ← add_mul, ← mul_add, ← map_add]

private theorem singLin_conj (U : Gsub) (S : ℂ) :
    (U : Matrix (Fin 3) (Fin 3) ℂ) * singLin S * (((U⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) =
      singLin S := by
  have hU : (U : Matrix (Fin 3) (Fin 3) ℂ) * (((U⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
    U_mul_inv U
  rw [singLin_apply]
  calc (U : Matrix (Fin 3) (Fin 3) ℂ) * ((S / (Real.sqrt 3 : ℂ)) • 1) *
        ((U⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ)
      = (S / (Real.sqrt 3 : ℂ)) • ((U : Matrix (Fin 3) (Fin 3) ℂ) * 1 *
        ((U⁻¹ : Gsub) : Matrix (Fin 3) (Fin 3) ℂ)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (S / (Real.sqrt 3 : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [Matrix.mul_one, hU]

private theorem Fequiv_conj (U : Gsub) (S : ℂ) (O : Fin 8 → ℂ) :
    Fequiv.symm ((U : Matrix (Fin 3) (Fin 3) ℂ) * Fequiv (S, O) *
      (((U⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ)) = (S, sigmaRep U O) := by
  apply Fequiv.injective
  rw [LinearEquiv.apply_symm_apply]
  simp only [Fequiv_apply]
  rw [mul_add, add_mul, singLin_conj, ← octLin_sigma]

private noncomputable def repEquiv :
    Representation.Equiv (rho.tprod rho.dual)
      ((Representation.trivial ℂ Gsub ℂ).prod sigmaRep) :=
  Representation.Equiv.mk (pairMat.trans Fequiv.symm) (fun U => by
    apply LinearMap.ext
    intro x
    change pairMat.trans Fequiv.symm ((rho.tprod rho.dual) U x) =
      ((Representation.trivial ℂ Gsub ℂ).prod sigmaRep) U (pairMat.trans Fequiv.symm x)
    obtain ⟨S, O, hSO⟩ : ∃ S O, Fequiv.symm (pairMat x) = (S, O) := ⟨_, _, rfl⟩
    have hx : pairMat x = Fequiv (S, O) := by
      rw [← hSO, LinearEquiv.apply_symm_apply]
    have hprod : ((Representation.trivial ℂ Gsub ℂ).prod sigmaRep) U (S, O) =
        (S, sigmaRep U O) := by
      change ((Representation.trivial ℂ Gsub ℂ) U).prodMap (sigmaRep U) (S, O) = _
      rw [LinearMap.prodMap_apply, Representation.trivial_apply]
    rw [LinearEquiv.trans_apply, pairMat_conj, hx, LinearEquiv.trans_apply, hSO, hprod,
      Fequiv_conj])

private theorem part5 :
    ∃ σ : Representation ℂ Gsub (Fin 8 → ℂ),
      ∃ e : Representation.Equiv (rho.tprod rho.dual)
        ((Representation.trivial ℂ Gsub ℂ).prod σ),
        (∀ (S : ℂ) (O : Fin 8 → ℂ), pairMat (e.symm (S, O)) = singLin S + octLin O) ∧
        (∀ (U : Gsub) (O : Fin 8 → ℂ),
          octLin (σ U O) = (U : Matrix (Fin 3) (Fin 3) ℂ) * octLin O *
            (((U⁻¹ : Gsub)) : Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine ⟨sigmaRep, repEquiv, ?_, ?_⟩
  · intro S O
    have htrans : ((pairMat.trans Fequiv.symm).symm) (S, O) =
        pairMat.symm (Fequiv (S, O)) := by
      rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
    change pairMat ((pairMat.trans Fequiv.symm).symm (S, O)) = singLin S + octLin O
    rw [htrans, LinearEquiv.apply_symm_apply, Fequiv_apply]
  · intro U O
    exact octLin_sigma U O

/-- At fixed external coordinates, the three-color quark–antiquark representation of `SU(3)`
decomposes as `3 ⊗ conjugate 3 = 1 ⊕ 8`. The antiquark is represented by the complex linear dual
of the fundamental representation, which for this unitary group realizes the conjugate
representation. The canonical tensor-to-matrix map sends `v ⊗ φ` to the endomorphism
`w ↦ φ(w) v`.

Use the standard Gell-Mann matrices `λᵃ`, with `Tᵃ = λᵃ / 2` and `T_F = 1/2`. Then
`tr(Tᵃ Tᵇ) = T_F δᵃᵇ`. For complex color amplitudes `S` and `O : Fin 8 → ℂ`, the normalized
components are `S I₃ / √3` and `∑ a, Oᵃ Tᵃ / √T_F`. They lie respectively in the scalar line
and the traceless subspace, which are complementary and have complex dimensions one and eight.
Their squared Hilbert–Schmidt norms are `conj(S) S` and `∑ a, conj(Oᵃ) Oᵃ`, and the components are
orthogonal. The representation equivalence gives a unique expansion with these amplitudes;
the singlet action is trivial and the octet action is matrix conjugation on the traceless
component. The indices count color dimensions, not flavors.

Sources: D. Tong, *The Standard Model*, §3.1.4, Eq. (3.25),
https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf;
N. Brambilla, A. Pineda, J. Soto and A. Vairo, *Effective-field theories for heavy quarkonium*,
Eqs. (48) and (59), https://arxiv.org/pdf/hep-ph/0410047v2. -/
public theorem singlet_octet_color_components :
    let V := Fin 3 → ℂ
    let A := Matrix (Fin 3) (Fin 3) ℂ
    let G := Matrix.specialUnitaryGroup (Fin 3) ℂ
    let T_F : ℝ := 1 / 2
    let T : Fin 8 → A := fun a => (1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1
    let singlet : ℂ → A := fun S => (S / (Real.sqrt 3 : ℂ)) • 1
    let octet : (Fin 8 → ℂ) → A := fun O =>
      ∑ a, (O a / (Real.sqrt T_F : ℂ)) • T a
    let L := Submodule.span ℂ ({1} : Set A)
    let K := LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)
    let ρ : Representation ℂ G V :=
      Matrix.toLinAlgEquiv'.toMonoidHom.comp (Matrix.specialUnitaryGroup (Fin 3) ℂ).subtype
    let pairMatrix : (V ⊗[ℂ] Module.Dual ℂ V) ≃ₗ[ℂ] A :=
      ((TensorProduct.comm ℂ V (Module.Dual ℂ V)).trans
        (dualTensorHomEquiv ℂ V V)).trans LinearMap.toMatrix'
    (∀ a b : Fin 8, Matrix.trace (T a * T b) = if a = b then (T_F : ℂ) else 0) ∧
    (∀ (S : ℂ) (O : Fin 8 → ℂ), singlet S ∈ L ∧ octet O ∈ K) ∧
    (IsCompl L K ∧ Module.finrank ℂ L = 1 ∧ Module.finrank ℂ K = 8) ∧
    (∀ (S : ℂ) (O : Fin 8 → ℂ),
      Matrix.trace ((singlet S)ᴴ * singlet S) = star S * S ∧
      Matrix.trace ((octet O)ᴴ * octet O) = (∑ a, star (O a) * O a) ∧
      Matrix.trace ((singlet S)ᴴ * octet O) = 0) ∧
    (∃ σ : Representation ℂ G (Fin 8 → ℂ),
      ∃ e : Representation.Equiv (ρ.tprod ρ.dual) ((Representation.trivial ℂ G ℂ).prod σ),
        (∀ (S : ℂ) (O : Fin 8 → ℂ), pairMatrix (e.symm (S, O)) = singlet S + octet O) ∧
        (∀ (U : G) (O : Fin 8 → ℂ),
          octet (σ U O) = (U : A) * octet O * (↑U⁻¹ : A)))
    := by
  refine ⟨fun a b => part1 a b, fun S O => part2 S O, part3, fun S O => part4 S O,
    part5⟩

end WantedExt.Physics
