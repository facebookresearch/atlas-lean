/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Kraus
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Choi theorem for completely positive maps (finite-dimensional)

This module proves the finite-dimensional Choi theorem: a linear map
`Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` is completely positive iff its Choi
matrix is positive semidefinite. The PSD→CP direction uses
`Matrix.posSemidef_iff_eq_sum_vecMulVec` with exact unvectorization
`K r a i = v r (i,a)` so `Matrix.vec (K r) = v r` in input×output order,
and the finite Kraus API. It establishes exact Choi recovery, finite
Kraus existence, and the equivalence `choiEquivPosSemidef`.

## Tags

choi, kraus, completely positive map
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator CStarAlgebra MatrixOrder ComplexOrder

namespace CompletelyPositiveMap

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [Fintype m] [DecidableEq m] in
private def OmegaMatrix : Matrix n n (Matrix n n ℂ) :=
  fun i j => Matrix.single i j (1 : ℂ)

omit [Fintype m] [DecidableEq m] in
private def omegaVec : n × n → ℂ :=
  fun p => if p.1 = p.2 then (1 : ℂ) else 0

private noncomputable def compStarAlgEquivLocal (I J : Type*) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] :
    Matrix I I (Matrix J J ℂ) ≃⋆ₐ[ℂ] Matrix (I × J) (I × J) ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.compAlgEquiv I J ℂ ℂ) fun M =>
    (Matrix.conjTranspose_comp' (M := M)).symm

@[simp]
private theorem compStarAlgEquivLocal_apply (I J : Type*) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : Matrix I I (Matrix J J ℂ)) :
    compStarAlgEquivLocal I J M = Matrix.comp I I J J ℂ M :=
  rfl

omit [Fintype m] [DecidableEq m] in
private noncomputable def flatEquivInput :
    CStarMatrix n n (Matrix n n ℂ) ≃⋆ₐ[ℂ] Matrix (n × n) (n × n) ℂ :=
  (CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := Matrix n n ℂ)).symm.trans
    (compStarAlgEquivLocal n n)

private noncomputable def flatEquivOutput :
    CStarMatrix n n (Matrix m m ℂ) ≃⋆ₐ[ℂ] Matrix (n × m) (n × m) ℂ :=
  (CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := Matrix m m ℂ)).symm.trans
    (compStarAlgEquivLocal n m)

omit [Fintype n] [Fintype m] [DecidableEq m] in
private lemma comp_Omega_eq : Matrix.comp n n n n ℂ OmegaMatrix =
    Matrix.vecMulVec omegaVec (star omegaVec) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.comp_apply, OmegaMatrix, omegaVec, Matrix.vecMulVec, Matrix.of_apply,
    Matrix.single_apply, Pi.star_apply]
  by_cases h1 : i = a
  · by_cases h2 : j = b
    · simp [h1, h2]
    · simp [h1, h2]
  · by_cases h2 : j = b
    · simp [h1, h2]
    · simp [h1, h2]

omit [Fintype n] [Fintype m] [DecidableEq m] in
private lemma posSemidef_comp_Omega [Finite n] :
    (Matrix.comp n n n n ℂ OmegaMatrix).PosSemidef := by
  rw [comp_Omega_eq]
  exact Matrix.posSemidef_vecMulVec_self_star omegaVec

omit [Fintype n] [Fintype m] [DecidableEq m] in
private lemma nonneg_comp_Omega [Finite n] : 0 ≤ Matrix.comp n n n n ℂ OmegaMatrix :=
  (posSemidef_comp_Omega).nonneg

omit [Fintype m] [DecidableEq m] in
private lemma flatInput_Omega_eq : flatEquivInput
    (CStarMatrix.ofMatrix OmegaMatrix : CStarMatrix n n (Matrix n n ℂ)) =
    Matrix.comp n n n n ℂ OmegaMatrix :=
  rfl

omit [Fintype m] [DecidableEq m] in
private lemma OmegaCStar_nonneg :
    0 ≤ (CStarMatrix.ofMatrix OmegaMatrix : CStarMatrix n n (Matrix n n ℂ)) := by
  rw [← flatEquivInput.symm_apply_apply
    (CStarMatrix.ofMatrix OmegaMatrix : CStarMatrix n n (Matrix n n ℂ)), flatInput_Omega_eq]
  exact map_nonneg _ nonneg_comp_Omega

private lemma flatOutput_mapOmega_eq_choi
    (φ : Matrix n n ℂ →CP Matrix m m ℂ) :
    flatEquivOutput
        ((CStarMatrix.ofMatrix OmegaMatrix : CStarMatrix n n (Matrix n n ℂ)).map φ) =
      choiMatrix φ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rfl

/-- **Positivity of a complex matrix Choi matrix.** For finite index types `n`
and `m` with decidable equality and a completely positive map
`phi : Matrix n n ℂ →CP Matrix m m ℂ`, its Choi matrix, indexed by
`n × m`, is positive semidefinite. -/
theorem choiMatrix_posSemidef (φ : Matrix n n ℂ →CP Matrix m m ℂ) :
    (choiMatrix φ).PosSemidef := by
  have h_Omega : 0 ≤ (CStarMatrix.ofMatrix OmegaMatrix : CStarMatrix n n (Matrix n n ℂ)) :=
    OmegaCStar_nonneg
  have h_map : 0 ≤ (CStarMatrix.ofMatrix OmegaMatrix : CStarMatrix n n (Matrix n n ℂ)).map φ :=
    CompletelyPositiveMap.map_cstarMatrix_nonneg φ _ h_Omega
  have h_flat : 0 ≤ flatEquivOutput
      ((CStarMatrix.ofMatrix OmegaMatrix : CStarMatrix n n (Matrix n n ℂ)).map φ) :=
    map_nonneg _ h_map
  rw [flatOutput_mapOmega_eq_choi φ] at h_flat
  exact (Matrix.nonneg_iff_posSemidef.mp h_flat)

/-- **A completely positive map from a positive Choi matrix.** Let `n` and `m`
be finite index types with decidable equality. A positive semidefinite complex
matrix `J : Matrix (n × m) (n × m) ℂ` defines a completely positive map
from `Matrix n n ℂ` to `Matrix m m ℂ`. In a finite Gram decomposition
`J = ∑ r, vecMulVec (v r) (star (v r))`, its Kraus matrices are
`K r a i = v r (i, a)`, with the product index in input-output order. -/
noncomputable def ofChoiMatrix (J : Matrix (n × m) (n × m) ℂ)
    (hJ : J.PosSemidef) : Matrix n n ℂ →CP Matrix m m ℂ :=
  let k := Classical.choose ((Matrix.posSemidef_iff_eq_sum_vecMulVec (M := J)).mp hJ)
  let h_spec : ∃ v : Fin k → (n × m → ℂ),
      J = ∑ r, Matrix.vecMulVec (v r) (star (v r)) :=
    Classical.choose_spec ((Matrix.posSemidef_iff_eq_sum_vecMulVec (M := J)).mp hJ)
  let v := Classical.choose h_spec
  kraus (fun r : Fin k => (fun a i => v r (i, a) : Matrix m n ℂ))

/-- For finite index types `n` and `m` with decidable equality and a positive
semidefinite complex matrix `J : Matrix (n × m) (n × m) ℂ`, there are `k : ℕ`
and Kraus matrices `K : Fin k → Matrix m n ℂ` such that
`ofChoiMatrix J hJ = kraus K` and `J = ∑ r, vecMulVec (vec (K r)) (star (vec (K r)))`.
They are the Kraus matrices chosen in `ofChoiMatrix`. -/
private lemma ofChoiMatrix_eq_kraus (J : Matrix (n × m) (n × m) ℂ) (hJ : J.PosSemidef) :
    ∃ (k : ℕ) (K : Fin k → Matrix m n ℂ), ofChoiMatrix J hJ = kraus K ∧
      J = ∑ r, Matrix.vecMulVec (Matrix.vec (K r)) (star (Matrix.vec (K r))) := by
  let k := Classical.choose ((Matrix.posSemidef_iff_eq_sum_vecMulVec (M := J)).mp hJ)
  have h_spec : ∃ v : Fin k → (n × m → ℂ),
      J = ∑ r, Matrix.vecMulVec (v r) (star (v r)) :=
    Classical.choose_spec ((Matrix.posSemidef_iff_eq_sum_vecMulVec (M := J)).mp hJ)
  let v := Classical.choose h_spec
  let K : Fin k → Matrix m n ℂ := fun r a i => v r (i, a)
  exact ⟨k, K, rfl, Classical.choose_spec h_spec⟩

/-- **Recovery of a positive complex Choi matrix.** For finite decidable index
types `n` and `m`, a complex matrix `J` indexed by `n × m`, and a proof `hJ`
that `J` is positive semidefinite, the Choi matrix of the reconstructed map
`ofChoiMatrix J hJ : Matrix n n ℂ →CP Matrix m m ℂ` equals `J`. -/
theorem choiMatrix_ofChoiMatrix (J : Matrix (n × m) (n × m) ℂ)
    (hJ : J.PosSemidef) : choiMatrix (ofChoiMatrix J hJ) = J := by
  obtain ⟨k, K, hφ, hJ_eq⟩ := ofChoiMatrix_eq_kraus J hJ
  rw [hφ, CompletelyPositiveMap.choiMatrix_kraus, ← hJ_eq]

/-- **Recovery of a completely positive complex matrix map.** For finite
decidable index types `n` and `m` and a completely positive map
`phi : Matrix n n ℂ →CP Matrix m m ℂ`, reconstruction from its positive
semidefinite Choi matrix gives the same map `phi`. -/
theorem ofChoiMatrix_choiMatrix (φ : Matrix n n ℂ →CP Matrix m m ℂ) :
    ofChoiMatrix (choiMatrix φ) (choiMatrix_posSemidef φ) = φ := by
  have h_choi : choiMatrix
      (ofChoiMatrix (choiMatrix φ) (choiMatrix_posSemidef φ)) = choiMatrix φ :=
    choiMatrix_ofChoiMatrix (choiMatrix φ) (choiMatrix_posSemidef φ)
  have h_lin_eq : LinearMap.choiMatrix
      (ofChoiMatrix (choiMatrix φ) (choiMatrix_posSemidef φ)).toLinearMap =
      LinearMap.choiMatrix φ.toLinearMap := by
    calc
      LinearMap.choiMatrix
          (ofChoiMatrix (choiMatrix φ) (choiMatrix_posSemidef φ)).toLinearMap
          = choiMatrix (ofChoiMatrix (choiMatrix φ) (choiMatrix_posSemidef φ)) := rfl
      _ = choiMatrix φ := h_choi
      _ = LinearMap.choiMatrix φ.toLinearMap := rfl
  have h_toLinearMap :
      (ofChoiMatrix (choiMatrix φ) (choiMatrix_posSemidef φ)).toLinearMap =
        φ.toLinearMap :=
    LinearMap.choiMatrix_injective h_lin_eq
  apply DFunLike.ext
  intro X
  calc
    ofChoiMatrix (choiMatrix φ) (choiMatrix_posSemidef φ) X
        = (ofChoiMatrix (choiMatrix φ) (choiMatrix_posSemidef φ)).toLinearMap X := rfl
    _ = φ.toLinearMap X := by rw [h_toLinearMap]
    _ = φ X := rfl

/-- **Finite Kraus representation for complex matrix maps.** Let `n` and `m`
be finite index types with decidable equality. Every completely positive map
`phi : Matrix n n ℂ →CP Matrix m m ℂ` has a natural number `k` and a family
`K : Fin k → Matrix m n ℂ` such that `phi = kraus K`; thus
`phi X = ∑ r, K r * X * (K r)ᴴ` for every `X : Matrix n n ℂ`.
Empty input/output index types and `k = 0` remain permitted. -/
theorem exists_kraus (φ : Matrix n n ℂ →CP Matrix m m ℂ) :
    ∃ (k : ℕ) (K : Fin k → Matrix m n ℂ), φ = kraus K := by
  obtain ⟨k, K, hK, -⟩ := ofChoiMatrix_eq_kraus (choiMatrix φ) (choiMatrix_posSemidef φ)
  exact ⟨k, K, (ofChoiMatrix_choiMatrix φ).symm.trans hK⟩

/-- **Choi equivalence for finite complex matrix algebras.** For finite
index types `n` and `m` with decidable equality, Choi matrices give an equivalence
between completely positive maps `Matrix n n ℂ →CP Matrix m m ℂ` and positive
semidefinite complex matrices indexed by `n × m`. Its inverse reconstructs the
map with `ofChoiMatrix`. -/
noncomputable def choiEquivPosSemidef :
    (Matrix n n ℂ →CP Matrix m m ℂ) ≃
      {J : Matrix (n × m) (n × m) ℂ // J.PosSemidef} where
  toFun φ := ⟨choiMatrix φ, choiMatrix_posSemidef φ⟩
  invFun J := ofChoiMatrix J.1 J.2
  left_inv φ := ofChoiMatrix_choiMatrix φ
  right_inv := by
    intro ⟨J, hJ⟩
    apply Subtype.ext
    exact choiMatrix_ofChoiMatrix J hJ

end CompletelyPositiveMap
