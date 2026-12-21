/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Particles.StandardModel.SingletOctetColorComponents

/-! # Tests for singlet and octet color components

The generator trace pairing is exercised on and off the diagonal. The tests check scalar-line and
traceless-subspace membership, squared Hilbert–Schmidt norms and orthogonality, the trace of the
representation expansion, and tracelessness after conjugation.

Sources: D. Tong, *The Standard Model*, §3.1.4, Eq. (3.25),
https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf;
N. Brambilla, A. Pineda, J. Soto and A. Vairo, *Effective-field theories for heavy quarkonium*,
Eqs. (48) and (59), https://arxiv.org/pdf/hep-ph/0410047v2.
-/

namespace PhyslibExtTest.Particles.StandardModel.SingletOctetColorComponents

open scoped Matrix

/-- The diagonal trace pairing at the eighth generator is one half. -/
example : Matrix.trace (((1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm 7)).1) *
    (((1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm 7)).1))) =
    ((1 / 2 : ℝ) : ℂ) := by
  obtain ⟨h1, -, -, -, -⟩ := WantedExt.Physics.singlet_octet_color_components
  have h := h1 7 7
  rwa [ite_eq_left rfl] at h

/-- The off-diagonal trace pairing of the first two generators is zero. -/
example : Matrix.trace (((1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm 0)).1) *
    (((1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm 1)).1))) = 0 := by
  obtain ⟨h1, -, -, -, -⟩ := WantedExt.Physics.singlet_octet_color_components
  have h := h1 0 1
  have hne : (0 : Fin 8) ≠ 1 := by decide
  rwa [ite_eq_right hne] at h

/-- The singlet component at nonzero amplitude lies in the scalar line. -/
example : ((2 : ℂ) / (Real.sqrt 3 : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈
    Submodule.span ℂ ({1} : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  obtain ⟨-, h2, -, -, -⟩ := WantedExt.Physics.singlet_octet_color_components
  exact (h2 2 (fun _ => 1)).1

/-- The octet component at all-ones amplitudes lies in the traceless subspace. -/
example : (∑ a, ((1 : ℂ) / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • ((1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1)) ∈
    LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ) := by
  obtain ⟨-, h2, -, -, -⟩ := WantedExt.Physics.singlet_octet_color_components
  exact (h2 2 (fun _ => 1)).2

/-- The scalar line and the traceless subspace span all `3 × 3` matrices. -/
example : Submodule.span ℂ ({1} : Set (Matrix (Fin 3) (Fin 3) ℂ)) ⊔
    LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ) = ⊤ := by
  obtain ⟨-, -, h3, -, -⟩ := WantedExt.Physics.singlet_octet_color_components
  exact h3.1.sup_eq_top

/-- The two color subspaces have dimensions adding to nine. -/
example : Module.finrank ℂ ↥(Submodule.span ℂ ({1} : Set (Matrix (Fin 3) (Fin 3) ℂ))) +
    Module.finrank ℂ ↥(LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)) = 9 := by
  obtain ⟨-, -, h3, -, -⟩ := WantedExt.Physics.singlet_octet_color_components
  have r1 := h3.2.1
  have r2 := h3.2.2
  omega

/-- The squared Hilbert–Schmidt norm of the singlet at amplitude one is one. -/
example : Matrix.trace (((((1 : ℂ) / (Real.sqrt 3 : ℂ)) •
    (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ) * (((1 : ℂ) / (Real.sqrt 3 : ℂ)) • 1)) = 1 := by
  obtain ⟨-, -, -, h4, -⟩ := WantedExt.Physics.singlet_octet_color_components
  have h := (h4 1 (fun _ => 1)).1
  rw [star_one, mul_one] at h
  exact h

/-- The squared Hilbert–Schmidt norm of the octet at all-ones amplitudes is eight. -/
example : Matrix.trace ((∑ a, ((1 : ℂ) / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • ((1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1))ᴴ *
    (∑ a, ((1 : ℂ) / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • ((1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1))) = 8 := by
  obtain ⟨-, -, -, h4, -⟩ := WantedExt.Physics.singlet_octet_color_components
  have h := (h4 1 (fun _ => 1)).2.1
  simp only [star_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

/-- Singlet and octet components at nonzero amplitudes are orthogonal. -/
example : Matrix.trace (((((2 : ℂ) / (Real.sqrt 3 : ℂ)) •
    (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ) *
    (∑ a, ((1 : ℂ) / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • ((1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1))) = 0 := by
  obtain ⟨-, -, -, h4, -⟩ := WantedExt.Physics.singlet_octet_color_components
  exact (h4 2 (fun _ => 1)).2.2

/-- The theorem's representation expansion at amplitudes `S` and `O` has trace `S * √3`. -/
example (S : ℂ) (O : Fin 8 → ℂ) :
    let ρ : Representation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) (Fin 3 → ℂ) :=
      Matrix.toLinAlgEquiv'.toMonoidHom.comp (Matrix.specialUnitaryGroup (Fin 3) ℂ).subtype
    ∃ σ : Representation ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) (Fin 8 → ℂ),
      ∃ e : Representation.Equiv (ρ.tprod ρ.dual)
          ((Representation.trivial ℂ (Matrix.specialUnitaryGroup (Fin 3) ℂ) ℂ).prod σ),
        Matrix.trace ((((TensorProduct.comm ℂ (Fin 3 → ℂ) (Module.Dual ℂ (Fin 3 → ℂ))).trans
          (dualTensorHomEquiv ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).trans LinearMap.toMatrix')
          (e.symm (S, O))) = S * (Real.sqrt 3 : ℂ) := by
  intro ρ
  obtain ⟨-, h2, -, -, ⟨σ, e, hexp, -⟩⟩ := WantedExt.Physics.singlet_octet_color_components
  refine ⟨σ, e, ?_⟩
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hsq2 : (((Real.sqrt 3) ^ 2 : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by exact_mod_cast h
    push_cast at hsq2
    rw [← pow_two]
    exact hsq2
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hoct : Matrix.trace (∑ a, (O a / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • ((1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1)) = 0 := by
    have hm := (h2 S O).2
    rwa [LinearMap.mem_ker, Matrix.traceLinearMap_apply] at hm
  rw [hexp S O, Matrix.trace_add, hoct, add_zero,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
  calc (S / (Real.sqrt 3 : ℂ)) * 3
      = (S / (Real.sqrt 3 : ℂ)) * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) := by
        rw [hsq]
    _ = ((S / (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ)) * (Real.sqrt 3 : ℂ) := by
        ring
    _ = S * (Real.sqrt 3 : ℂ) := by
        rw [div_mul_cancel₀ _ hne]

/-- A conjugated octet component is traceless. -/
example (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) : ∃ N : Matrix (Fin 3) (Fin 3) ℂ,
    N ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ) ∧
    N = (U : Matrix (Fin 3) (Fin 3) ℂ) *
      (∑ a, ((1 : ℂ) / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • ((1 / 2 : ℂ) •
        (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1)) *
      ((U⁻¹ : Matrix.specialUnitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) := by
  obtain ⟨-, -, -, -, h5⟩ := WantedExt.Physics.singlet_octet_color_components
  obtain ⟨σ, e, hexp, hconj⟩ := h5
  refine ⟨(∑ a, (((σ U (fun _ => 1)) a) / (Real.sqrt (1 / 2 : ℝ) : ℂ)) • ((1 / 2 : ℂ) •
    (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1)), ?_, ?_⟩
  · obtain ⟨-, h2, -, -, -⟩ := WantedExt.Physics.singlet_octet_color_components
    exact (h2 0 (σ U (fun _ => 1))).2
  · exact hconj U (fun _ => 1)

end PhyslibExtTest.Particles.StandardModel.SingletOctetColorComponents
