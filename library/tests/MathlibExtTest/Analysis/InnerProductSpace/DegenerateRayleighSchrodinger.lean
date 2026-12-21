/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.DegenerateRayleighSchrodinger
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace WantedExt.Physics.Test

open scoped BigOperators

/-- Nonzero positive test: 2-fold degenerate `H₀ = 3 I` on `ℂ²` perturbed by Pauli-X
`V = [[0, 1], [1, 0]]`. The theorem yields symmetric `W`, monotone first-order shifts
`shift 0 = -1`, `shift 1 = 1`, and real-analytic energy branches with `energy i 0 = 3`. -/
example :
    let H₀ : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) := (3 : ℂ) • LinearMap.id
    let V : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) :=
      { toFun := fun v => WithLp.toLp 2 ![v.ofLp 1, v.ofLp 0]
        map_add' := fun u v => by
          ext i; fin_cases i <;> simp
        map_smul' := fun c v => by
          ext i; fin_cases i <;> simp }
    let S := Module.End.eigenspace H₀ (3 : ℂ)
    let W : Module.End ℂ S := S.orthogonalProjectionOnto.toLinearMap ∘ₗ V ∘ₗ S.subtype
    (∀ u v : S, inner ℂ (W u) v = inner ℂ u (W v)) ∧
    ∃ (shift : Fin 2 → ℝ) (energy : Fin 2 → ℝ → ℝ) (ε : ℝ),
      0 < ε ∧ shift 0 = -1 ∧ shift 1 = 1 ∧
      energy 0 0 = 3 ∧ energy 1 0 = 3 := by
  intro H₀ V S W
  have hH₀ : H₀.IsSymmetric := fun u v => by
    simp [H₀, inner_smul_left, inner_smul_right]
    left
    exact map_ofNat (starRingEnd ℂ) 3
  have hV : V.IsSymmetric := fun u v => by
    simp only [V, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [Module.End.mem_eigenspace_iff]
    rfl
  have hdim : Module.finrank ℂ S = 2 := by
    rw [hS_top, finrank_top, finrank_euclideanSpace_fin]
  have hE₀ : Module.End.HasEigenvalue H₀ (3 : ℂ) := by
    rw [Module.End.HasEigenvalue]
    intro hbot
    have h0 : Module.finrank ℂ S = 0 := by
      change Module.finrank ℂ (Module.End.genEigenspace H₀ (3 : ℂ) 1) = 0
      rw [hbot, finrank_bot]
    omega
  obtain ⟨hW_sym, shift, b, energy, ψ, ε, hε_pos, hmono, _, _, _, _, h0_vals, _, hdet⟩ :=
    degenerate_first_order_rayleigh_schrodinger H₀ V hH₀ hV 3 hE₀ 2 (by norm_num) hdim
  -- Compute `shift 0 = -1` and `shift 1 = 1` from the secular determinant in the standard basis.
  have hshifts : shift 0 = -1 ∧ shift 1 = 1 := by
    let e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℂ
    have he_mem : ∀ i : Fin 2, e i ∈ S := fun i => by rw [hS_top]; trivial
    let eS_fun : Fin 2 → S := fun i => ⟨e i, he_mem i⟩
    have heS_on : Orthonormal ℂ eS_fun := by
      rw [orthonormal_iff_ite]
      intro i j
      exact orthonormal_iff_ite.mp e.orthonormal i j
    have hcard : Fintype.card (Fin 2) = Module.finrank ℂ S := by
      rw [Fintype.card_fin, hdim]
    let φ0 := basisOfOrthonormalOfCardEqFinrank heS_on hcard
    have hφ0_on : Orthonormal ℂ φ0 := by
      simpa only [φ0, coe_basisOfOrthonormalOfCardEqFinrank] using heS_on
    let φ : OrthonormalBasis (Fin 2) ℂ S := φ0.toOrthonormalBasis hφ0_on
    have hφ_val : ∀ i : Fin 2, (φ i : EuclideanSpace ℂ (Fin 2)) = e i := fun i => by
      simp [φ, φ0, coe_basisOfOrthonormalOfCardEqFinrank, eS_fun]
    have hpoly : ∀ z : ℂ, z ^ 2 - 1 = ((shift 0 : ℂ) - z) * ((shift 1 : ℂ) - z) := by
      intro z
      have hd := hdet φ z
      rw [Fin.prod_univ_two] at hd
      rw [← hd]
      let M : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun a b =>
          inner ℂ (φ a : EuclideanSpace ℂ (Fin 2)) (V (φ b : EuclideanSpace ℂ (Fin 2))) -
            if a = b then z else 0
      change z ^ 2 - 1 = Matrix.det M
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply, hφ_val, e, V, LinearMap.coe_mk, AddHom.coe_mk,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [EuclideanSpace.basisFun_apply]
      ring
    have h0C : (shift 0 : ℂ) * (shift 1 : ℂ) = (-1 : ℝ) := by
      have h := hpoly 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, sub_zero,
        Complex.ofReal_neg, Complex.ofReal_one] at h ⊢
      exact h.symm
    have h0R : shift 0 * shift 1 = -1 := by exact_mod_cast h0C
    have h1C : ((shift 0 - 1 : ℝ) : ℂ) * ((shift 1 - 1 : ℝ) : ℂ) = 0 := by
      have h := hpoly 1
      simp only [one_pow, sub_self, Complex.ofReal_sub, Complex.ofReal_one] at h ⊢
      exact h.symm
    have h1R : (shift 0 - 1) * (shift 1 - 1) = 0 := by
      have : (((shift 0 - 1) * (shift 1 - 1) : ℝ) : ℂ) = (0 : ℝ) := by
        simpa [Complex.ofReal_mul] using h1C
      exact_mod_cast this
    have hle : shift 0 ≤ shift 1 := hmono (by decide : (0 : Fin 2) ≤ 1)
    rcases mul_eq_zero.mp h1R with hs0 | hs1
    · have : shift 0 = 1 := by linarith
      have : shift 1 = -1 := by nlinarith
      linarith
    · have hs1' : shift 1 = 1 := by linarith
      exact ⟨by nlinarith, hs1'⟩
  exact ⟨hW_sym, shift, energy, ε, hε_pos, hshifts.1, hshifts.2, (h0_vals 0).1, (h0_vals 1).1⟩

/-- Negative boundary test: dropping ONLY `hV : V.IsSymmetric` by taking the nilpotent Jordan block
`V = [[0, 1], [0, 0]]` with `H₀ = 0` (`E₀ = 0`, `g = 2`) breaks both `W.IsSymmetric` and the
existence of any orthonormal eigenbasis of `W`. -/
example :
    let H₀ : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) := 0
    let V : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) :=
      { toFun := fun v => WithLp.toLp 2 ![v.ofLp 1, 0]
        map_add' := fun u v => by
          ext i; fin_cases i <;> simp
        map_smul' := fun c v => by
          ext i; fin_cases i <;> simp }
    let S := Module.End.eigenspace H₀ (0 : ℂ)
    let W : Module.End ℂ S := S.orthogonalProjectionOnto.toLinearMap ∘ₗ V ∘ₗ S.subtype
    (∀ u v, inner ℂ (H₀ u) v = inner ℂ u (H₀ v)) ∧ Module.End.HasEigenvalue H₀ (0 : ℂ) ∧
    Module.finrank ℂ S = 2 ∧ ¬ (∀ u v : S, inner ℂ (W u) v = inner ℂ u (W v)) ∧
    ¬ ∃ (shift : Fin 2 → ℝ) (b : OrthonormalBasis (Fin 2) ℂ S),
        ∀ i : Fin 2, W (b i) = (shift i : ℂ) • b i := by
  intro H₀ V S W
  have hH₀ : H₀.IsSymmetric := fun _ _ => by simp [H₀]
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [Module.End.mem_eigenspace_iff]
    simp [H₀]
  have hdim : Module.finrank ℂ S = 2 := by
    rw [hS_top, finrank_top, finrank_euclideanSpace_fin]
  have hE₀ : Module.End.HasEigenvalue H₀ (0 : ℂ) := by
    rw [Module.End.HasEigenvalue]
    intro hbot
    have h0 : Module.finrank ℂ S = 0 := by
      change Module.finrank ℂ (Module.End.genEigenspace H₀ (0 : ℂ) 1) = 0
      rw [hbot, finrank_bot]
    omega
  have hW_val : ∀ u : S, (W u : EuclideanSpace ℂ (Fin 2)) = V (u : EuclideanSpace ℂ (Fin 2)) := by
    intro u
    have hmem : V (u : EuclideanSpace ℂ (Fin 2)) ∈ S := by
      rw [Module.End.mem_eigenspace_iff]; simp [H₀]
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨V (u : EuclideanSpace ℂ (Fin 2)), hmem⟩)
  let e0 : S := ⟨WithLp.toLp 2 ![1, 0], by rw [hS_top]; trivial⟩
  let e1 : S := ⟨WithLp.toLp 2 ![0, 1], by rw [hS_top]; trivial⟩
  refine ⟨hH₀, hE₀, hdim, ?_, ?_⟩
  · intro hsym
    have h := hsym e0 e1
    change inner ℂ (W e0 : EuclideanSpace ℂ (Fin 2)) (e1 : EuclideanSpace ℂ (Fin 2)) =
      inner ℂ (e0 : EuclideanSpace ℂ (Fin 2)) (W e1 : EuclideanSpace ℂ (Fin 2)) at h
    rw [hW_val e0, hW_val e1] at h
    simp only [e0, e1, V, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_zero, star_one, mul_zero, one_mul, add_zero] at h
    exact zero_ne_one h
  · rintro ⟨shift, b, hb⟩
    have hV2 : ∀ v : EuclideanSpace ℂ (Fin 2), V (V v) = 0 := fun v => by
      ext i; fin_cases i <;> simp [V]
    have hshift0 : ∀ i : Fin 2, shift i = 0 := by
      intro i
      have h1 : (W (W (b i)) : EuclideanSpace ℂ (Fin 2)) = 0 := by
        rw [hW_val, hW_val, hV2]
      have h2 : W (W (b i)) = ((shift i : ℂ) * (shift i : ℂ)) • b i := by
        rw [hb i, map_smul, hb i, smul_smul]
      rw [h2] at h1
      have hne : (b i : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
        intro h0
        have hnorm : ‖(b i : EuclideanSpace ℂ (Fin 2))‖ = 1 := b.orthonormal.1 i
        rw [h0, norm_zero] at hnorm
        norm_num at hnorm
      have hsq0 : (shift i : ℂ) * (shift i : ℂ) = 0 := (smul_eq_zero.mp h1).resolve_right hne
      exact_mod_cast mul_self_eq_zero.mp hsq0
    have hW_e1_zero : W e1 = 0 := by
      rw [← b.sum_repr' e1, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, hb i, hshift0 i, Complex.ofReal_zero, zero_smul, smul_zero]
    have hval := congrArg Subtype.val hW_e1_zero
    rw [hW_val e1] at hval
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 0) hval
    simp [e1, V] at h0

end WantedExt.Physics.Test
