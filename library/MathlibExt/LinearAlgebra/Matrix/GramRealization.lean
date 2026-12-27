/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import MathlibExt.LinearAlgebra.Matrix.GramIsometry

/-! # Rank-constrained Gram-matrix realization

For a real symmetric `m × m` matrix `G` and `d : ℕ`, `G` factors as `Pᵀ * P` for some real
`d × m` matrix `P` if and only if `G` is positive semidefinite and `rank G ≤ d`. Moreover,
any two such factors differ on the left by a real orthogonal `d × d` matrix.
-/

@[expose] public section

open Matrix Submodule

private lemma exists_factor_of_posSemidef_rank_le {m d : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hpsd : G.PosSemidef) (hrank : G.rank ≤ d) :
    ∃ P : Matrix (Fin d) (Fin m) ℝ, G = Pᵀ * P := by
  let hG := hpsd.isHermitian
  let ev : Fin m → ℝ := hG.eigenvalues
  let U : Matrix (Fin m) (Fin m) ℝ := hG.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hG.eigenvectorUnitary.property.1
  have hspec : G = U * diagonal ev * Uᵀ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hG.spectral_theorem
  have hev_nonneg : ∀ i : Fin m, 0 ≤ ev i := by
    intro i
    let v : Fin m → ℝ := U *ᵥ Pi.single i 1
    have hquad : v ⬝ᵥ (G *ᵥ v) = ev i := by
      have h1 : G *ᵥ v = U *ᵥ (diagonal ev *ᵥ ((Uᵀ * U) *ᵥ Pi.single i 1)) := by
        rw [hspec]
        simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hUtU, one_mulVec]
      have h2 : v ⬝ᵥ (U *ᵥ (diagonal ev *ᵥ Pi.single i 1)) =
          (Uᵀ *ᵥ v) ⬝ᵥ (diagonal ev *ᵥ Pi.single i 1) := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
      rw [h2]
      have h3 : Uᵀ *ᵥ v = Pi.single i 1 := by
        simp only [v, Matrix.mulVec_mulVec, hUtU, one_mulVec]
      rw [h3]
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    simpa only [star_trivial, hquad] using hnn
  have hcard : Fintype.card {i : Fin m // ev i ≠ 0} ≤ Fintype.card (Fin d) := by
    have hdiag_rank : (diagonal ev).rank = Fintype.card {i : Fin m // ev i ≠ 0} :=
      Matrix.rank_diagonal ev
    have hU_det : IsUnit U.det := by
      have h := congrArg Matrix.det hUtU
      rw [det_mul, det_transpose, det_one] at h
      exact isUnit_iff_ne_zero.mpr fun hz => by rw [hz, zero_mul] at h; exact zero_ne_one h
    have heq : G.rank = (diagonal ev).rank := by
      have h1 : (U * diagonal ev * Uᵀ).rank = (U * diagonal ev).rank := by
        rw [← Matrix.rank_transpose (U * diagonal ev * Uᵀ), Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.rank_mul_eq_right_of_isUnit_det U _ hU_det,
          Matrix.rank_transpose]
      rw [hspec, h1, Matrix.rank_mul_eq_right_of_isUnit_det U (diagonal ev) hU_det]
    rw [Fintype.card_fin, ← hdiag_rank, ← heq]
    exact hrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let B : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun r i =>
    if h : ev i ≠ 0 then if e ⟨i, h⟩ = r then Real.sqrt (ev i) else 0 else 0
  have hBB : Bᵀ * B = diagonal ev := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, B, Matrix.of_apply]
    by_cases hi : ev i ≠ 0
    · by_cases hj : ev j ≠ 0
      · simp only [dite_eq_left hi, dite_eq_left hj]
        rw [Finset.sum_eq_single (e ⟨i, hi⟩)]
        · by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, diagonal_apply_eq]
            exact Real.mul_self_sqrt (hev_nonneg i)
          · have hne : e ⟨j, hj⟩ ≠ e ⟨i, hi⟩ :=
              fun he => hij (congrArg Subtype.val (e.injective he.symm))
            simp [hne, diagonal_apply_ne _ hij]
        · intro r _ hr
          simp [Ne.symm hr]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · push Not at hj
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp [hj, diagonal_apply_ne _ hij]
    · push Not at hi
      by_cases hij : i = j
      · subst hij
        simp [hi, diagonal_apply_eq]
      · simp [hi, diagonal_apply_ne _ hij]
  refine ⟨B * Uᵀ, ?_⟩
  calc G = U * diagonal ev * Uᵀ := hspec
    _ = U * (Bᵀ * B) * Uᵀ := by rw [hBB]
    _ = (B * Uᵀ)ᵀ * (B * Uᵀ) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma exists_orthogonal_mul_of_gram_eq {m d : ℕ}
    (P₁ P₂ : Matrix (Fin d) (Fin m) ℝ) (h : P₁ᵀ * P₁ = P₂ᵀ * P₂) :
    ∃ U ∈ orthogonalGroup (Fin d) ℝ, P₂ = U * P₁ := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : Fin m → E := fun i => WithLp.toLp 2 (fun r => P₁ r i)
  let v : Fin m → E := fun i => WithLp.toLp 2 (fun r => P₂ r i)
  have hinner_lp (a b : E) : inner ℝ a b = ∑ r : Fin d, a.ofLp r * b.ofLp r := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hgram : gram ℝ u = gram ℝ v := by
    ext i j
    have hij := congrFun (congrFun h i) j
    have hgu : gram ℝ u i j = (P₁ᵀ * P₁) i j := by
      rw [gram_apply, hinner_lp, Matrix.mul_apply]
      rfl
    have hgv : gram ℝ v i j = (P₂ᵀ * P₂) i j := by
      rw [gram_apply, hinner_lp, Matrix.mul_apply]
      rfl
    rw [hgu, hgv, hij]
  obtain ⟨e, he⟩ := (Matrix.gram_eq_iff_exists_linearIsometryEquiv_span u v).mp hgram
  let S : Submodule ℝ E := span ℝ (Set.range u)
  let T : Submodule ℝ E := span ℝ (Set.range v)
  have hdim_orth : Module.finrank ℝ Sᗮ = Module.finrank ℝ Tᗮ := by
    have h1 := S.finrank_add_finrank_orthogonal
    have h2 := T.finrank_add_finrank_orthogonal
    have hST : Module.finrank ℝ S = Module.finrank ℝ T := e.toLinearEquiv.finrank_eq
    omega
  let bS := stdOrthonormalBasis ℝ Sᗮ
  let bT := stdOrthonormalBasis ℝ Tᗮ
  let eOrth : Sᗮ ≃ₗᵢ[ℝ] Tᗮ :=
    bS.equiv (bT.reindex (finCongr hdim_orth.symm)) (Equiv.refl _)
  let φ : E →ₗ[ℝ] E :=
    ((T.subtype.comp e.toLinearMap).comp S.orthogonalProjectionOnto.toLinearMap) +
      ((Tᗮ.subtype.comp eOrth.toLinearMap).comp Sᗮ.orthogonalProjectionOnto.toLinearMap)
  have hφ_iso : ∀ x : E, ‖φ x‖ = ‖x‖ := by
    intro x
    have hsplit : x = (S.orthogonalProjectionOnto x : E) + (Sᗮ.orthogonalProjectionOnto x : E) :=
      (Submodule.starProjection_add_starProjection_orthogonal x).symm
    have h1 : ‖(e (S.orthogonalProjectionOnto x) : E)‖ =
        ‖(S.orthogonalProjectionOnto x : E)‖ :=
      e.norm_map _
    have h2 : ‖(eOrth (Sᗮ.orthogonalProjectionOnto x) : E)‖ =
        ‖(Sᗮ.orthogonalProjectionOnto x : E)‖ :=
      eOrth.norm_map _
    have horth₁ : inner ℝ (e (S.orthogonalProjectionOnto x) : E)
        (eOrth (Sᗮ.orthogonalProjectionOnto x) : E) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (e _).property (eOrth _).property
    have horth₂ : inner ℝ (S.orthogonalProjectionOnto x : E)
        (Sᗮ.orthogonalProjectionOnto x : E) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (S.orthogonalProjectionOnto x).property
        (Sᗮ.orthogonalProjectionOnto x).property
    have hsq : ‖φ x‖ ^ 2 = ‖x‖ ^ 2 := by
      calc ‖φ x‖ ^ 2
          = ‖(e (S.orthogonalProjectionOnto x) : E) +
              (eOrth (Sᗮ.orthogonalProjectionOnto x) : E)‖ ^ 2 := rfl
        _ = ‖(e (S.orthogonalProjectionOnto x) : E)‖ ^ 2 +
            ‖(eOrth (Sᗮ.orthogonalProjectionOnto x) : E)‖ ^ 2 := by
              simpa only [sq] using
                norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth₁
        _ = ‖(S.orthogonalProjectionOnto x : E)‖ ^ 2 +
            ‖(Sᗮ.orthogonalProjectionOnto x : E)‖ ^ 2 := by
              rw [h1, h2]
        _ = ‖(S.orthogonalProjectionOnto x : E) +
              (Sᗮ.orthogonalProjectionOnto x : E)‖ ^ 2 := by
              simpa only [sq] using
                (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth₂).symm
        _ = ‖x‖ ^ 2 := by rw [← hsplit]
    nlinarith [norm_nonneg (φ x), norm_nonneg x]
  let φLI : E →ₗᵢ[ℝ] E := { toLinearMap := φ, norm_map' := hφ_iso }
  let φEquiv : E ≃ₗᵢ[ℝ] E :=
    LinearIsometryEquiv.ofSurjective φLI (LinearMap.injective_iff_surjective.mp φLI.injective)
  let eVec : Fin d → E := fun k => WithLp.toLp 2 (Pi.single k 1)
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r k => (φEquiv (eVec k)).ofLp r
  have hU_mem : U ∈ orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    have hinner := φEquiv.inner_map_map (eVec i) (eVec j)
    have hlhs : (Uᵀ * U) i j = inner ℝ (φEquiv (eVec i)) (φEquiv (eVec j)) := by
      rw [hinner_lp, Matrix.mul_apply]
      rfl
    have hrhs : inner ℝ (eVec i) (eVec j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
      rw [hinner_lp, Matrix.one_apply]
      change ∑ r : Fin d,
          (Pi.single i (1 : ℝ) : Fin d → ℝ) r * (Pi.single j (1 : ℝ) : Fin d → ℝ) r = _
      by_cases hij : i = j
      · subst hij
        simp [Pi.single_apply]
      · simp only [hij, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro r _
        by_cases hri : r = i
        · subst hri; simp [hij]
        · simp [Pi.single_apply, hri]
    rw [hlhs, hinner, hrhs]
  refine ⟨U, hU_mem, ?_⟩
  ext r i
  have hφ_u : φEquiv (u i) = v i := by
    have hu_mem : u i ∈ S := subset_span (Set.mem_range_self i)
    have hp1 : S.orthogonalProjectionOnto (u i) = ⟨u i, hu_mem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u i, hu_mem⟩
    have hp2 : Sᗮ.orthogonalProjectionOnto (u i) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
      exact (Submodule.orthogonal_orthogonal S).symm ▸ hu_mem
    change (e (S.orthogonalProjectionOnto (u i)) : E) +
      (eOrth (Sᗮ.orthogonalProjectionOnto (u i)) : E) = v i
    rw [hp1, hp2, map_zero, Submodule.coe_zero, add_zero]
    exact he i
  have hu_decomp : u i = ∑ k : Fin d, P₁ k i • eVec k := by
    ext s
    change P₁ s i = (∑ k : Fin d, P₁ k i • eVec k).ofLp s
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single s]
    · rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      change P₁ s i = P₁ s i * (Pi.single s (1 : ℝ) : Fin d → ℝ) s
      simp
    · intro k _ hk
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      change P₁ k i * (Pi.single k (1 : ℝ) : Fin d → ℝ) s = 0
      simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hmul : (U * P₁) r i = (φEquiv (u i)).ofLp r := by
    rw [hu_decomp, map_sum, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [hmul, hφ_u]

namespace WantedExt.LinearAlgebra.Matrix.GramRealizationWanted

/-- **Rank-constrained Gram-matrix realization.** Let `m, d ≥ 1` and let `G` be a real symmetric
`m × m` matrix. There is a real `d × m` matrix `P` with `G = Pᵀ P` if and only if `G` is
positive semidefinite and `rank G ≤ d`. Moreover, any two real `d × m` matrices `P₁` and `P₂`
with `G = P₁ᵀ P₁` and `G = P₂ᵀ P₂` satisfy `P₂ = U P₁` for some `U` in the
orthogonal group `O(d)`.

For real matrices, `Matrix.IsHermitian` says that `G` is symmetric, `Matrix.PosSemidef` says
that `G` is symmetric and `vᵀ G v ≥ 0` for every vector `v`, and
`Matrix.orthogonalGroup (Fin d) ℝ` is the group of real `d × d` matrices `U` with `Uᵀ U = 1`.
The hypotheses `_hm` and `_hd` retain the page's positive dimensions, excluding the degenerate
empty-matrix cases. The hypothesis `_hG` retains the page's symmetry convention; both positive
semidefiniteness and a factorization `G = Pᵀ P` already imply symmetry.

Source: A. B. Taylor, J. M. Hendrickx and F. Glineur, *Smooth strongly convex interpolation and
exact worst-case performance of first-order methods*, Mathematical Programming 161 (2017),
307–345, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
Section 3.2 of the accepted version (arXiv:1502.05666v6, pp. 12–13) states both directions of the
rank-constrained equivalence for the Gram matrix of the initial point and gradients of a
first-order method. The source notes that the factor is not unique but does not prove the
orthogonal equivalence of any two factors.
-/
public theorem gram_realization (m d : ℕ) (_hm : 1 ≤ m) (_hd : 1 ≤ d)
    (G : Matrix (Fin m) (Fin m) ℝ) (_hG : G.IsHermitian) :
    ((∃ P : Matrix (Fin d) (Fin m) ℝ, G = Pᵀ * P) ↔ G.PosSemidef ∧ G.rank ≤ d) ∧
      ∀ P₁ P₂ : Matrix (Fin d) (Fin m) ℝ, G = P₁ᵀ * P₁ → G = P₂ᵀ * P₂ →
        ∃ U ∈ orthogonalGroup (Fin d) ℝ, P₂ = U * P₁ := by
  refine ⟨⟨?_, ?_⟩, fun P₁ P₂ h₁ h₂ =>
    exists_orthogonal_mul_of_gram_eq P₁ P₂ (h₁.symm.trans h₂)⟩
  · rintro ⟨P, rfl⟩
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨by ext i j; simp [Matrix.mul_apply, mul_comm], fun x => ?_⟩
      have heq : star x ⬝ᵥ ((Pᵀ * P) *ᵥ x) = ∑ r : Fin d, (P *ᵥ x) r ^ 2 := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
        simp [dotProduct, sq]
      rw [heq]
      exact Finset.sum_nonneg fun r _ => sq_nonneg _
    · exact (rank_mul_le_right Pᵀ P).trans
        ((rank_le_card_height P).trans_eq (Fintype.card_fin d))
  · rintro ⟨hpsd, hrank⟩
    exact exists_factor_of_posSemidef_rank_le hpsd hrank

end WantedExt.LinearAlgebra.Matrix.GramRealizationWanted
