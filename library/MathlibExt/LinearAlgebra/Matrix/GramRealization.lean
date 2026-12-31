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
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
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
  have hspec : G = U * diagonal ev * Uᵀ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hG.spectral_theorem
  have hcard : Fintype.card {i : Fin m // ev i ≠ 0} ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hG.rank_eq_card_non_zero_eigs]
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
            exact Real.mul_self_sqrt (hpsd.eigenvalues_nonneg i)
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
  let T : Submodule ℝ E := span ℝ (Set.range v)
  let φLI : E →ₗᵢ[ℝ] E := (T.subtypeₗᵢ.comp e.toLinearIsometry).extend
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
    change (T.subtypeₗᵢ.comp e.toLinearIsometry).extend (u i) = v i
    have hu_mem : u i ∈ span ℝ (Set.range u) := subset_span (Set.mem_range_self i)
    simpa only [LinearIsometry.comp_apply, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype,
      LinearIsometryEquiv.coe_toLinearIsometry] using
      (T.subtypeₗᵢ.comp e.toLinearIsometry).extend_apply ⟨u i, hu_mem⟩ |>.trans (he i)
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

Source: [A. B. Taylor, J. M. Hendrickx and F. Glineur, *Smooth strongly convex interpolation and
exact worst-case performance of first-order methods*, *Mathematical Programming* 161 (2017),
307--345, arXiv:1502.05666v6, §3.2, pp. 12--13][taylor2017smooth] states both directions of the
rank-constrained PSD characterization in its original setting (the Gram matrix of the initial
point and gradients of a first-order method). The orthogonal equivalence of any two factors is
derived in this formalization; the cited passage notes that the factor is not unique but does
not prove that clause.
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
    · simpa only [conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self P
    · exact (rank_mul_le_right Pᵀ P).trans
        ((rank_le_card_height P).trans_eq (Fintype.card_fin d))
  · rintro ⟨hpsd, hrank⟩
    exact exists_factor_of_posSemidef_rank_le hpsd hrank

end WantedExt.LinearAlgebra.Matrix.GramRealizationWanted
