/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralizedHouseholder
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectrum, determinant and norm of a generalized Householder matrix

## References

* [Grazzi et al., *Unlocking state-tracking in linear RNNs through negative eigenvalues*
  (§4.2–4.3, p. 6 and Appendix C.2, p. 23)][grazzi2025statetracking].
-/

@[expose] public section

namespace Matrix

open Polynomial Submodule WithLp
open scoped Matrix.Norms.L2Operator

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) : inner ℝ (toLp 2 a) (toLp 2 b) = a ⬝ᵥ b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ‖toLp 2 a‖ ^ 2 = a ⬝ᵥ a := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct]

private lemma generalizedHouseholder_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (k : ι → ℝ) (hk : k ≠ 0) :
    (generalizedHouseholder β k).charpoly =
      (X - C 1) ^ (Fintype.card ι - 1) * (X - C (1 - β * (k ⬝ᵥ k))) := by
  let H := generalizedHouseholder β k
  let τ := β * (k ⬝ᵥ k)
  let kLp : EuclideanSpace ℝ ι := toLp 2 k
  let L : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ kLp
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Lᗮ
  have hkLp : kLp ≠ 0 := by
    intro h
    apply hk
    ext i
    exact congrArg (fun v : EuclideanSpace ℝ ι => v.ofLp i) h
  have hnorm_pos : 0 < ‖kLp‖ := norm_pos_iff.mpr hkLp
  let u : EuclideanSpace ℝ ι := ‖kLp‖⁻¹ • kLp
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hdimL : Module.finrank ℝ L = 1 := finrank_span_singleton hkLp
  have hdimK : Module.finrank ℝ K = Fintype.card ι - 1 := by
    have hadd : Module.finrank ℝ L + Module.finrank ℝ K =
        Module.finrank ℝ (EuclideanSpace ℝ ι) :=
      L.finrank_add_finrank_orthogonal
    rw [hdimL, finrank_euclideanSpace] at hadd
    omega
  let bK := stdOrthonormalBasis ℝ K
  let v : Option (Fin (Module.finrank ℝ K)) → EuclideanSpace ℝ ι
    | none => u
    | some i => (bK i : EuclideanSpace ℝ ι)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (a | i) (b | j)
    · simp only [v, ↓reduceIte, real_inner_self_eq_norm_sq, hu_norm, one_pow]
    · simp only [v, reduceCtorEq, ↓reduceIte]
      have huL : u ∈ L := smul_mem L _ (subset_span (Set.mem_singleton kLp))
      exact inner_right_of_mem_orthogonal huL (bK j).property
    · simp only [v, reduceCtorEq, ↓reduceIte]
      have huL : u ∈ L := smul_mem L _ (subset_span (Set.mem_singleton kLp))
      exact inner_left_of_mem_orthogonal huL (bK i).property
    · change inner ℝ (bK i) (bK j) = if some i = some j then 1 else 0
      simpa [Option.some.injEq] using orthonormal_iff_ite.mp bK.orthonormal i j
  have hcard : Fintype.card (Option (Fin (Module.finrank ℝ K))) =
      Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [Fintype.card_option, Fintype.card_fin, hdimK, finrank_euclideanSpace]
    have hne : Nonempty ι := by
      by_contra hempty
      have : IsEmpty ι := not_nonempty_iff.mp hempty
      exact hk (Subsingleton.elim k 0)
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr hne
    omega
  let b := basisOfLinearIndependentOfCardEqFinrank hv_ortho.linearIndependent hcard
  have hmul_k : H *ᵥ k = (1 - τ) • k := by
    rw [generalizedHouseholder_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, τ]
    ring
  have hH_u : H.toEuclideanLin u = (1 - τ) • u := by
    have hHk : H.toEuclideanLin kLp = (1 - τ) • kLp := by
      ext i
      change (H *ᵥ k) i = ((1 - τ) • kLp).ofLp i
      rw [hmul_k]
      rfl
    change H.toEuclideanLin (‖kLp‖⁻¹ • kLp) = (1 - τ) • (‖kLp‖⁻¹ • kLp)
    rw [map_smul, hHk, smul_comm]
  have hH_bK (i : Fin (Module.finrank ℝ K)) :
      H.toEuclideanLin (bK i : EuclideanSpace ℝ ι) = (bK i : EuclideanSpace ℝ ι) := by
    have h0 : k ⬝ᵥ (bK i : EuclideanSpace ℝ ι).ofLp = 0 := by
      rw [← inner_toLp_eq_dotProduct]
      exact inner_right_of_mem_orthogonal (subset_span (Set.mem_singleton kLp)) (bK i).property
    ext j
    change (H *ᵥ (bK i : EuclideanSpace ℝ ι).ofLp) j = (bK i : EuclideanSpace ℝ ι).ofLp j
    rw [generalizedHouseholder_mulVec, h0, mul_zero, zero_smul, sub_zero]
  let d : Option (Fin (Module.finrank ℝ K)) → ℝ
    | none => 1 - τ
    | some _ => 1
  have hcard_eq : Fintype.card (Option (Fin (Module.finrank ℝ K))) = Fintype.card ι := by
    rw [hcard, finrank_euclideanSpace]
  let e : Option (Fin (Module.finrank ℝ K)) ≃ ι := Fintype.equivOfCardEq hcard_eq
  let b' := b.reindex e
  let P : Matrix ι ι ℝ := (EuclideanSpace.basisFun ι ℝ).toBasis.toMatrix b'
  have hP_unit : IsUnit P.det := by
    have hmul : P * b'.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip (EuclideanSpace.basisFun ι ℝ).toBasis b'
    have hdet := congrArg Matrix.det hmul
    rw [det_mul, det_one] at hdet
    exact isUnit_iff_ne_zero.mpr fun hz => by rw [hz, zero_mul] at hdet; exact zero_ne_one hdet
  have hHP : H * P = P * diagonal (d ∘ e.symm) := by
    ext i j
    have hbp : H.toEuclideanLin (b' j) = (d ∘ e.symm) j • b' j := by
      rw [Module.Basis.reindex_apply]
      change H.toEuclideanLin (b (e.symm j)) = d (e.symm j) • b (e.symm j)
      cases hp : e.symm j with
      | none =>
        simpa [b, v, d] using hH_u
      | some k' =>
        simpa [b, v, d] using hH_bK k'
    have hLHS : (H * P) i j = (H.toEuclideanLin (b' j)).ofLp i := by
      rw [Matrix.mul_apply]
      change ∑ k : ι, H i k * (b' j).ofLp k = (H *ᵥ (b' j).ofLp) i
      rfl
    have hRHS : (P * diagonal (d ∘ e.symm)) i j = ((d ∘ e.symm) j • b' j).ofLp i := by
      rw [Matrix.mul_diagonal]
      change (b' j).ofLp i * (d ∘ e.symm) j = (d ∘ e.symm) j * (b' j).ofLp i
      ring
    rw [hLHS, hRHS, hbp]
  have hconj : P⁻¹ * H * P = diagonal (d ∘ e.symm) := by
    rw [Matrix.mul_assoc, hHP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_unit, one_mul]
  have hcp_eq : H.charpoly = (diagonal (d ∘ e.symm)).charpoly := by
    rw [← hconj]
    calc H.charpoly = (H * (P * P⁻¹)).charpoly := by
          rw [Matrix.mul_nonsing_inv P hP_unit, mul_one]
      _ = ((H * P) * P⁻¹).charpoly := by rw [Matrix.mul_assoc]
      _ = (P⁻¹ * (H * P)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (P⁻¹ * H * P).charpoly := by rw [Matrix.mul_assoc]
  rw [hcp_eq, charpoly_diagonal]
  simp only [Function.comp_def]
  rw [show ∏ i : ι, (X - C (d (e.symm i))) = ∏ o, (X - C (d o)) from
    Equiv.prod_comp e.symm (fun o => X - C (d o))]
  rw [Fintype.prod_option]
  simp only [d, τ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdimK, mul_comm]

/-- **Spectrum, determinant and norm of a generalized Householder matrix.** Let `H = I - βkkᵀ`
over `ℝ`, where `k ≠ 0`, and let `τ = β (kᵀk)`. Then `Hk = (1 − τ)k`, the orthogonal
complement of `k` is fixed, and `det H = 1 − τ`. The characteristic polynomial is
`(X − 1)^(d − 1) (X − (1 − τ))` in dimension `d`. For `d ≥ 2` its real spectrum is
`{1, 1 − τ}`. For `β ≠ 0` the eigenspaces at `1` and `1 − τ` are respectively the
orthogonal complement and the span of `k`; for `β = 0`, `H = I`.

For all `x`, the squared Euclidean norm changes by subtracting
`β (2 − τ) (kᵀx)²`; the induced Euclidean operator norm is at most one exactly for
`τ ∈ [0, 2]`.
At `τ = 1` the operator is orthogonal projection onto the complement and at `τ = 2` it is
reflection across it. For a unit normal, `τ = β`.

Source: [Grazzi et al., *Unlocking state-tracking in linear RNNs through negative eigenvalues*
(§4.2–4.3, Eqs. (2)–(3), Prop. 1(1), p. 6; App. C.2, p. 23)][grazzi2025statetracking].
The paper uses unit normals and gives the square expansion on a unit
input; it does not state the determinant, the characteristic polynomial, or the single-factor
norm converse. -/
public theorem generalizedHouseholder_spectrum_det_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (k : ι → ℝ) (hk : k ≠ 0) :
    let H := generalizedHouseholder β k
    let τ := β * (k ⬝ᵥ k)
    let K : Submodule ℝ (EuclideanSpace ℝ ι) := (ℝ ∙ toLp 2 k)ᗮ
    H *ᵥ k = (1 - τ) • k ∧
    (∀ x ∈ K, H.toEuclideanLin x = x) ∧
    H.det = 1 - τ ∧
    H.charpoly = (X - C 1) ^ (Fintype.card ι - 1) * (X - C (1 - τ)) ∧
    (2 ≤ Fintype.card ι → spectrum ℝ H = {1, 1 - τ}) ∧
    (β ≠ 0 → Module.End.eigenspace H.toEuclideanLin 1 = K ∧
      Module.End.eigenspace H.toEuclideanLin (1 - τ) = ℝ ∙ toLp 2 k) ∧
    (β = 0 → H = 1) ∧
    (∀ x : ι → ℝ, ‖toLp 2 (H *ᵥ x)‖ ^ 2 =
      ‖toLp 2 x‖ ^ 2 - β * (2 - τ) * (k ⬝ᵥ x) ^ 2) ∧
    (‖H‖ ≤ 1 ↔ τ ∈ Set.Icc 0 2) ∧
    (τ = 1 → H.toEuclideanLin = K.starProjection.toLinearMap) ∧
    (τ = 2 → H.toEuclideanLin = K.reflection.toLinearEquiv.toLinearMap) := by
  intro H τ K
  let kLp : EuclideanSpace ℝ ι := toLp 2 k
  let L : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ kLp
  have hkLp : kLp ≠ 0 := by
    intro h
    apply hk
    ext i
    exact congrArg (fun v : EuclideanSpace ℝ ι => v.ofLp i) h
  have hs_pos : 0 < k ⬝ᵥ k := by
    rw [← norm_sq_toLp_eq_dotProduct]
    exact sq_pos_of_pos (norm_pos_iff.mpr hkLp)
  have hlin (x : EuclideanSpace ℝ ι) :
      H.toEuclideanLin x = x - (β * (k ⬝ᵥ x.ofLp)) • kLp := by
    ext i
    change (H *ᵥ x.ofLp) i = (x - (β * (k ⬝ᵥ x.ofLp)) • kLp).ofLp i
    rw [generalizedHouseholder_mulVec]
    rfl
  have h1 : H *ᵥ k = (1 - τ) • k := by
    rw [generalizedHouseholder_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, τ]
    ring
  have h2 : ∀ x ∈ K, H.toEuclideanLin x = x := by
    intro x hx
    have h0 : k ⬝ᵥ x.ofLp = 0 := by
      rw [← inner_toLp_eq_dotProduct]
      exact inner_right_of_mem_orthogonal (subset_span (Set.mem_singleton kLp)) hx
    rw [hlin, h0, mul_zero, zero_smul, sub_zero]
  have h3 : H.det = 1 - τ := det_generalizedHouseholder β k
  have h4 : H.charpoly = (X - C 1) ^ (Fintype.card ι - 1) * (X - C (1 - τ)) :=
    generalizedHouseholder_charpoly β k hk
  have h5 : 2 ≤ Fintype.card ι → spectrum ℝ H = {1, 1 - τ} := by
    intro hcard
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, h4]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero,
      pow_eq_zero_iff (by omega : Fintype.card ι - 1 ≠ 0), sub_eq_zero,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have h6 : β ≠ 0 → Module.End.eigenspace H.toEuclideanLin 1 = K ∧
      Module.End.eigenspace H.toEuclideanLin (1 - τ) = L := by
    intro hβ
    have hτ_ne : τ ≠ 0 := mul_ne_zero hβ hs_pos.ne'
    constructor
    · ext x
      rw [Module.End.mem_eigenspace_iff, one_smul, hlin, sub_eq_self, smul_eq_zero,
        or_iff_left hkLp, mul_eq_zero, or_iff_right hβ]
      change k ⬝ᵥ x.ofLp = 0 ↔ ∀ y ∈ L, inner ℝ y x = 0
      rw [← inner_toLp_eq_dotProduct]
      constructor
      · intro h0 y hy
        obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
        rw [inner_smul_left, h0, mul_zero]
      · intro hall
        exact hall kLp (subset_span (Set.mem_singleton kLp))
    · ext x
      rw [Module.End.mem_eigenspace_iff, hlin, mem_span_singleton]
      constructor
      · intro hx
        have heq : τ • x = (β * (k ⬝ᵥ x.ofLp)) • kLp := by
          have := congrArg (fun v => x - v) hx
          dsimp only at this
          rw [sub_sub_cancel] at this
          rw [sub_smul, one_smul, sub_sub_cancel] at this
          exact this.symm
        refine ⟨τ⁻¹ * (β * (k ⬝ᵥ x.ofLp)), ?_⟩
        rw [← smul_smul, ← heq, inv_smul_smul₀ hτ_ne]
      · rintro ⟨c, rfl⟩
        have hdot : k ⬝ᵥ (c • kLp).ofLp = c * (k ⬝ᵥ k) := by
          change k ⬝ᵥ (c • k) = c * (k ⬝ᵥ k)
          rw [dotProduct_smul, smul_eq_mul]
        rw [hdot]
        have : β * (c * (k ⬝ᵥ k)) = c * τ := by simp only [τ]; ring
        rw [this, mul_smul, sub_smul, one_smul, smul_comm c τ]
  have h7 : β = 0 → H = 1 := by
    intro hβ
    simp [H, generalizedHouseholder, hβ]
  have h8 : ∀ x : ι → ℝ, ‖toLp 2 (H *ᵥ x)‖ ^ 2 =
      ‖toLp 2 x‖ ^ 2 - β * (2 - τ) * (k ⬝ᵥ x) ^ 2 := by
    intro x
    rw [generalizedHouseholder_mulVec, WithLp.toLp_sub, WithLp.toLp_smul,
      norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inner_smul_right, inner_toLp_eq_dotProduct,
      norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct,
      dotProduct_comm x k]
    simp only [τ]
    ring
  have h9 : ‖H‖ ≤ 1 ↔ τ ∈ Set.Icc 0 2 := by
    rw [Matrix.l2_opNorm_def]
    let T := toEuclideanCLM (n := ι) (𝕜 := ℝ) H
    have hnorm_iff : ‖T‖ ≤ 1 ↔
        ∀ x : ι → ℝ, ‖toLp 2 (H *ᵥ x)‖ ^ 2 ≤ ‖toLp 2 x‖ ^ 2 := by
      constructor
      · intro hle x
        have h1' : ‖T (toLp 2 x)‖ ≤ ‖toLp 2 x‖ :=
          (ContinuousLinearMap.le_opNorm T (toLp 2 x)).trans
            (mul_le_of_le_one_left (norm_nonneg _) hle)
        have hT : T (toLp 2 x) = toLp 2 (H *ᵥ x) := Matrix.toEuclideanCLM_toLp H x
        rw [hT] at h1'
        nlinarith [norm_nonneg (toLp 2 (H *ᵥ x)), norm_nonneg (toLp 2 x)]
      · intro hsq
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        rw [one_mul]
        have hx := hsq x.ofLp
        have heq : T x = toLp 2 (H *ᵥ x.ofLp) := by
          simpa using Matrix.toEuclideanCLM_toLp H x.ofLp
        rw [heq]
        nlinarith [norm_nonneg (toLp 2 (H *ᵥ x.ofLp)), norm_nonneg x]
    change ‖T‖ ≤ 1 ↔ _
    rw [hnorm_iff]
    constructor
    · intro hle
      have hk_le := hle k
      rw [h8 k] at hk_le
      have hprod : 0 ≤ τ * (2 - τ) * (k ⬝ᵥ k) := by
        have hnn : 0 ≤ β * (2 - τ) * (k ⬝ᵥ k) ^ 2 := by linarith
        have heq : τ * (2 - τ) * (k ⬝ᵥ k) = β * (2 - τ) * (k ⬝ᵥ k) ^ 2 := by
          simp only [τ]; ring
        rw [heq]; exact hnn
      have hτ : 0 ≤ τ * (2 - τ) := by nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hτ0, hτ2⟩ x
      rw [h8 x]
      have hβ2 : 0 ≤ β * (2 - τ) := by
        have : 0 ≤ τ * (2 - τ) := mul_nonneg hτ0 (sub_nonneg.mpr hτ2)
        have heq : τ * (2 - τ) = β * (2 - τ) * (k ⬝ᵥ k) := by simp only [τ]; ring
        rw [heq] at this
        nlinarith
      nlinarith [sq_nonneg (k ⬝ᵥ x)]
  have h10 : τ = 1 → H.toEuclideanLin = K.starProjection.toLinearMap := by
    intro hτ
    ext x i
    have hsplit : x = (K.starProjection x : EuclideanSpace ℝ ι) +
        (L.starProjection x : EuclideanSpace ℝ ι) := by
      have := Submodule.starProjection_add_starProjection_orthogonal (K := L) x
      rw [add_comm] at this
      exact this.symm
    have hval : H.toEuclideanLin x = K.starProjection x := by
      conv_lhs => rw [hsplit]
      rw [map_add, h2 _ (Submodule.starProjection_apply_mem K x)]
      obtain ⟨c, hc⟩ := mem_span_singleton.mp (Submodule.starProjection_apply_mem L x)
      rw [← hc, map_smul]
      have hHk : H.toEuclideanLin kLp = (1 - τ) • kLp := by
        ext j
        change (H *ᵥ k) j = ((1 - τ) • kLp).ofLp j
        rw [h1]
        rfl
      rw [hHk, hτ, sub_self, zero_smul, smul_zero, add_zero]
    exact congrArg (fun v : EuclideanSpace ℝ ι => v.ofLp i) hval
  have h11 : τ = 2 → H.toEuclideanLin = K.reflection.toLinearEquiv.toLinearMap := by
    intro hτ
    ext x i
    have hsplit : x = (K.starProjection x : EuclideanSpace ℝ ι) +
        (L.starProjection x : EuclideanSpace ℝ ι) := by
      have := Submodule.starProjection_add_starProjection_orthogonal (K := L) x
      rw [add_comm] at this
      exact this.symm
    have hval : H.toEuclideanLin x = K.reflection x := by
      have href : K.reflection x = K.starProjection x - L.starProjection x := by
        have hsum : L.starProjection x + K.starProjection x = x :=
          Submodule.starProjection_add_starProjection_orthogonal (K := L) x
        calc K.reflection x = (2 : ℕ) • K.starProjection x - x :=
              Submodule.reflection_apply x
          _ = (2 : ℕ) • K.starProjection x - (L.starProjection x + K.starProjection x) := by
              rw [hsum]
          _ = K.starProjection x - L.starProjection x := by
              rw [two_nsmul]
              abel
      rw [href]
      conv_lhs => rw [hsplit]
      rw [map_add, h2 _ (Submodule.starProjection_apply_mem K x)]
      obtain ⟨c, hc⟩ := mem_span_singleton.mp (Submodule.starProjection_apply_mem L x)
      rw [← hc, map_smul]
      have hHk : H.toEuclideanLin kLp = (1 - τ) • kLp := by
        ext j
        change (H *ᵥ k) j = ((1 - τ) • kLp).ofLp j
        rw [h1]
        rfl
      rw [hHk, hτ]
      norm_num
      rw [sub_eq_add_neg]
    exact congrArg (fun v : EuclideanSpace ℝ ι => v.ofLp i) hval
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end Matrix
