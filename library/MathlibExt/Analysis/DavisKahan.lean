/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
import MathlibExt.Analysis.Matrix.DavisKahan
import Mathlib.Analysis.InnerProductSpace.Trace


/-!
# Davis–Kahan bounds with a population eigengap

`MathlibExt.Analysis.DavisKahan.davis_kahan_sin_theta_population_gap` proves
Frobenius bounds for principal angles and orthogonal alignment of selected real
orthonormal eigenframes. The gap uses only the population eigenvalues. The theorem
also gives exact full-space alignment and sharpness of both constants.

## Main results

- `MathlibExt.Analysis.DavisKahan.davis_kahan_sin_theta_population_gap`

## References

Source: Y. Yu, T. Wang and R. J. Samworth, A useful variant of the Davis–Kahan
theorem for statisticians, _Biometrika_ 102 (2015), 315–323,
DOI 10.1093/biomet/asv008; preprint arXiv:1405.0680v1 (2014), Theorem 2, Corollary 3,
and the sharpness example in Section 2.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace MathlibExt.Analysis.DavisKahan
open WithLp
private theorem extend_eigenframe {p d : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (e : Fin d ↪ Fin p)
    (V : Matrix (Fin p) (Fin d) ℝ) (hV : Vᵀ * V = 1)
    (heig : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
        finrank_euclideanSpace_fin (e j) • (fun i => V i j)) :
    ∃ P : Matrix.orthogonalGroup (Fin p) ℝ,
      (P : Matrix (Fin p) (Fin p) ℝ).submatrix id e = V ∧
      S * (P : Matrix (Fin p) (Fin p) ℝ) =
        (P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal
          ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
            finrank_euclideanSpace_fin) := by
  classical
  let T := S.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let ev := hT.eigenvalues finrank_euclideanSpace_fin
  let w (j : Fin d) : EuclideanSpace ℝ (Fin p) := toLp 2 (fun i => V i j)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := congrFun (congrFun hV i) j
    rw [real_inner_comm]
    simpa only [w, PiLp.inner_apply, PiLp.toLp_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply] using h
  have heigw (j : Fin d) : T (w j) = ev (e j) • w j := by
    apply PiLp.ext
    intro i
    exact congrFun (heig j) i
  let v (μ : ℝ) (i : {i : Fin p // ev i = μ}) : Module.End.eigenspace T μ :=
    if hi : i.val ∈ Set.range e then
      ⟨w hi.choose, by
        rw [Module.End.mem_eigenspace_iff, heigw, hi.choose_spec, i.property]⟩
    else 0
  have hv (μ : ℝ) (j : Fin d) (hj : ev (e j) = μ) :
      (v μ ⟨e j, hj⟩ : EuclideanSpace ℝ (Fin p)) = w j := by
    have hi : e j ∈ Set.range e := ⟨j, rfl⟩
    dsimp only [v]
    rw [dite_eq_left hi]
    change w hi.choose = w j
    exact congrArg w (e.injective hi.choose_spec)
  have hvon (μ : ℝ) : Orthonormal ℝ
      (({i : {i : Fin p // ev i = μ} | i.val ∈ Set.range e}).domRestrict (v μ)) := by
    rw [orthonormal_iff_ite]
    intro i k
    obtain ⟨j, hj⟩ := i.property
    obtain ⟨l, hl⟩ := k.property
    have hi : i.val = ⟨e j, by simpa only [hj] using i.val.property⟩ :=
      Subtype.ext hj.symm
    have hk : k.val = ⟨e l, by simpa only [hl] using k.val.property⟩ :=
      Subtype.ext hl.symm
    have hik : i = k ↔ j = l := by
      constructor
      · intro hik
        apply e.injective
        exact hj.trans ((congrArg (fun x => x.val.val) hik).trans hl.symm)
      · intro hjl
        apply Subtype.ext
        apply Subtype.ext
        exact hj.symm.trans (hjl ▸ hl)
    change inner ℝ (v μ i.val) (v μ k.val) = _
    change inner ℝ (v μ i.val : EuclideanSpace ℝ (Fin p))
      (v μ k.val : EuclideanSpace ℝ (Fin p)) = _
    rw [hi, hk, hv, hv]
    simpa only [hik] using (orthonormal_iff_ite.mp hw) j l
  have hcard (μ : ℝ) : Module.finrank ℝ (Module.End.eigenspace T μ) =
      Fintype.card {i : Fin p // ev i = μ} := by
    rw [Fintype.card_subtype]
    exact (hT.card_filter_eigenvalues_eq finrank_euclideanSpace_fin μ).symm
  choose b hb using fun μ =>
    (hvon μ).exists_orthonormalBasis_extension_of_card_eq (hcard μ)
  let u (i : Fin p) : EuclideanSpace ℝ (Fin p) := b (ev i) ⟨i, rfl⟩
  have hbcast (μ ν : ℝ) (h : μ = ν) (j : Fin p) (hj : ev j = μ) :
      (b μ ⟨j, hj⟩ : EuclideanSpace ℝ (Fin p)) =
        (b ν ⟨j, hj.trans h⟩ : EuclideanSpace ℝ (Fin p)) := by
    subst ν
    rfl
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : ev i = ev j
    · change inner ℝ ((b (ev i) ⟨i, rfl⟩ : Module.End.eigenspace T (ev i)) :
        EuclideanSpace ℝ (Fin p))
        ((b (ev j) ⟨j, rfl⟩ : Module.End.eigenspace T (ev j)) :
          EuclideanSpace ℝ (Fin p)) = _
      have hj : (u j) = (b (ev i) ⟨j, hij.symm⟩ : EuclideanSpace ℝ (Fin p)) := by
        exact (hbcast (ev i) (ev j) hij j hij.symm).symm
      change inner ℝ (u i) (u j) = _
      rw [hj]
      change inner ℝ (b (ev i) ⟨i, rfl⟩) (b (ev i) ⟨j, hij.symm⟩) = _
      simpa only [Subtype.mk.injEq] using
        (orthonormal_iff_ite.mp (b (ev i)).orthonormal) ⟨i, rfl⟩ ⟨j, hij.symm⟩
    · have hne : i ≠ j := fun h => hij (congrArg ev h)
      rw [ite_eq_right hne]
      exact hT.orthogonalFamily_eigenspaces hij (b (ev i) ⟨i, rfl⟩)
        (b (ev j) ⟨j, rfl⟩)
  let P : Matrix (Fin p) (Fin p) ℝ := fun i j => u j i
  have hP : Pᵀ * P = 1 := by
    ext i j
    change (∑ k, u i k * u j k) = if i = j then 1 else 0
    simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, eq_comm] using
      (orthonormal_iff_ite.mp hu) j i
  refine ⟨⟨P, (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mpr hP⟩, ?_, ?_⟩
  · ext i j
    change u (e j) i = V i j
    have h := hb (ev (e j)) ⟨e j, rfl⟩ ⟨j, rfl⟩
    have hj : u (e j) = w j := by
      change (b (ev (e j)) ⟨e j, rfl⟩ : EuclideanSpace ℝ (Fin p)) = w j
      rw [h]
      exact hv _ _ _
    exact congrArg (fun x : EuclideanSpace ℝ (Fin p) => x i) hj
  · ext i j
    have h := (b (ev j) ⟨j, rfl⟩).property
    rw [Module.End.mem_eigenspace_iff] at h
    change (S * P) i j = (P * Matrix.diagonal ev) i j
    rw [Matrix.mul_diagonal]
    change (S *ᵥ (fun i => u j i)) i = u j i * ev j
    change T (u j) = ev j • u j at h
    simpa only [T, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun x : EuclideanSpace ℝ (Fin p) => x i) h
private theorem alignment_constant : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
private theorem full_space_zero {p : ℕ} (V Vhat : Matrix (Fin p) (Fin p) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) :
    Matrix.sinPrincipalAnglesNorm V Vhat = 0 ∧
      ∃ O : Matrix (Fin p) (Fin p) ℝ, O ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
        ‖Vhat * O - V‖ = 0 := by
  let P : Matrix.orthogonalGroup (Fin p) ℝ :=
    ⟨V, (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mpr hV⟩
  let Q : Matrix.orthogonalGroup (Fin p) ℝ :=
    ⟨Vhat, (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mpr hVhat⟩
  have hframe (U : Matrix (Fin p) (Fin p) ℝ) :
      (0 : Matrix (Fin p) (Fin p) ℝ) * U = U * Matrix.diagonal (fun _ => (0 : ℝ)) := by
    simp
  have hgap : ∀ i : Fin p, i ∉ Set.range (Function.Embedding.refl (Fin p)) →
      ∀ j : Fin p, (1 : ℝ) ≤ |(0 : ℝ) - 0| := by
    intro i hi j
    exact (hi ⟨i, rfl⟩).elim
  obtain ⟨hsin, O, hO⟩ := Matrix.davisKahan_sinTheta
    (0 : Matrix (Fin p) (Fin p) ℝ) 0 Matrix.isHermitian_zero Matrix.isHermitian_zero
    P Q (fun _ => 0) (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (hframe _) (hframe _) (Function.Embedding.refl (Fin p)) (by norm_num) hgap
  have hsub (U : Matrix (Fin p) (Fin p) ℝ) :
      U.submatrix id (Function.Embedding.refl (Fin p)) = U := rfl
  change Matrix.sinPrincipalAnglesNorm
    (V.submatrix id (Function.Embedding.refl (Fin p)))
    (Vhat.submatrix id (Function.Embedding.refl (Fin p))) ≤ _ at hsin
  change ‖Vhat.submatrix id (Function.Embedding.refl (Fin p)) *
    (O : Matrix (Fin p) (Fin p) ℝ) - V.submatrix id (Function.Embedding.refl (Fin p))‖ ≤ _ at hO
  rw [hsub, hsub] at hsin hO
  have hs : Matrix.sinPrincipalAnglesNorm V Vhat ≤ 0 := by
    simpa only [P, Q, Matrix.submatrix_id_id, sub_self, map_zero, norm_zero, mul_zero,
      min_self, zero_div, Function.Embedding.refl_apply] using hsin
  have ho : ‖Vhat * (O : Matrix (Fin p) (Fin p) ℝ) - V‖ ≤ 0 := by
    simpa only [P, Q, Matrix.submatrix_id_id, sub_self, map_zero, norm_zero, mul_zero,
      min_self, zero_div, Function.Embedding.refl_apply] using hO
  exact ⟨le_antisymm hs (norm_nonneg _), O, O.property,
    le_antisymm ho (norm_nonneg _)⟩
private theorem full_space_block {p d : ℕ} (r s : ℕ) (hd : d = s - r + 1)
    (hrone : r = 1) (hspeq : s = p) (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1) :
    Matrix.sinPrincipalAnglesNorm V Vhat = 0 ∧
      ∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        ‖Vhat * O - V‖ = 0 := by
  have hdp : d = p := by
    by_cases hp : p = 0
    · have : IsEmpty (Fin p) := by rw [hp]; infer_instance
      have hdpos : 0 < d := by omega
      have h := congrFun (congrFun hV ⟨0, hdpos⟩) ⟨0, hdpos⟩
      norm_num [Matrix.mul_apply] at h
    · omega
  revert V Vhat
  rw [hdp]
  exact full_space_zero
private theorem selected_bounds
    {p : ℕ} (S Shat : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (hShat : Shat.IsHermitian)
    (ev evhat : Fin p → ℝ)
    (hev : ev = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
      finrank_euclideanSpace_fin)
    (hevhat : evhat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues
      finrank_euclideanSpace_fin)
    (r s d : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hsp : s ≤ p) (hd : d = s - r + 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap_left : ∀ _ : 1 < r, δ ≤
      ev ⟨r - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_two) (Nat.le_trans hrs hsp)⟩ -
      ev ⟨r - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_one) (Nat.le_trans hrs hsp)⟩)
    (hgap_right : ∀ (hlt : s < p), δ ≤
      ev ⟨s - 1, Nat.lt_of_le_of_lt (Nat.sub_le s 1) hlt⟩ - ev ⟨s, hlt⟩)
    (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (heigV : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      ev ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => V i j))
    (heigVhat : ∀ j : Fin d, Shat *ᵥ (fun i => Vhat i j) =
      evhat ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => Vhat i j)) :
    Matrix.sinPrincipalAnglesNorm V Vhat ≤
      2 * min (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
        ‖Shat - S‖ / δ ∧
      ∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        ‖Vhat * O - V‖ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) *
          min (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
            ‖Shat - S‖ / δ := by
  classical
  let e : Fin d ↪ Fin p := ⟨fun j => ⟨r - 1 + j.val, by omega⟩, by
    intro i j hij
    apply Fin.ext
    have h := congrArg Fin.val hij
    dsimp only at h
    omega⟩
  have heig : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
        finrank_euclideanSpace_fin (e j) • (fun i => V i j) := by
    intro j
    rw [← hev]
    change S *ᵥ (fun i => V i j) = ev ⟨r - 1 + j.val, by omega⟩ • (fun i => V i j)
    exact heigV j
  have heighat : ∀ j : Fin d, Shat *ᵥ (fun i => Vhat i j) =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues
        finrank_euclideanSpace_fin (e j) • (fun i => Vhat i j) := by
    intro j
    rw [← hevhat]
    change Shat *ᵥ (fun i => Vhat i j) = evhat ⟨r - 1 + j.val, by omega⟩ • (fun i => Vhat i j)
    exact heigVhat j
  obtain ⟨P, hPV, hP⟩ := extend_eigenframe S hS e V hV heig
  obtain ⟨Q, hQV, hQ⟩ := extend_eigenframe Shat hShat e Vhat hVhat heighat
  rw [← hev] at hP
  rw [← hevhat] at hQ
  have hevanti : Antitone ev := by
    rw [hev]
    exact LinearMap.IsSymmetric.eigenvalues_antitone _ _
  have hevhatanti : Antitone evhat := by
    rw [hevhat]
    exact LinearMap.IsSymmetric.eigenvalues_antitone _ _
  have hgap : ∀ i : Fin p, i ∉ Set.range e → ∀ j : Fin d,
      δ ≤ |ev (e j) - ev i| := by
    intro i hi j
    have hiout : i.val < r - 1 ∨ s ≤ i.val := by
      by_contra hout
      push Not at hout
      apply hi
      refine ⟨⟨i.val - (r - 1), by omega⟩, ?_⟩
      apply Fin.ext
      change r - 1 + (i.val - (r - 1)) = i.val
      omega
    rcases hiout with hiout | hiout
    · have hrl : 1 < r := by omega
      have hg := hgap_left hrl
      have ha := hevanti (show i ≤ ⟨r - 2, by omega⟩ by change i.val ≤ r - 2; omega)
      have hb := hevanti (show (⟨r - 1, by omega⟩ : Fin p) ≤ e j by
        change r - 1 ≤ r - 1 + j.val
        omega)
      have hc := hevanti (show i ≤ e j by change i.val ≤ r - 1 + j.val; omega)
      rw [abs_of_nonpos (sub_nonpos.mpr hc)]
      linarith
    · have hsr : s < p := by omega
      have hg := hgap_right hsr
      have ha := hevanti (show e j ≤ (⟨s - 1, by omega⟩ : Fin p) by
        change r - 1 + j.val ≤ s - 1
        omega)
      have hb := hevanti (show (⟨s, hsr⟩ : Fin p) ≤ i by exact hiout)
      have hc := hevanti (show e j ≤ i by change r - 1 + j.val ≤ i.val; omega)
      rw [abs_of_nonneg (sub_nonneg.mpr hc)]
      linarith
  obtain ⟨hsin, O, hO⟩ := Matrix.davisKahan_sinTheta S Shat hS hShat P Q ev evhat
    hevanti hevhatanti hP hQ e hδ hgap
  rw [hPV, hQV] at hsin hO
  refine ⟨hsin, O, O.property, ?_⟩
  simpa only [alignment_constant, mul_assoc] using hO
private def sharp_population : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
private def sharp_frame : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 0
private def sharp_perturbed_frame : Matrix (Fin 2) (Fin 1) ℝ :=
  fun i _ => if i = 1 then 1 else 0
private theorem sharp_eigenvalues :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_diagonal (![1, -1] : Fin 2 → ℝ))).eigenvalues
        finrank_euclideanSpace_fin = ![1, -1] := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_diagonal (![1, -1] : Fin 2 → ℝ))
  let ev := hS.eigenvalues finrank_euclideanSpace_fin
  have ht := LinearMap.IsSymmetric.trace_eq_sum_eigenvalues finrank_euclideanSpace_fin hS
  have hd := hS.det_eq_prod_eigenvalues finrank_euclideanSpace_fin
  have htrace : LinearMap.trace ℝ _ sharp_population.toEuclideanLin = 0 := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
    norm_num [sharp_population, Matrix.trace, Fin.sum_univ_two]
  have hdet : sharp_population.toEuclideanLin.det = -1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    norm_num [sharp_population, Matrix.det_fin_two]
  change LinearMap.trace ℝ _ sharp_population.toEuclideanLin = ∑ i, ev i at ht
  change sharp_population.toEuclideanLin.det = ∏ i, ev i at hd
  rw [htrace, Fin.sum_univ_two] at ht
  rw [hdet, Fin.prod_univ_two] at hd
  have hord : ev 1 ≤ ev 0 := hS.eigenvalues_antitone _ (by decide)
  have hzero : ev 0 = 1 := by nlinarith
  have hone : ev 1 = -1 := by linarith
  change ev = ![1, -1]
  funext i
  fin_cases i
  · exact hzero
  · exact hone
private theorem sharp_zero_eigenvalues :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian)).eigenvalues
        finrank_euclideanSpace_fin = fun _ => 0 := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian)
  funext i
  have h := hS.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hn := (hS.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.norm_eq_one i
  have hnorm : ‖(hS.eigenvalues finrank_euclideanSpace_fin i : ℝ) •
      hS.eigenvectorBasis finrank_euclideanSpace_fin i‖ = 0 := by
    simpa only [map_zero, LinearMap.zero_apply, norm_zero,
      ← RCLike.real_smul_eq_coe_smul (K := ℝ)] using (congrArg norm h).symm
  rw [norm_smul, hn, mul_one] at hnorm
  exact norm_eq_zero.mp hnorm
private theorem sharp_gram : sharp_frameᵀ * sharp_frame = 1 ∧
    sharp_perturbed_frameᵀ * sharp_perturbed_frame = 1 ∧
    sharp_perturbed_frameᵀ * sharp_frame = 0 := by
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [sharp_frame, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_two]
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [sharp_perturbed_frame, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [sharp_frame, sharp_perturbed_frame, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]
private theorem sharp_sine :
    Matrix.sinPrincipalAnglesNorm sharp_frame sharp_perturbed_frame = 1 := by
  unfold Matrix.sinPrincipalAnglesNorm
  rw [sharp_gram.2.2, map_zero, LinearMap.singularValues_zero]
  norm_num [Matrix.frobenius_norm_def]
private theorem sharp_operator_bound :
    ‖(Matrix.toEuclideanLin
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population)).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  norm_num [Matrix.toLpLin_apply, sharp_population, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, PiLp.toLp_apply, Matrix.diagonal_apply]
private theorem sharp_alignment (O : Matrix (Fin 1) (Fin 1) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin 1) ℝ) :
    ‖sharp_perturbed_frame * O - sharp_frame‖ = Real.sqrt 2 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp hO
  have hsq := congrFun (congrFun h 0) 0
  have hsq' : O 0 0 ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.one_apply_eq, pow_two] using hsq
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  norm_num [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply,
    Matrix.mul_apply, sharp_perturbed_frame, sharp_frame, Fin.isValue,
    ite_true, ite_false, zero_mul, one_mul, sub_zero, zero_sub,
    Real.norm_eq_abs, Real.rpow_two, sq_abs, hsq']
private theorem sharp_error_nonneg :
    0 ≤ min (√((1 : ℕ) : ℝ) *
      ‖(Matrix.toEuclideanLin
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population)).toContinuousLinearMap‖)
      ‖(0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population‖ := by positivity
private theorem sharp_error_le_one :
    min (√((1 : ℕ) : ℝ) *
      ‖(Matrix.toEuclideanLin
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population)).toContinuousLinearMap‖)
      ‖(0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population‖ ≤ 1 := by
  simpa only [Nat.cast_one, Real.sqrt_one, one_mul] using
    (min_le_left _ _).trans sharp_operator_bound
private theorem sharp_sine_violation (C : ℝ) (hC : C < 2) :
    C * min (√((1 : ℕ) : ℝ) *
      ‖(Matrix.toEuclideanLin
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population)).toContinuousLinearMap‖)
      ‖(0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population‖ / 2 <
        Matrix.sinPrincipalAnglesNorm sharp_frame sharp_perturbed_frame := by
  rw [sharp_sine]
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  by_cases hC0 : 0 ≤ C
  · exact (mul_le_mul_of_nonneg_left sharp_error_le_one hC0).trans_lt
      (by simpa only [mul_one, one_mul] using hC)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) sharp_error_nonneg).trans_lt
      (by norm_num)
private theorem sharp_alignment_violation (C : ℝ) (hC : C < (2 : ℝ) ^ (3 / 2 : ℝ))
    (O : Matrix (Fin 1) (Fin 1) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin 1) ℝ) :
    C * min (√((1 : ℕ) : ℝ) *
      ‖(Matrix.toEuclideanLin
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population)).toContinuousLinearMap‖)
      ‖(0 : Matrix (Fin 2) (Fin 2) ℝ) - sharp_population‖ / 2 <
        ‖sharp_perturbed_frame * O - sharp_frame‖ := by
  rw [sharp_alignment O hO]
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow] at hC
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  by_cases hC0 : 0 ≤ C
  · exact (mul_le_mul_of_nonneg_left sharp_error_le_one hC0).trans_lt
      (by simpa only [mul_one, mul_comm] using hC)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) sharp_error_nonneg).trans_lt
      (mul_pos hs (by norm_num))
private theorem sharpness_sine :
    ∀ C : ℝ, C < 2 →
      ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (_hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (_hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (_hδ' : 0 < δ')
        (_hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (_hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (_hV' : V'ᵀ * V' = 1) (_hVhat' : Vhat'ᵀ * Vhat' = 1)
        (_heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (_heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
        C * min (√(d' : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
          ‖Matrix.diagonal (fun j : Fin d' => Real.sin (Real.arccos
            ((Matrix.toEuclideanLin (Vhat'ᵀ * V')).singularValues j.val)))‖ := by
  intro C hC
  refine ⟨2, sharp_population, 0, Matrix.isHermitian_diagonal _, Matrix.isHermitian_zero,
    ![1, -1], (fun _ => 0), sharp_eigenvalues.symm, sharp_zero_eigenvalues.symm,
    1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    2, by norm_num, ?_, ?_, sharp_frame, sharp_perturbed_frame,
    sharp_gram.1, sharp_gram.2.1, ?_, ?_, ?_⟩
  · intro h
    omega
  · intro h
    norm_num
  · intro j
    fin_cases j
    ext i
    fin_cases i <;> norm_num [sharp_population, sharp_frame, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
  · intro j
    fin_cases j
    simp
  · simpa only [Matrix.sinPrincipalAnglesNorm] using sharp_sine_violation C hC
private theorem sharpness_alignment :
    ∀ C : ℝ, C < (2 : ℝ) ^ (3 / 2 : ℝ) →
      ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (_hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (_hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (_hδ' : 0 < δ')
        (_hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (_hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (_hV' : V'ᵀ * V' = 1) (_hVhat' : Vhat'ᵀ * Vhat' = 1)
        (_heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (_heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
        ∀ O : Matrix (Fin d') (Fin d') ℝ, O ∈ Matrix.orthogonalGroup (Fin d') ℝ →
          C * min (√(d' : ℝ) *
            ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
            ‖Vhat' * O - V'‖ := by
  intro C hC
  refine ⟨2, sharp_population, 0, Matrix.isHermitian_diagonal _, Matrix.isHermitian_zero,
    ![1, -1], (fun _ => 0), sharp_eigenvalues.symm, sharp_zero_eigenvalues.symm,
    1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    2, by norm_num, ?_, ?_, sharp_frame, sharp_perturbed_frame,
    sharp_gram.1, sharp_gram.2.1, ?_, ?_, ?_⟩
  · intro h
    omega
  · intro h
    norm_num
  · intro j
    fin_cases j
    ext i
    fin_cases i <;> norm_num [sharp_population, sharp_frame, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
  · intro j
    fin_cases j
    simp
  · intro O hO
    exact sharp_alignment_violation C hC O hO
-- The sharpness clauses keep the frozen statement's names for hypotheses they do not use.
set_option linter.unusedVariables false in
/--
**Davis–Kahan sin θ theorem with a population eigengap.** Let $S$ and $\hat S$ be real
symmetric $p \times p$ matrices with eigenvalues $\lambda_0 \ge \dots \ge \lambda_{p-1}$ and
$\hat\lambda_0 \ge \dots \ge \hat\lambda_{p-1}$ in decreasing order. Fix $1 \le r \le s \le p$
and put $d = s - r + 1$. Let $\delta > 0$ be at most the one-sided eigengaps of $S$, that is,
$\delta \le \lambda_{r-2} - \lambda_{r-1}$ when $1 < r$ and
$\delta \le \lambda_{s-1} - \lambda_s$ when $s < p$ (the missing side contributes $+\infty$
when $r = 1$ or $s = p$). In particular, take
$\delta = \min(\lambda_{r-2} - \lambda_{r-1}, \lambda_{s-1} - \lambda_s)$ when $1 < r$ and
$s < p$, $\delta = \lambda_{s-1} - \lambda_s$ when $r = 1$ and $s < p$ (left hypothesis
vacuous), and $\delta = \lambda_{r-2} - \lambda_{r-1}$ when $1 < r$ and $s = p$ (right
hypothesis vacuous); when $r = 1$ and $s = p$ both hypotheses are vacuous, the page's gap
is $+\infty$, and the explicit zero bounds below give the page's right-hand-side-zero
conclusions. Let $V$ and $\hat V$ be real $p \times d$ matrices with orthonormal columns
such that, for each $j = 0, \dots, d - 1$, column $j$ of $V$ (resp. $\hat V$), counting
columns from $0$, is an eigenvector of $S$ (resp. $\hat S$) for the eigenvalue
$\lambda_{r-1+j}$ (resp. $\hat\lambda_{r-1+j}$). Write $\sigma_0 \ge \dots \ge \sigma_{d-1}$
for the singular values of $\hat V^{\top} V$, $\theta_i = \arccos \sigma_i$ for the principal
angles, and $\sin\Theta(\hat V, V)$ for the diagonal matrix with entries $\sin \theta_i$.
Then, with $\lVert \cdot \rVert$ the Frobenius norm on matrices and
$\lVert \hat S - S \rVert_{\mathrm{op}}$ the operator norm of $\hat S - S$ with respect to
the Euclidean norm on $\mathbb{R}^p$,

$$
\lVert \sin\Theta(\hat V, V) \rVert \le 2
\min(\sqrt{d} \lVert \hat S - S \rVert_{\mathrm{op}}, \lVert \hat S - S \rVert) / \delta,
$$

and there is an orthogonal $d \times d$ matrix $O$ with

$$
\lVert \hat V O - V \rVert \le 2^{3/2}
\min(\sqrt{d} \lVert \hat S - S \rVert_{\mathrm{op}}, \lVert \hat S - S \rVert) / \delta.
$$

When $r = 1$ and $s = p$ (so $d = p$), $\lVert \sin\Theta(\hat V, V) \rVert = 0$ and there is
orthogonal $O$ with $\lVert \hat V O - V \rVert = 0$, the page's infinite-gap zero bounds
(equal to $\le 0$ since norms are nonnegative). For a single eigenvector, $r = s = j$ and
$d = 1$, the column index is $r - 1 + 0 = j - 1$, $\sin\Theta$ is the $1 \times 1$ diagonal
with entry $\sin(\arccos \sigma_0)$ whose Frobenius norm is
$\lvert \sin(\arccos \sigma_0) \rvert = \sin(\arccos \sigma_0)$ (as
$\sin(\arccos \sigma) = \sqrt{1 - \sigma^2} \ge 0$), and

$$
\min(\sqrt{1} \lVert \hat S - S \rVert_{\mathrm{op}}, \lVert \hat S - S \rVert)
= \lVert \hat S - S \rVert_{\mathrm{op}}
$$

since $\sqrt{1} = 1$ and the operator norm is at most the Frobenius norm. Hence the first bound
is Corollary 3: when $1 < j < p$,

$$
\sin\theta \le 2 \lVert \hat S - S \rVert_{\mathrm{op}}
/ \min(\lambda_{j-2} - \lambda_{j-1}, \lambda_{j-1} - \lambda_j);
$$

when $j = 1 < p$, only the right gap applies and
$\sin\theta \le 2 \lVert \hat S - S \rVert_{\mathrm{op}} / (\lambda_0 - \lambda_1)$; and when
$1 < j = p$, only the left gap applies and
$\sin\theta \le 2 \lVert \hat S - S \rVert_{\mathrm{op}} / (\lambda_{p-2} - \lambda_{p-1})$.
Both constants $2$ and $2^{3/2}$ are sharp: every $C < 2$ (resp. $C < 2^{3/2}$)
admits admissible data as above violating the corresponding bound with $C$ in place of
the constant, with the alignment bound failing for every orthogonal $O$.

Only the eigenvalues of $S$ enter the gap condition. The singular values $\sigma_i$ of
$\hat V^{\top} V$ satisfy $0 \le \sigma_i \le 1$ by the orthonormality hypotheses. Over
$\mathbb{R}$, the Hermitian hypothesis is symmetry of the matrix.

Source: Y. Yu, T. Wang and R. J. Samworth, A useful variant of the Davis–Kahan
theorem for statisticians, _Biometrika_ 102 (2015), 315–323,
DOI 10.1093/biomet/asv008; preprint arXiv:1405.0680v1 (2014), Theorem 2, Corollary 3,
and the sharpness example in Section 2.
-/
public theorem davis_kahan_sin_theta_population_gap
    {p : ℕ} (S Shat : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (hShat : Shat.IsHermitian)
    (ev evhat : Fin p → ℝ)
    (hev : ev = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
      finrank_euclideanSpace_fin)
    (hevhat : evhat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues
      finrank_euclideanSpace_fin)
    (r s d : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hsp : s ≤ p) (hd : d = s - r + 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap_left : ∀ _ : 1 < r, δ ≤
      ev ⟨r - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_two) (Nat.le_trans hrs hsp)⟩ -
      ev ⟨r - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_one) (Nat.le_trans hrs hsp)⟩)
    (hgap_right : ∀ (hlt : s < p), δ ≤
      ev ⟨s - 1, Nat.lt_of_le_of_lt (Nat.sub_le s 1) hlt⟩ - ev ⟨s, hlt⟩)
    (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (heigV : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      ev ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => V i j))
    (heigVhat : ∀ j : Fin d, Shat *ᵥ (fun i => Vhat i j) =
      evhat ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => Vhat i j)) :
    (‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ≤
      2 * min (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
        ‖Shat - S‖ / δ) ∧
    (∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      ‖Vhat * O - V‖ ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * min (√(d : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖) ‖Shat - S‖ / δ) ∧
    ((r = 1 ∧ s = p) →
      ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
        ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ = 0 ∧
      ∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        ‖Vhat * O - V‖ = 0) ∧
    (∀ C : ℝ, C < 2 →
      ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (hδ' : 0 < δ')
        (hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (hV' : V'ᵀ * V' = 1) (hVhat' : Vhat'ᵀ * Vhat' = 1)
        (heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
        C * min (√(d' : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
          ‖Matrix.diagonal (fun j : Fin d' => Real.sin (Real.arccos
            ((Matrix.toEuclideanLin (Vhat'ᵀ * V')).singularValues j.val)))‖) ∧
    ∀ C : ℝ, C < (2 : ℝ) ^ (3 / 2 : ℝ) →
      ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (hδ' : 0 < δ')
        (hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (hV' : V'ᵀ * V' = 1) (hVhat' : Vhat'ᵀ * Vhat' = 1)
        (heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
        ∀ O : Matrix (Fin d') (Fin d') ℝ, O ∈ Matrix.orthogonalGroup (Fin d') ℝ →
          C * min (√(d' : ℝ) *
            ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
            ‖Vhat' * O - V'‖
     := by
  obtain ⟨hsin, O, hOm, hO⟩ := selected_bounds S Shat hS hShat ev evhat hev hevhat
    r s d hr hrs hsp hd δ hδ hgap_left hgap_right V Vhat hV hVhat heigV heigVhat
  constructor
  · simpa only [Matrix.sinPrincipalAnglesNorm] using hsin
  constructor
  · exact ⟨O, hOm, hO⟩
  constructor
  · rintro ⟨hrone, hspeq⟩
    simpa only [Matrix.sinPrincipalAnglesNorm] using
      full_space_block r s hd hrone hspeq V Vhat hV hVhat
  constructor
  · exact sharpness_sine
  · exact sharpness_alignment

end MathlibExt.Analysis.DavisKahan
