/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inverse interlacing for a positive rank-one update

Starting from the largest eigenvalues, extend a secular polynomial identity by distributing
nonnegative weights. This does not need distinct eigenvalues or a limiting argument. The
squared lengths of the update in a diagonalizing basis are precisely these weights.
-/

public section

open Finset Polynomial

namespace Matrix
namespace InverseRankOne

private noncomputable abbrev factor (x : ℝ) : ℝ[X] := X - C x
private noncomputable abbrev poly {n : ℕ} (a : Fin n → ℝ) : ℝ[X] := ∏ i, factor (a i)
private noncomputable def omitFactor {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∏ j, if j = i then 1 else factor (a j)

private lemma omit_eq {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    omitFactor a i = ∏ j ∈ univ.erase i, factor (a j) := by
  rw [omitFactor, ← mul_prod_erase univ _ (mem_univ i)]
  simp only [ite_true, one_mul]; exact prod_congr rfl (fun j hj ↦ ite_eq_right (ne_of_mem_erase hj))

private lemma omit_mul {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    omitFactor a i * factor (a i) = poly a := by rw [omit_eq]; exact prod_erase_mul _ _ (mem_univ _)

-- When appending x,y to the two lists, factor(y) splits between factor(x) and
-- factor(aᵢ). The new secular weight also receives the independent contribution y-x.
private lemma secular_weights {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, a i ≤ b i)
    (hb : ∀ i j, i < j → b j ≤ a i) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ poly a - poly b = ∑ i, C (w i) * omitFactor a i := by
  induction n with
  | zero => exact ⟨0, by simp, by simp [poly]⟩
  | succ n ih =>
    let p (i : Fin n) := a i.castSucc
    let q (i : Fin n) := b i.castSucc
    let x := a (Fin.last n)
    let y := b (Fin.last n)
    obtain ⟨v, hv, hpoly⟩ := ih p q (fun i ↦ ha i.castSucc)
      (fun i j h ↦ hb _ _ (Fin.castSucc_lt_castSucc_iff.mpr h))
    have hxy : x ≤ y := ha _
    have split (i : Fin n) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y = t * x + (1 - t) * p i := by
      have hy : y ≤ p i := hb _ _ (Fin.castSucc_lt_last i)
      by_cases h : p i = x
      · exact ⟨1, by norm_num, le_rfl, by linarith⟩
      · have hp : 0 < p i - x := sub_pos.mpr (lt_of_le_of_ne (hxy.trans hy) (Ne.symm h))
        refine ⟨(p i - y) / (p i - x), div_nonneg (sub_nonneg.mpr hy) hp.le,
          (div_le_one hp).mpr (by linarith), ?_⟩
        field_simp; ring
    choose t ht ht' he using split
    let w : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ v i * t i)
      ((y - x) + ∑ i, v i * (1 - t i))
    have wl : w (Fin.last n) = _ := Fin.snoc_last ..
    have wi (i : Fin n) : w i.castSucc = v i * t i := by simp [w]
    refine ⟨w, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [wl]; exact add_nonneg (sub_nonneg.mpr hxy)
          (sum_nonneg fun i _ ↦ mul_nonneg (hv i) (sub_nonneg.mpr (ht' i)))
      · rw [wi]; exact mul_nonneg (hv j) (ht j)
    · have ok (i : Fin n) : omitFactor a i.castSucc = omitFactor p i * factor x := by
        simp only [omitFactor,
          Fin.prod_univ_castSucc (fun j ↦ if j = i.castSucc then 1 else factor (a j)),
          Fin.castSucc_inj, ite_eq_right (Fin.castSucc_lt_last i).ne.symm, p, x]
      have ol : omitFactor a (Fin.last n) = poly p := by
        simp [omitFactor, Fin.prod_univ_castSucc, poly, p]
      have mix (i : Fin n) : factor y = C (t i) * factor x + C (1 - t i) * factor (p i) := by
        dsimp only [factor]; rw [he i]; simp only [map_add, map_mul, map_sub, map_one]; ring
      calc
        poly a - poly b = C (y - x) * poly p + (poly p - poly q) * factor y := by
          rw [show poly a = poly p * factor x from Fin.prod_univ_castSucc _,
            show poly b = poly q * factor y from Fin.prod_univ_castSucc _]
          simp only [factor, map_sub]; ring
        _ = _ := by
          rw [hpoly, sum_mul, Fin.sum_univ_castSucc (fun i ↦ C (w i) * omitFactor a i), wl, ol,
            map_add, map_sum, add_mul, sum_mul]
          rw [show ∑ i, C (v i) * omitFactor p i * factor y =
              (∑ i : Fin n, C (w i.castSucc) * omitFactor a i.castSucc) +
                ∑ i, C (v i * (1 - t i)) * poly p by
            rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
            rw [wi, ok, ← omit_mul p i, mix i]; simp only [map_mul]; ring]
          ring

private lemma secular_charpoly {n : ℕ} (a u : Fin n → ℝ) :
    (diagonal a + vecMulVec u u).charpoly = poly a - ∑ i, C (u i ^ 2) * omitFactor a i := by
  let s (i : Fin n) : ℝ[X] := C (u i)
  have hc : (diagonal a + vecMulVec u u).charmatrix =
      diagonal (fun i ↦ factor (a i)) + vecMulVec (-s) s := by
    ext i j : 1; by_cases h : i = j
    · subst j; simp [charmatrix_apply_eq, s, factor, map_add, map_mul, vecMulVec_apply]; ring
    · simp [charmatrix_apply_ne, h, s, factor, map_mul, vecMulVec_apply]
  rw [charpoly, hc, det_add_vecMulVec, det_diagonal, adjugate_diagonal]
  simp only [mulVec_diagonal, dotProduct, Pi.neg_apply, omit_eq, map_pow]
  change poly a + _ = _
  rw [sub_eq_add_neg, ← sum_neg_distrib]; congr 1
  apply sum_congr rfl; intro i _; dsimp [s]; ring

private lemma rotate_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm) (a : Fin n → ℝ)
    (h : A.charpoly = poly a) : ∃ U : Matrix (Fin n) (Fin n) ℝ, U ∈ orthogonalGroup _ ℝ ∧
      A = U * diagonal a * Uᵀ := by
  have hA : A.IsHermitian := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hs.eq
  have hD : (diagonal a).IsHermitian := isHermitian_diagonal _
  have he := (hA.eigenvalues_eq_eigenvalues_iff hD).mpr (h.trans (charpoly_diagonal a).symm)
  let Q : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := hD.eigenvectorUnitary
  have hQ : Q ∈ orthogonalGroup _ ℝ := hA.eigenvectorUnitary.property
  have hV : Vᵀ ∈ orthogonalGroup _ ℝ := by
    rw [mem_orthogonalGroup_iff', transpose_transpose]
    exact (mem_orthogonalGroup_iff _ ℝ).mp hD.eigenvectorUnitary.property
  have hv : Vᵀ * diagonal a * V = diagonal hD.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, V, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hD.conjStarAlgAut_star_eigenvectorUnitary
  have hq : A = Q * diagonal hA.eigenvalues * Qᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Q, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.spectral_theorem
  refine ⟨Q * Vᵀ, mul_mem hQ hV, ?_⟩
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc Q, ← Matrix.mul_assoc (Q * _),
    Matrix.mul_assoc Q, hv, ← he, ← hq]

end InverseRankOne

/-- **Prescribed weakly interlacing spectrum of a positive rank-one update.**
Let $A$ be real symmetric with eigenvalue list $a$, counted with multiplicity. Suppose the
equally long list $b$ weakly interlaces upwards: $a_i\le b_i$ and $b_j\le a_i$ whenever
$i<j$. Then there is a real vector $v$ such that $A+vv^{\mathsf T}$ has characteristic
polynomial $\prod_i(X-b_i)$, and $\sum_i v_i^2=\sum_i b_i-\sum_i a_i$. The update may be
zero; neither list needs to have distinct entries.

Source: R. S. Leite and C. Tomei, *The geometry of spectral interlacing*, Journal of
Mathematical Analysis and Applications 517 (2023), 126605, doi:10.1016/j.jmaa.2022.126605,
Theorems 1.1 and 1.3 and discussion, pp. 1–3 of arXiv:2108.06285v2
(https://arxiv.org/pdf/2108.06285v2), for the Hermitian inverse interlacing assertion and the
trace constraint. The real witness for a real symmetric input, including ties, is proved here. -/
theorem exists_vecMulVec_add_of_interlacing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (a b : Fin n → ℝ) (ha : A.charpoly = ∏ i, (X - C (a i)))
    (h₁ : ∀ i, a i ≤ b i) (h₂ : ∀ i j : Fin n, i < j → b j ≤ a i) :
    ∃ v : Fin n → ℝ, (A + vecMulVec v v).charpoly = ∏ i, (X - C (b i)) ∧
      ∑ i, v i ^ 2 = ∑ i, b i - ∑ i, a i := by
  obtain ⟨w, hw, hpoly⟩ := InverseRankOne.secular_weights a b h₁ h₂
  let u (i) := Real.sqrt (w i)
  obtain ⟨U, hU, h⟩ := InverseRankOne.rotate_diag A hA a ha
  let v := U *ᵥ u
  have rot : A + vecMulVec v v = U * (diagonal a + vecMulVec u u) * Uᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, ← h, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  have hp : (A + vecMulVec v v).charpoly = InverseRankOne.poly b := by
    rw [rot, charpoly_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ ℝ).mp hU,
      Matrix.one_mul, InverseRankOne.secular_charpoly]
    simp only [u, Real.sq_sqrt (hw _)]
    linear_combination hpoly
  have tr (M : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) (hm : M.charpoly = InverseRankOne.poly l) :
      M.trace = ∑ i, l i := by
    rw [M.trace_eq_neg_charpoly_nextCoeff, hm,
      show InverseRankOne.poly l = _ from (charpoly_diagonal l).symm,
      ← trace_eq_neg_charpoly_nextCoeff, trace_diagonal]
  have ht := tr _ b hp; rw [trace_add, tr A a ha] at ht
  refine ⟨v, hp, ?_⟩
  change (∑ i, a i) + ∑ i, v i * v i = ∑ i, b i at ht
  simp only [sq]; linear_combination ht

end Matrix
