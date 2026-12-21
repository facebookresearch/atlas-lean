/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-step converse to Cauchy interlacing

The small characteristic polynomial is a convex combination of the products obtained by
omitting one large root. An induction on the length gives these weights without dividing by
any eigenvalue gap. Their square roots specify a hyperplane normal. Compressing the large
diagonal matrix to that hyperplane realizes the small spectrum, including its multiplicities.
-/

public section

open Finset Polynomial

namespace Matrix
namespace ConverseInterlacing

private noncomputable abbrev fac (a : ℝ) : ℝ[X] := X - C a
private noncomputable abbrev full {k : ℕ} (a : Fin k → ℝ) : ℝ[X] := ∏ i, fac (a i)
private noncomputable def skip {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : ℝ[X] :=
  ∏ j, if j = i then 1 else fac (a j)

private lemma skip_eq {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    skip a i = ∏ j ∈ univ.erase i, fac (a j) := by
  rw [skip, ← mul_prod_erase univ _ (mem_univ i)]; simp only [ite_true, one_mul]
  exact prod_congr rfl (fun j hj ↦ ite_eq_right (ne_of_mem_erase hj))

private lemma skip_mul {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : skip a i * fac (a i) = full a := by
  rw [skip_eq]; exact prod_erase_mul _ _ (mem_univ _)

private lemma extend_weights {n : ℕ} (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ)
    (h : ∀ i, b i.succ ≤ a i ∧ a i ≤ b i.castSucc) :
    ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      full a = ∑ i, C (w i) * skip b i := by
  induction n with
  | zero => exact ⟨fun _ ↦ 1, by simp, by simp, by simp [full, skip]⟩
  | succ n ih =>
    let a₀ (i : Fin n) := a i.castSucc
    let b₀ (i : Fin (n + 1)) := b i.castSucc
    let x := a (Fin.last n)
    let z := b (Fin.last (n + 1))
    obtain ⟨v, hv, hv₁, hvpoly⟩ := ih a₀ b₀ (fun i ↦ h i.castSucc)
    have hb : Antitone b := Fin.antitone_iff_succ_le.mpr fun i ↦ (h i).1.trans (h i).2
    have hz : z ≤ x := (h (Fin.last n)).1
    have hx (i : Fin (n + 1)) : x ≤ b₀ i := (h (Fin.last n)).2.trans (hb (by
      change i.castSucc ≤ (Fin.last n).castSucc
      exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)))
    -- The new small root lies between the new last large root and *each* possible
    -- earlier omitted root. Split the old weight between those two omissions.
    have split (i : Fin (n + 1)) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = t * z + (1 - t) * b₀ i := by
      by_cases e : b₀ i = z
      · refine ⟨1, by norm_num, le_rfl, ?_⟩; linarith [hx i]
      · have pos : 0 < b₀ i - z := sub_pos.mpr (lt_of_le_of_ne (hz.trans (hx i)) (Ne.symm e))
        refine ⟨(b₀ i - x) / (b₀ i - z), div_nonneg (sub_nonneg.mpr (hx i)) pos.le, ?_, ?_⟩
        · apply (div_le_one pos).mpr; linarith
        · field_simp; ring
    choose t ht ht' he using split
    let w : Fin (n + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ v i * t i) (∑ i, v i * (1 - t i))
    have wf (i : Fin (n + 1)) : w i.castSucc = v i * t i := by simp [w]
    have wl : w (Fin.last _) = ∑ i, v i * (1 - t i) := Fin.snoc_last ..
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [wl]; exact sum_nonneg (fun j _ ↦ mul_nonneg (hv j) (sub_nonneg.mpr (ht' j)))
      · rw [wf]; exact mul_nonneg (hv j) (ht j)
    · rw [Fin.sum_univ_castSucc, wl]; simp only [wf]; rw [← sum_add_distrib]
      exact (sum_congr rfl (fun i _ ↦ show v i * t i + v i * (1 - t i) = v i by ring)).trans hv₁
    · have keep (i : Fin (n + 1)) : skip b i.castSucc = skip b₀ i * fac z := by
        simp only [skip, Fin.prod_univ_castSucc (fun j ↦ if j = i.castSucc then 1 else fac (b j)),
          Fin.castSucc_inj, ite_eq_right (Fin.castSucc_lt_last i).ne.symm, b₀, z]
      have last : skip b (Fin.last _) = full b₀ := by simp [skip, Fin.prod_univ_castSucc, full, b₀]
      change full a = _
      rw [show full a = full a₀ * fac x from Fin.prod_univ_castSucc _, hvpoly, sum_mul,
        Fin.sum_univ_castSucc (fun i ↦ C (w i) * skip b i), wl, last, map_sum, sum_mul,
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [wf, keep, ← skip_mul b₀ i, show fac x = C (t i) * fac z + C (1 - t i) * fac (b₀ i) by
        dsimp only [fac]; rw [he i]; simp only [map_add, map_mul, map_sub, map_one]; ring]
      simp only [map_mul, map_sub, map_one]; ring

-- A prescribed unit vector can be the last column, including when it is already that axis.
private lemma last_column {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Q ∈ orthogonalGroup _ ℝ ∧
      ∀ i, Q i (Fin.last n) = v i := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let x := WithLp.toLp 2 v
  have hn : ‖b (Fin.last n)‖ = ‖x‖ := by
    rw [b.orthonormal.norm_eq_one, EuclideanSpace.norm_eq]
    simp only [x, Real.norm_eq_abs, sq_abs, hv, Real.sqrt_one]
  let L := (ℝ ∙ (b (Fin.last n) - x))ᗮ.reflection
  have hL : L (b (Fin.last n)) = x := Submodule.reflection_sub hn
  refine ⟨L.toMatrix b.toBasis b.toBasis, L.toMatrix_mem_unitaryGroup b b, fun i ↦ ?_⟩
  rw [LinearMap.toMatrix_apply]
  change b.toBasis.repr (L (b (Fin.last n))) i = v i
  rw [hL]; rfl

-- Adjugates equivary under similarity even over a polynomial ring.
private lemma adj_conj {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P V M : Matrix ι ι R) (h₁ : P * V = 1) (h₂ : V * P = 1) :
    (V * M * P).adjugate = V * M.adjugate * P := by
  have aux (U W : Matrix ι ι R) (h : U * W = 1) : U.adjugate = U.det • W := by
    calc
      _ = (U.adjugate * U) * W := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
      _ = _ := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [adjugate_mul_distrib, adjugate_mul_distrib, aux P V h₁, aux V P h₂,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← det_mul, h₁, det_one,
    one_smul, Matrix.mul_assoc]

private lemma corner_charpoly {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (D.submatrix Fin.castSucc Fin.castSucc).charpoly =
      D.charmatrix.adjugate (Fin.last n) (Fin.last n) := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last,
    show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow, one_mul, charpoly]
  congr 1; ext i j : 1
  by_cases h : i = j
  · subst j; simp [submatrix_apply]
  · simp [submatrix_apply, charmatrix_apply_ne, h, Fin.castSucc_injective _ |>.ne h]

-- The characteristic polynomial of the principal block is an average of the polynomials
-- obtained by deleting one diagonal coordinate; the weights are the squared last column.
private lemma compression_poly {n : ℕ} (b : Fin (n + 1) → ℝ)
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hQ : Q ∈ orthogonalGroup _ ℝ) :
    let D := Qᵀ * diagonal b * Q
    (D.submatrix Fin.castSucc Fin.castSucc).charpoly =
      ∑ i, C (Q i (Fin.last n) ^ 2) * skip b i := by
  let D := Qᵀ * diagonal b * Q
  let P := Q.map (C : ℝ →+* ℝ[X])
  let V := Qᵀ.map (C : ℝ →+* ℝ[X])
  have h₁ := (mem_orthogonalGroup_iff _ ℝ).mp hQ
  have h₂ := (mem_orthogonalGroup_iff' _ ℝ).mp hQ
  have pv : P * V = 1 := by
    simpa [P, V, ← Matrix.map_mul] using congrArg (fun M ↦ M.map (C : ℝ →+* ℝ[X])) h₁
  have vp : V * P = 1 := by
    simpa [P, V, ← Matrix.map_mul] using congrArg (fun M ↦ M.map (C : ℝ →+* ℝ[X])) h₂
  have hcomm : diagonal b * Q = Q * D := by
    dsimp [D]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have hd : D.charmatrix = V * (diagonal b).charmatrix * P := by
    rw [Matrix.mul_assoc, show (diagonal b).charmatrix * P = P * D.charmatrix from
      charmatrix_mul_map_C_of_mul_eq_mul hcomm, ← Matrix.mul_assoc, vp, Matrix.one_mul]
  change (D.submatrix Fin.castSucc Fin.castSucc).charpoly = _
  rw [corner_charpoly, hd, adj_conj _ _ _ pv vp, charmatrix_diagonal, adjugate_diagonal]
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, V, P, Matrix.map_apply, transpose_apply, skip_eq, map_pow]
  apply sum_congr rfl; intro i _; ring

-- Extend a change of basis in the leading block by the identity in the border coordinate.
private def liftQ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  of fun i j ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
    (fun r ↦ Fin.lastCases 0 (fun s ↦ W r s) j) i

private lemma lift_orth {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hw : W ∈ orthogonalGroup _ ℝ) :
    liftQ W ∈ orthogonalGroup _ ℝ := by
  apply (mem_orthogonalGroup_iff' _ ℝ).mpr; ext i j
  have hh := (mem_orthogonalGroup_iff' _ ℝ).mp hw
  have hs (r s : Fin n) : (∑ k, W k r * W k s) = if r = s then 1 else 0 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply]
      using congrFun (congrFun hh r) s
  have hl (r : Fin n) := (Fin.castSucc_lt_last r).ne
  have hl' (r : Fin n) := (Fin.castSucc_lt_last r).ne.symm
  refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> refine Fin.lastCases ?_ (fun s ↦ ?_) j
  all_goals simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_castSucc, liftQ, of_apply,
    Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, mul_zero, sum_const_zero, add_zero,
    zero_add, mul_one, Matrix.one_apply, Fin.castSucc_inj, hs, hl, hl', ite_true, ite_false]

private lemma lift_head {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ((liftQ W)ᵀ * D * liftQ W).submatrix Fin.castSucc Fin.castSucc =
      Wᵀ * (D.submatrix Fin.castSucc Fin.castSucc) * W := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_castSucc, liftQ,
    of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, mul_zero, add_zero]

private lemma similar_charpoly {n : ℕ} (D Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q ∈ orthogonalGroup _ ℝ) : (Qᵀ * D * Q).charpoly = D.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff _ ℝ).mp hQ, Matrix.one_mul]

private lemma align {n : ℕ} {G A : Matrix (Fin n) (Fin n) ℝ} (hg : G.IsSymm) (ha : A.IsSymm)
    (hc : G.charpoly = A.charpoly) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ, W ∈ orthogonalGroup _ ℝ ∧ Wᵀ * G * W = A := by
  have hG : G.IsHermitian := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hg.eq
  have hA : A.IsHermitian := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using ha.eq
  let U : Matrix (Fin n) (Fin n) ℝ := hG.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hu : U ∈ orthogonalGroup _ ℝ := hG.eigenvectorUnitary.property
  have hv : V ∈ orthogonalGroup _ ℝ := hA.eigenvectorUnitary.property
  have hvt : Vᵀ ∈ orthogonalGroup _ ℝ := by
    rw [mem_orthogonalGroup_iff', transpose_transpose]; exact (mem_orthogonalGroup_iff _ ℝ).mp hv
  have g : Uᵀ * G * U = diagonal hG.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, U, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hG.conjStarAlgAut_star_eigenvectorUnitary
  have a : A = V * diagonal hA.eigenvalues * Vᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, V, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.spectral_theorem
  refine ⟨U * Vᵀ, mul_mem hu hvt, ?_⟩
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc V, ← Matrix.mul_assoc (V * (Uᵀ * G)),
    Matrix.mul_assoc V, g, (hG.eigenvalues_eq_eigenvalues_iff hA).mpr hc, ← a]

end ConverseInterlacing

/-- **Real symmetric bordering for weakly interlacing spectra.**
Let $A$ be a real symmetric matrix of order $n$ with eigenvalue list $a$, counted with
algebraic multiplicity. If a list $b$ of length $n+1$ satisfies $b_{i+1}\le a_i\le b_i$ for
every $i$, there is a real symmetric matrix of order $n+1$ with leading principal block
exactly $A$ and characteristic polynomial $\prod_j(X-b_j)$. Equal neighboring eigenvalues
and coincidences between the two lists are allowed.

Source: K. Fan and G. Pall, *Imbedding conditions for Hermitian and normal matrices*, Canadian
Journal of Mathematics 9 (1957), 298–304, Theorem 1, (1)–(2), pp. 298–299, and the real
orthogonal case on p. 302 (https://doi.org/10.4153/CJM-1957-036-1). The empty leading block
case is included here. -/
theorem exists_symmetric_border_of_interlacing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ)
    (ha : A.charpoly = ∏ i, (X - C (a i))) (h : ∀ i, b i.succ ≤ a i ∧ a i ≤ b i.castSucc) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, B.IsSymm ∧
      B.submatrix Fin.castSucc Fin.castSucc = A ∧ B.charpoly = ∏ i, (X - C (b i)) := by
  obtain ⟨w, hw, hs, hp⟩ := ConverseInterlacing.extend_weights a b h
  let v (j) := Real.sqrt (w j)
  have hv (j) : v j ^ 2 = w j := Real.sq_sqrt (hw j)
  obtain ⟨Q, hQ, hlast⟩ := ConverseInterlacing.last_column v (by simpa only [hv] using hs)
  let D := Qᵀ * diagonal b * Q
  let G := D.submatrix Fin.castSucc Fin.castSucc
  have hD : D.IsSymm := by
    change (Qᵀ * diagonal b * Q)ᵀ = Qᵀ * diagonal b * Q
    simp [transpose_mul, Matrix.mul_assoc]
  have hG : G.IsSymm := hD.submatrix _
  have poly : G.charpoly = A.charpoly := by
    rw [ha, show (∏ i, (X - C (a i))) = _ from hp]
    simpa only [hlast, hv] using ConverseInterlacing.compression_poly b Q hQ
  obtain ⟨W, hW, align⟩ := ConverseInterlacing.align hG hA poly
  let U := ConverseInterlacing.liftQ W
  refine ⟨Uᵀ * D * U, ?_, (ConverseInterlacing.lift_head W D).trans align, ?_⟩
  · change (Uᵀ * D * U)ᵀ = _; simp [transpose_mul, hD.eq, Matrix.mul_assoc]
  · rw [ConverseInterlacing.similar_charpoly D U (ConverseInterlacing.lift_orth W hW),
      show D.charpoly = (diagonal b).charpoly from ConverseInterlacing.similar_charpoly _ _ hQ,
      charpoly_diagonal]

end Matrix
