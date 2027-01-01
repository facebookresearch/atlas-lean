/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equiangular tight frames from strongly regular graphs

An apex with positive signs borders the graph's sign matrix. The common-neighbor counts make
this bordered matrix satisfy a quadratic equation. After choosing the positive angle, an
affine function of the matrix is a positive multiple of an orthogonal projection. Use the
range eigenvectors of an orthonormal eigenbasis as rows and multiply by the square root
of the nonzero eigenvalue $1+vβ^2$ to obtain the synthesis matrix of the frame.
-/

open Matrix Finset

namespace SimpleGraph.StronglyRegularFrame

/-- **Bordered sign matrix for the graph-to-frame construction.**

For an adjacency matrix $A$, put $2A+I-J$ in the lower right block, put $0$ in the upper
left corner, and fill the border with ones. Thus adjacent old vertices get sign $+1$.

Source: M. Fickus and C. E. Watson, *Detailing the equivalence between real equiangular tight
frames and certain strongly regular graphs*,
[arXiv:1508.07210v1, (6)–(7), p. 6](https://arxiv.org/pdf/1508.07210v1#page=6).
The sign matrix is the coefficient of the angle in (7); this notation is defined here. -/
@[expose] public noncomputable def borderedSeidel {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  let J : Matrix ι ι ℝ := fun _ _ ↦ 1
  fromBlocks 0 (fun _ _ ↦ 1) (fun _ _ ↦ 1) ((2 : ℝ) • A + 1 - J)

/-- **Positive angle for the strongly regular graph frame.**

For a graph on $v>0$ vertices of degree $k$, put $c=2k+1-v$. The specified root of
$v\beta^2-c\beta-1=0$ is $(c+\sqrt{c^2+4v})/(2v)$.

Source: M. Fickus and C. E. Watson, *Detailing the equivalence between real equiangular tight
frames and certain strongly regular graphs*,
[arXiv:1508.07210v1, (14), p. 8](https://arxiv.org/pdf/1508.07210v1#page=8).
This is their positive root. -/
@[expose] public noncomputable def positiveAngle (v k : ℕ) : ℝ :=
  let c := 2 * (k : ℝ) + 1 - v
  (c + Real.sqrt (c ^ 2 + 4 * v)) / (2 * v)

private noncomputable def J (ι κ : Type*) : Matrix ι κ ℝ := fun _ _ ↦ 1
private noncomputable def H {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :=
  (2 : ℝ) • A + 1 - J ι ι
private noncomputable def S {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fromBlocks 0 (J Unit ι) (J ι Unit) (H A)
private def c (v k : ℕ) : ℝ := 2 * (k : ℝ) + 1 - v
private noncomputable def beta (v k : ℕ) : ℝ := (c v k + Real.sqrt ((c v k) ^ 2 + 4 * v)) / (2 * v)
private noncomputable def alpha (v k : ℕ) : ℝ := 1 + v * (beta v k) ^ 2
private noncomputable def gram {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (v k : ℕ) :=
  1 + beta v k • S A

section

variable {ι : Type*} [Fintype ι] {G : SimpleGraph ι} [DecidableRel G.Adj]
variable {v k l mu : ℕ}

/- If the degree is twice the number of common neighbors of nonadjacent vertices,
then twice the number for adjacent vertices is `3k - v - 1`. -/
private theorem srg_param_real (hs : G.IsSRGWith v k l mu) (hk : 0 < k) (hn : k + 1 < v)
    (hmu : k = 2 * mu) : 2 * (l : ℝ) = 3 * (k : ℝ) - v - 1 := by
  have hv : 0 < v := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hs.card ▸ hv : 0 < Fintype.card ι)
  obtain ⟨j, hij⟩ := (G.degree_pos_iff_exists_adj i).mp ((hs.regular i).symm ▸ hk)
  have hl : l < k := by
    rw [← hs.of_adj i j hij, ← hs.regular i]
    exact hij.card_commonNeighbors_lt_degree
  have heq : (2 * (k - l - 1)) * mu = (v - k - 1) * mu := calc
    _ = k * (k - l - 1) := by rw [hmu]; ac_rfl
    _ = _ := SimpleGraph.IsSRGWith.param_eq G hs hv
  have h := Nat.eq_of_mul_eq_mul_right (show 0 < mu by omega) heq
  have hnat : 2 * l + v + 1 = 3 * k := by omega
  have hreal : 2 * (l : ℝ) + v + 1 = 3 * (k : ℝ) := by exact_mod_cast hnat
  linarith

/- Each row of the real adjacency matrix sums to the degree. -/
private theorem srg_adjMatrix_row_sum (hs : G.IsSRGWith v k l mu) (i : ι) :
    ∑ j, G.adjMatrix ℝ i j = (k : ℝ) := by
  simpa only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] using
    (SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) (v := i) hs.regular)

/- The square of the real adjacency matrix in terms of the adjacency, identity,
and all-ones matrices. -/
private theorem srg_adjMatrix_mul_self [DecidableEq ι] (hs : G.IsSRGWith v k l mu) :
    G.adjMatrix ℝ * G.adjMatrix ℝ =
      ((l : ℝ) - mu) • G.adjMatrix ℝ + ((k : ℝ) - mu) • 1 + (mu : ℝ) • J ι ι := by
  have hJ : 1 + G.adjMatrix ℝ + Gᶜ.adjMatrix ℝ = J ι ι := by
    rw [← G.compl_adjMatrix_eq_adjMatrix_compl ℝ]
    exact G.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one ℝ
  rw [← pow_two, hs.matrix_eq, ← hJ]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

end

section

private lemma ones_mul_ones (α β γ : Type*) [Fintype β] :
    J α β * J β γ = (Fintype.card β : ℝ) • J α γ := by
  ext i j
  simp [Matrix.mul_apply, J]

variable {ι : Type*} [Fintype ι] {k : ℕ} {A : Matrix ι ι ℝ}

private lemma mul_ones_of_row_sum (hrow : ∀ i, ∑ j, A i j = (k : ℝ)) (β : Type*) :
    A * J ι β = (k : ℝ) • J ι β := by
  ext i j
  simp [Matrix.mul_apply, J, hrow]

private lemma ones_mul_of_col_sum (hcol : ∀ j, ∑ i, A i j = (k : ℝ)) (β : Type*) :
    J β ι * A = (k : ℝ) • J β ι := by
  ext i j
  simp [Matrix.mul_apply, J, hcol]

variable [DecidableEq ι] {v l mu : ℕ}

/- The bordered matrix satisfies a quadratic identity under the regularity and parameter laws. -/
private theorem border_square (hsym : A.IsSymm) (hcard : Fintype.card ι = v)
    (hrow : ∀ i, ∑ j, A i j = (k : ℝ))
    (hsq : A * A = ((l : ℝ) - mu) • A + ((k : ℝ) - mu) • 1 + (mu : ℝ) • J ι ι)
    (hk : k = 2 * mu) (hl : 2 * (l : ℝ) = 3 * (k : ℝ) - v - 1) :
    S A * S A = c v k • S A + (v : ℝ) • 1 := by
  have hcol (j : ι) : ∑ i, A i j = (k : ℝ) := by
    calc
      ∑ i, A i j = ∑ i, A j i := Finset.sum_congr rfl fun i _ => hsym.apply j i
      _ = (k : ℝ) := hrow j
  have htop : J Unit ι * J ι Unit = (v : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    rw [ones_mul_ones, hcard]
    rfl
  have hright : J Unit ι * H A = c v k • J Unit ι := by
    simp only [H, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      ones_mul_of_col_sum hcol Unit, ones_mul_ones, hcard, c]
    module
  have hleft : H A * J ι Unit = c v k • J ι Unit := by
    simp only [H, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      mul_ones_of_row_sum hrow Unit, ones_mul_ones, hcard, c]
    module
  have hinner : J ι Unit * J Unit ι + H A * H A = c v k • H A + (v : ℝ) • 1 := by
    have hk' : (k : ℝ) = 2 * (mu : ℝ) := by exact_mod_cast hk
    simp only [H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, mul_ones_of_row_sum hrow ι,
      ones_mul_of_col_sum hcol ι, hsq, ones_mul_ones, hcard, Fintype.card_unit, Nat.cast_one,
      one_smul, c]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (l : ℝ) = (3 * (k : ℝ) - v - 1) / 2 by linarith,
      show (mu : ℝ) = (k : ℝ) / 2 by linarith]
    ring
  rw [S, fromBlocks_multiply, ← fromBlocks_one (l := Unit) (m := ι), fromBlocks_smul,
    fromBlocks_smul, fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, smul_zero, zero_add, add_zero, htop, hright,
    hleft, hinner]

end

section

variable {ι : Type*} [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

/- The bordered sign matrix of a simple graph is symmetric. -/
private theorem isSymm_S_adjMatrix : (S (G.adjMatrix ℝ)).IsSymm := by
  apply Matrix.ext
  intro i j
  change S (G.adjMatrix ℝ) j i = S (G.adjMatrix ℝ) i j
  cases i <;> cases j <;> simp [S, J, H, Matrix.one_apply, SimpleGraph.adj_comm, eq_comm]

/- Every diagonal entry of the bordered sign matrix vanishes. -/
private theorem S_adjMatrix_apply_diag (i : Unit ⊕ ι) : S (G.adjMatrix ℝ) i i = 0 := by
  cases i <;> simp [S, H, J]

/- Every off-diagonal entry of the bordered sign matrix has absolute value one. -/
private theorem abs_S_adjMatrix_apply_of_ne (i j : Unit ⊕ ι) (h : i ≠ j) :
    |S (G.adjMatrix ℝ) i j| = 1 := by
  cases i with
  | inl u =>
    cases j with
    | inl w => exact (h (congrArg Sum.inl (Subsingleton.elim u w))).elim
    | inr y => simp [S, J]
  | inr x =>
    cases j with
    | inl w => simp [S, J]
    | inr y =>
      have hxy : x ≠ y := fun e ↦ h (congrArg Sum.inr e)
      by_cases ha : G.Adj x y <;> norm_num [S, H, J, Matrix.one_apply, hxy, ha]

end

section

variable {v k : ℕ}

private theorem abs_c_lt_sqrt (hv : 0 < v) :
    |c v k| < Real.sqrt ((c v k) ^ 2 + 4 * v) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  linarith

/- The root with the positive square-root sign is strictly positive. -/
private theorem beta_pos (hv : 0 < v) : 0 < beta v k := by
  unfold beta
  apply div_pos _ (by positivity)
  linarith [abs_c_lt_sqrt (k := k) hv, neg_le_abs (c v k)]

private theorem sqrt_eq_two_mul_beta_sub (hv : 0 < v) :
    Real.sqrt ((c v k) ^ 2 + 4 * v) = 2 * v * beta v k - c v k := by
  have h := (eq_div_iff (show (2 : ℝ) * v ≠ 0 by positivity)).mp (show
    beta v k = (c v k + Real.sqrt ((c v k) ^ 2 + 4 * v)) / (2 * v) from rfl)
  linarith

/- The positive frame scalar satisfies its defining quadratic equation. -/
private theorem beta_quadratic (hv : 0 < v) : (v : ℝ) * beta v k ^ 2 = 1 + c v k * beta v k := by
  have h := Real.sq_sqrt (show 0 ≤ (c v k) ^ 2 + 4 * v by positivity)
  rw [sqrt_eq_two_mul_beta_sub hv] at h
  apply mul_left_cancel₀ (show (4 : ℝ) * v ≠ 0 by positivity)
  linear_combination h

/- No other positive real number solves the frame scalar equation. -/
private theorem eq_beta_of_pos_of_quadratic (hv : 0 < v) {x : ℝ} (hx : 0 < x)
    (hq : (v : ℝ) * x ^ 2 = 1 + c v k * x) : x = beta v k := by
  have hb := beta_pos (k := k) hv
  have h : (x - beta v k) * (v * x * beta v k + 1) = 0 := by
    linear_combination beta v k * hq - x * beta_quadratic (k := k) hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))

/- The trace scale is strictly larger than one. -/
private theorem one_lt_alpha (hv : 0 < v) : 1 < alpha v k := by
  have hb := beta_pos (k := k) hv
  unfold alpha
  exact lt_add_of_pos_right _ (by positivity)

/- The trace scale is affine in the positive root. -/
private theorem alpha_eq_two_add_c_mul_beta (hv : 0 < v) : alpha v k = 2 + c v k * beta v k := by
  unfold alpha
  linarith [beta_quadratic (k := k) hv]

/- The trace determines the dimension; the numerator in the correction term is `-c v k`. -/
private theorem dimension_eq_of_trace {m : ℕ} (hv : 0 < v)
    (htrace : (m : ℝ) * alpha v k = (v : ℝ) + 1) :
    (m : ℝ) = ((v : ℝ) + 1) / 2 * (1 + (-(c v k)) / Real.sqrt ((c v k) ^ 2 + 4 * v)) := by
  let s := Real.sqrt ((c v k) ^ 2 + 4 * v)
  have hs : 0 < s := (abs_nonneg (c v k)).trans_lt (abs_c_lt_sqrt hv)
  have hsβ : s = 2 * v * beta v k - c v k := sqrt_eq_two_mul_beta_sub hv
  have hα : beta v k * s = alpha v k := by
    rw [hsβ, alpha]
    linear_combination beta_quadratic (k := k) hv
  have hβ : beta v k * (s - c v k) = 2 := by
    rw [hsβ]
    linear_combination 2 * beta_quadratic (k := k) hv
  have h : alpha v k * (s - c v k) = 2 * s := by
    rw [← hα]
    linear_combination s * hβ
  calc
    (m : ℝ) = m * (2 * s) / (2 * s) := by field_simp
    _ = (m * alpha v k) * (s - c v k) / (2 * s) := by rw [mul_assoc (m : ℝ), h]
    _ = ((v : ℝ) + 1) / 2 * (1 + (-c v k) / s) := by
      rw [htrace]
      field_simp [hs.ne']
      ring

/- The positive root is the Welch expression at the dimension determined by the trace. -/
private theorem beta_eq_welch_of_trace {m : ℕ} (hv : 0 < v) (hm : 0 < m)
    (htrace : (m : ℝ) * alpha v k = (v : ℝ) + 1) :
    beta v k = Real.sqrt (((v : ℝ) + 1 - m) / ((m : ℝ) * v)) := by
  have hsq : ((v : ℝ) + 1 - m) / ((m : ℝ) * v) = beta v k ^ 2 := by
    apply (div_eq_iff (by positivity)).2
    rw [← htrace, alpha]
    ring
  rw [hsq, Real.sqrt_sq (beta_pos hv).le]

end

section

/- The columns on which `l` equals `α`, transposed and scaled by `√α`, give a
factor of `U * diagonal l * Uᵀ` whose rows are orthogonal with squared norm `α`. -/
private theorem restricted_synthesis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (l : ι → ℝ) (α : ℝ) (hα : 0 < α)
    (hU : Uᵀ * U = 1) (hl : ∀ i, l i = 0 ∨ l i = α) :
    ∃ (m : ℕ) (V : Matrix (Fin m) ι ℝ),
      Vᵀ * V = U * diagonal l * Uᵀ ∧ V * Vᵀ = α • 1 := by
  classical
  let s := univ.filter (fun k ↦ l k = α)
  let e : Fin s.card ≃ s := s.equivFin.symm
  let col : Fin s.card → ι := fun a ↦ (e a).val
  let W : Matrix (Fin s.card) ι ℝ := Uᵀ.submatrix col id
  refine ⟨s.card, Real.sqrt α • W, ?_⟩
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hα.le]
  constructor
  · ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply]
    simp only [W, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal]
    calc
      α * (∑ a, U i (col a) * U j (col a)) = α * ∑ k : s, U i k * U j k :=
        congrArg (α * ·) (e.sum_comp fun k : s ↦ U i k * U j k)
      _ = ∑ k, U i k * l k * U j k := by
        rw [Finset.sum_coe_sort s (fun k ↦ U i k * U j k)]
        simp only [s, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rw [hk]; ring
        · simp [(hl k).resolve_right hk]
  · suffices hW : W * Wᵀ = 1 by rw [hW]
    change Uᵀ.submatrix col (Equiv.refl ι) * U.submatrix (Equiv.refl ι) col = 1
    rw [Matrix.submatrix_mul_equiv, hU]
    exact Matrix.submatrix_one col (Subtype.val_injective.comp e.injective)

end

section

/- A real symmetric matrix satisfying `G * G = α • G` has a tight Gram factor.
Select the rows of the eigenbasis transpose on the nonzero eigenspace. -/
private theorem exists_tight_factor {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℝ) (α : ℝ) (hG : G.IsSymm) (hsq : G * G = α • G) (hα : 0 < α) :
    ∃ (m : ℕ) (V : Matrix (Fin m) ι ℝ), Vᵀ * V = G ∧ V * Vᵀ = α • 1 := by
  classical
  have hHerm : G.IsHermitian := isHermitian_iff_isSymm.mpr hG
  let U : Matrix ι ι ℝ := hHerm.eigenvectorUnitary
  let l := hHerm.eigenvalues
  have hU₁ : Uᵀ * U = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hdiag : G = U * diagonal l * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hHerm.spectral_theorem
  -- Conjugation carries the quadratic identity to the eigenvalue diagonal.
  let e := Unitary.conjStarAlgAut ℝ _ (star hHerm.eigenvectorUnitary)
  have he : e G = diagonal l := hHerm.conjStarAlgAut_star_eigenvectorUnitary
  have hD : diagonal l * diagonal l = α • diagonal l := by
    simpa only [map_mul, map_smul, he] using congrArg e hsq
  have hl (i : ι) : l i = 0 ∨ l i = α := by
    have hi : l i * l i = α * l i := by
      rw [diagonal_mul_diagonal] at hD
      have hii := congrArg (fun M : Matrix ι ι ℝ ↦ M i i) hD
      change diagonal (fun j ↦ l j * l j) i i = α * diagonal l i i at hii
      simpa only [diagonal_apply_eq] using hii
    exact (mul_eq_zero.mp (show l i * (l i - α) = 0 by linarith only [hi])).imp_right
      sub_eq_zero.mp
  obtain ⟨m, V, hGram, hTight⟩ := restricted_synthesis U l α hα hU₁ hl
  exact ⟨m, V, hGram.trans hdiag.symm, hTight⟩

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v k : ℕ} {A : Matrix ι ι ℝ}

omit [Fintype ι] in
private theorem gram_symm (hs : (S A).IsSymm) : (gram A v k).IsSymm := by
  exact Matrix.isSymm_one.add (hs.smul _)

private theorem gram_square (hv : 0 < v) (hS : S A * S A = c v k • S A + (v : ℝ) • 1) :
    gram A v k * gram A v k = alpha v k • gram A v k := by
  simp only [gram, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hS, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have ha := alpha_eq_two_add_c_mul_beta (k := k) hv
  have hd : 1 + v * beta v k ^ 2 = alpha v k := rfl
  linear_combination ((1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) i j) * hd - beta v k * S A i j * ha

omit [Fintype ι] in
private theorem gram_diagonal (hd : ∀ i, S A i i = 0) (i : Unit ⊕ ι) :
    gram A v k i i = 1 := by simp [gram, hd]

omit [Fintype ι] in
private theorem gram_angle (hv : 0 < v) (hs : ∀ i j, i ≠ j → |S A i j| = 1)
    {i j : Unit ⊕ ι} (hij : i ≠ j) : |gram A v k i j| = beta v k := by
  simp [gram, Matrix.one_apply_ne hij, abs_mul, hs i j hij, abs_of_pos (beta_pos hv)]

private theorem synthesis_trace {κ : Type*} [Fintype κ] {m : ℕ}
    (V : Matrix (Fin m) κ ℝ) {a : ℝ} (ht : V * Vᵀ = a • 1) (hd : ∀ i, (Vᵀ * V) i i = 1) :
    (m : ℝ) * a = Fintype.card κ := by
  have hg : (Vᵀ * V).trace = Fintype.card κ := by simp [Matrix.trace, Matrix.diag, hd]
  rwa [Matrix.trace_mul_comm, ht, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    mul_comm] at hg

end

section

/- A tight factor with positive frame bound has as many rows as its Gram matrix has rank. -/
private theorem rank_eq_of_tight_factor {ι : Type*} [Fintype ι] {m : ℕ} {α : ℝ}
    (W : Matrix (Fin m) ι ℝ) (G : Matrix ι ι ℝ) (hα : 0 < α)
    (h : W * Wᵀ = α • 1) (g : Wᵀ * W = G) : G.rank = m := by
  rw [← g, rank_transpose_mul_self, ← rank_self_mul_transpose W, h,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hα.ne'),
    rank_one, Fintype.card_fin]

end

section

/- Any tight realization with positive angle of the bordered sign matrix has angle `beta v k`
    and satisfies the trace equation for its dimension. -/
private theorem angle_dimension_of_realization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v k m' : ℕ} (hcard : Fintype.card ι = v) (hv : 0 < v) (A : Matrix ι ι ℝ)
    (hS : S A * S A = c v k • S A + (v : ℝ) • 1) (hdiag : ∀ i, S A i i = 0)
    {x t : ℝ} (hx : 0 < x) (W : Matrix (Fin m') (Unit ⊕ ι) ℝ)
    (hgram : Wᵀ * W = 1 + x • S A) (htight : W * Wᵀ = t • 1) :
    x = beta v k ∧ (m' : ℝ) * alpha v k = (v : ℝ) + 1 := by
  have hsq : (1 + x • S A) * (1 + x • S A) = t • (1 + x • S A) := by
    rw [← hgram]
    calc
      Wᵀ * W * (Wᵀ * W) = Wᵀ * (W * Wᵀ) * W := by simp only [Matrix.mul_assoc]
      _ = t • (Wᵀ * W) := by rw [htight, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, hS] at hsq
  let a : Unit ⊕ ι := Sum.inl ()
  have hd := congrArg (fun B : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ ↦ B a a) hsq
  simp only [smul_add, Matrix.add_apply, one_apply_eq, Matrix.smul_apply, hdiag, smul_eq_mul,
    mul_zero, add_zero, mul_one, zero_add] at hd
  have htd : t = 1 + v * x ^ 2 := by nlinarith only [hd]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hcard ▸ hv : 0 < Fintype.card ι)
  have hb := congrArg (fun B : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ ↦ B a (.inr i)) hsq
  have hab : S A a (.inr i) = 1 := rfl
  simp only [smul_add, Matrix.add_apply, ne_eq, reduceCtorEq, not_false_eq_true, one_apply_ne,
    Matrix.smul_apply, hab, smul_eq_mul, mul_one, zero_add, mul_zero, add_zero, a] at hb
  have htb : t = 2 + c v k * x := by
    apply mul_right_cancel₀ hx.ne'
    nlinarith only [hb]
  have hangle : x = beta v k := eq_beta_of_pos_of_quadratic hv hx (by linarith [htd, htb])
  refine ⟨hangle, ?_⟩
  have hscale : t = alpha v k := by simpa only [hangle, alpha] using htd
  have htrS : (S A).trace = 0 := by simp [Matrix.trace, Matrix.diag, hdiag]
  have htr := Matrix.trace_mul_comm W Wᵀ
  rw [htight, hgram] at htr
  simpa [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, htrS, hscale, Fintype.card_sum,
    hcard, add_comm, mul_comm] using htr

end

/-- **Equiangular tight frames from strongly regular graphs of degree twice μ.**

Let a nontrivial strongly regular graph have $v$ vertices, degree $k$, and $\mu=k/2$ common
neighbors for each distinct nonadjacent pair. Write $B$ for its bordered sign matrix,
$d=v-2k-1$, and $b$ for the positive root of $vb^2+db-1=0$. There are $v+1$ unit vectors
in $\mathbb R^m$ with Gram matrix $I+bB$, common absolute inner product $b$, and frame
operator $(1+vb^2)I$. The dimension and the angle satisfy
$$m=\frac{v+1}{2}\left(1+\frac{d}{\sqrt{d^2+4v}}\right),\qquad
b=\sqrt{\frac{v+1-m}{mv}}.$$
Any tight realization of this sign pattern with positive angle has the same angle and dimension.

Source: M. Fickus and C. E. Watson, *Detailing the equivalence between real equiangular tight
frames and certain strongly regular graphs*,
[arXiv:1508.07210v1](https://arxiv.org/abs/1508.07210v1),
(7), p. 6, (11)–(16), pp. 7–8, and Theorem 3.2, p. 8. -/
public theorem exists_equiangular_tight_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {v k l μ : ℕ} (hs : G.IsSRGWith v k l μ)
    (hk : 0 < k) (hn : k + 1 < v) (hμ : k = 2 * μ) :
    let B := borderedSeidel (G.adjMatrix ℝ)
    let b := positiveAngle v k
    let a := 1 + (v : ℝ) * b ^ 2
    let d := (v : ℝ) - 2 * k - 1
    ∃ (m : ℕ) (Φ : Matrix (Fin m) (Unit ⊕ ι) ℝ),
      Φᵀ * Φ = 1 + b • B ∧ Φ * Φᵀ = a • 1 ∧ 0 < m ∧ 0 < b ∧
      (∀ i, ∑ r, Φ r i ^ 2 = 1) ∧ (∀ i j, i ≠ j → |∑ r, Φ r i * Φ r j| = b) ∧
      (m : ℝ) * a = (v : ℝ) + 1 ∧ (1 + b • B).rank = m ∧
      (m : ℝ) = ((v : ℝ) + 1) / 2 * (1 + d / Real.sqrt (d ^ 2 + 4 * v)) ∧
      b = Real.sqrt (((v : ℝ) + 1 - m) / ((m : ℝ) * v)) ∧
      (∀ {x t : ℝ} {m' : ℕ} (W : Matrix (Fin m') (Unit ⊕ ι) ℝ), 0 < x →
        Wᵀ * W = 1 + x • B → W * Wᵀ = t • 1 → x = b ∧ m' = m) := by
  let A := G.adjMatrix ℝ
  have hv : 0 < v := by omega
  have ha := lt_trans zero_lt_one (one_lt_alpha (k := k) hv)
  have hS := border_square G.isSymm_adjMatrix hs.card (srg_adjMatrix_row_sum hs)
    (srg_adjMatrix_mul_self hs) hμ (srg_param_real hs hk hn hμ)
  obtain ⟨m, V, hg, ht⟩ := exists_tight_factor (gram A v k) (alpha v k)
    (gram_symm (isSymm_S_adjMatrix G)) (gram_square hv hS) ha
  have hd (i : Unit ⊕ ι) : (Vᵀ * V) i i = 1 := by
    rw [hg]; exact gram_diagonal (S_adjMatrix_apply_diag G) i
  have htr := synthesis_trace V ht hd
  rw [Fintype.card_sum, Fintype.card_unit, hs.card, Nat.cast_add, Nat.cast_one, add_comm] at htr
  have hm : 0 < m := by
    by_contra! h
    simp only [Nat.le_zero.mp h, Nat.cast_zero, zero_mul] at htr
    linarith [Nat.cast_nonneg (α := ℝ) v]
  refine ⟨m, V, hg, ht, hm, beta_pos hv, ?_, ?_, htr, ?_, ?_, beta_eq_welch_of_trace hv hm htr, ?_⟩
  · intro i
    simpa only [sq, Matrix.mul_apply, Matrix.transpose_apply] using hd i
  · intro i j hij
    have e := gram_angle (A := A) hv (abs_S_adjMatrix_apply_of_ne G) (k := k) hij
    rw [← hg] at e
    exact e
  · exact rank_eq_of_tight_factor V _ ha ht hg
  · have ed : (v : ℝ) - 2 * k - 1 = -c v k := by unfold c; ring
    rw [ed, neg_sq]
    exact dimension_eq_of_trace hv htr
  · intro x t m' W hx hw ht'
    obtain ⟨he, hr⟩ := angle_dimension_of_realization hs.card hv A hS (S_adjMatrix_apply_diag G)
      hx W hw ht'
    refine ⟨he, ?_⟩
    exact_mod_cast mul_right_cancel₀ ha.ne' (hr.trans htr.symm)

end SimpleGraph.StronglyRegularFrame
