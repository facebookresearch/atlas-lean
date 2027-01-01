/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.GramSchmidtSizeReduction

/-!
# One step of lattice basis reduction

For a real matrix `M` and an integer matrix `U`, `latBasis M U` is the family `k ↦ M u_k` given by
the columns `u_k` of `U`, a basis when `det M ≠ 0` and `det U ≠ 0` (`linearIndependent_latBasis`).
Let `v` be its Gram–Schmidt vectors. One reduction step replaces `U` by `U E` with `E` upper
triangular with unit diagonal such that `|⟪v_j, M (U E)_k⟫| ≤ ‖v_j‖² / 2` for `j < k` (a size
reduction), and then swaps two adjacent columns where the ratio condition `‖v_j‖² ≤ 2 ‖v_{j+1}‖²`
fails.

## Main results

* `step_spec`: when `det M ≠ 0` and `det U = ±1`, the step keeps `det U = ±1`, divides the potential
  `∏ ‖v_l‖^{2 (N - l)}` by at least `4/3`, and keeps every upper bound `B` on the squared
  Gram–Schmidt norms; the squared norms of the new vectors `M u_k` are at most `N B`.
* `norm_sq_gramSchmidt_ge`: when `det M ≠ 0`, `det U = ±1` and `B` is an upper bound on the squared
  Gram–Schmidt norms, these squared norms are at least `det(M)² / B^(N - 1)`.
-/

@[expose] public section

namespace MathlibExt.LatticeReduction

open InnerProductSpace Submodule Matrix

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {N : ℕ}

/-- **Vectors of a matrix and integer columns.** For a real $N \times N$ matrix $M$ and an integer
$N \times N$ matrix $U$ with columns $u_0, \dots, u_{N-1}$, the family $k \mapsto M u_k$ of vectors
of $\mathbb{R}^N$. -/
noncomputable def latBasis (M : Matrix (Fin N) (Fin N) ℝ) (U : Matrix (Fin N) (Fin N) ℤ) :
    Fin N → EuclideanSpace ℝ (Fin N) :=
  fun k => WithLp.toLp 2 (M *ᵥ fun i => (U i k : ℝ))

/-- **Potential of a family.** For vectors $b_0, \dots, b_{N-1}$ of $\mathbb{R}^N$ with Gram–Schmidt
vectors $v_0, \dots, v_{N-1}$, the real number $\prod_{l < N} \|v_l\|^{2 (N - l)}$. -/
noncomputable def lllPot (b : Fin N → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ l : Fin N, (‖gramSchmidt ℝ b l‖ ^ 2) ^ (N - l.val)

private theorem matrix_latBasis (M : Matrix (Fin N) (Fin N) ℝ) (U : Matrix (Fin N) (Fin N) ℤ) :
    (Matrix.of fun i j => latBasis M U j i) = M * U.map fun z => (z : ℝ) := by
  ext i j
  simp [latBasis, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- **Vectors of invertible matrices are independent.** For a real $N \times N$ matrix $M$ and an
integer $N \times N$ matrix $U$ with columns $u_0, \dots, u_{N-1}$, if $\det M \ne 0$ and
$\det U \ne 0$, then the vectors $M u_0, \dots, M u_{N-1}$ are linearly independent. -/
theorem linearIndependent_latBasis {M : Matrix (Fin N) (Fin N) ℝ} {U : Matrix (Fin N) (Fin N) ℤ}
    (hM : M.det ≠ 0) (hU : U.det ≠ 0) : LinearIndependent ℝ (latBasis M U) := by
  have hdet : (M * U.map fun z => (z : ℝ)).det ≠ 0 := by
    rw [Matrix.det_mul, ← Int.cast_det]
    exact mul_ne_zero hM (by exact_mod_cast hU)
  have hli : LinearIndependent ℝ (M * U.map fun z => (z : ℝ)).col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have h := hli.map' (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap
    (LinearEquiv.ker _)
  convert h using 1
  funext k
  rw [← matrix_latBasis]
  rfl

private theorem prod_norm_gramSchmidt_latBasis {M : Matrix (Fin N) (Fin N) ℝ}
    {U : Matrix (Fin N) (Fin N) ℤ} (hM : M.det ≠ 0) (hU : U.det ≠ 0) :
    ∏ l, ‖gramSchmidt ℝ (latBasis M U) l‖ = |M.det| * |(U.det : ℝ)| := by
  rw [prod_norm_gramSchmidt_eq_abs_det _ (linearIndependent_latBasis hM hU), matrix_latBasis,
    Matrix.det_mul, abs_mul, ← Int.cast_det]

/-- **Lower bound on Gram–Schmidt norms.** Let $M$ be a real $N \times N$ matrix with
$\det M \ne 0$, $U$ an integer $N \times N$ matrix with columns $u_0, \dots, u_{N-1}$ and
$\det U = \pm 1$, and $v_0, \dots, v_{N-1}$ the Gram–Schmidt vectors of the family
$M u_0, \dots, M u_{N-1}$. If $B$ is a real number with $\|v_l\|^2 \le B$ for every $l$, then
$\|v_i\|^2 \ge \det(M)^2 / B^{N-1}$ for every $i < N$. -/
theorem norm_sq_gramSchmidt_ge {M : Matrix (Fin N) (Fin N) ℝ} {U : Matrix (Fin N) (Fin N) ℤ}
    (hM : M.det ≠ 0) (hU : U.det = 1 ∨ U.det = -1) {B : ℝ}
    (hB : ∀ l, ‖gramSchmidt ℝ (latBasis M U) l‖ ^ 2 ≤ B) (i : Fin N) :
    M.det ^ 2 / B ^ (N - 1) ≤ ‖gramSchmidt ℝ (latBasis M U) i‖ ^ 2 := by
  have hU0 : U.det ≠ 0 := by rcases hU with h | h <;> rw [h] <;> decide
  have hUa : |(U.det : ℝ)| = 1 := by rcases hU with h | h <;> simp [h]
  have hprod := prod_norm_gramSchmidt_latBasis hM hU0
  rw [hUa, mul_one] at hprod
  set x : Fin N → ℝ := fun l => ‖gramSchmidt ℝ (latBasis M U) l‖ ^ 2 with hx
  have hxprod : ∏ l, x l = M.det ^ 2 := by
    simp only [hx]
    rw [Finset.prod_pow, hprod, sq_abs]
  have hpos : ∀ l, 0 < x l := by
    intro l
    have := gramSchmidt_ne_zero l (linearIndependent_latBasis hM hU0)
    simp only [hx]
    positivity
  have hBpos : 0 < B := lt_of_lt_of_le (hpos i) (hB i)
  have hrest : ∏ l ∈ Finset.univ.erase i, x l ≤ B ^ (N - 1) := by
    calc ∏ l ∈ Finset.univ.erase i, x l ≤ ∏ _l ∈ Finset.univ.erase i, B :=
          Finset.prod_le_prod₀ (fun l _ => le_of_lt (hpos l)) (fun l _ => hB l)
      _ = B ^ (N - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin]
  have hsplit := Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)
  rw [hxprod] at hsplit
  rw [div_le_iff₀ (pow_pos hBpos _), ← hsplit]
  exact mul_le_mul_of_nonneg_left hrest (le_of_lt (hpos i))

private theorem prod_pow_swap (x y : Fin N → ℝ) (e : Fin N → ℕ) {a c : Fin N} (hac : a ≠ c)
    (he : e a = e c + 1) (hrest : ∀ l, l ≠ a → l ≠ c → y l = x l) (hprod : y a * y c = x a * x c)
    (hxa : x a ≠ 0) : ∏ l, y l ^ e l = (y a / x a) * ∏ l, x l ^ e l := by
  have hc : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ hc, ← Finset.mul_prod_erase Finset.univ (fun l => x l ^ e l)
      (Finset.mem_univ a), ← Finset.mul_prod_erase _ (fun l => x l ^ e l) hc]
  have hR : ∏ l ∈ (Finset.univ.erase a).erase c, y l ^ e l =
      ∏ l ∈ (Finset.univ.erase a).erase c, x l ^ e l := by
    refine Finset.prod_congr rfl fun l hl => ?_
    have h1 : l ≠ c := (Finset.mem_erase.mp hl).1
    have h2 : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    rw [hrest l h2 h1]
  rw [hR, he, pow_succ, pow_succ]
  have hy : y a ^ e c * y a * (y c ^ e c) = y a * (y a * y c) ^ e c := by ring
  have hx : x a ^ e c * x a * (x c ^ e c) = x a * (x a * x c) ^ e c := by ring
  calc y a ^ e c * y a * (y c ^ e c * ∏ l ∈ (Finset.univ.erase a).erase c, x l ^ e l)
      = (y a ^ e c * y a * (y c ^ e c)) * ∏ l ∈ (Finset.univ.erase a).erase c, x l ^ e l := by
        ring
    _ = y a * (x a * x c) ^ e c * ∏ l ∈ (Finset.univ.erase a).erase c, x l ^ e l := by
        rw [hy, hprod]
    _ = y a / x a * (x a ^ e c * x a * (x c ^ e c * ∏ l ∈ (Finset.univ.erase a).erase c,
          x l ^ e l)) := by
        field_simp
        ring

/-- **Integer combinations of the vectors.** For a real $N \times N$ matrix $M$, integer
$N \times N$ matrices $U$ and $E$, where $U$ has columns $u_0, \dots, u_{N-1}$, and $k < N$, the
product of $M$ with column $k$ of $U E$ is $\sum_{l < N} E_{lk} M u_l$. -/
theorem latBasis_mul (M : Matrix (Fin N) (Fin N) ℝ) (U E : Matrix (Fin N) (Fin N) ℤ) (k : Fin N) :
    latBasis M (U * E) k = ∑ l, (E l k : ℝ) • latBasis M U l := by
  apply WithLp.ofLp_injective 2
  funext i
  simp only [latBasis, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

variable {n : ℕ}

/-- **One reduction step.** Let $M$ be a real matrix of size $n + 1$ with $\det M \ne 0$, $U$ an
integer matrix of size $n + 1$ with $\det U = \pm 1$, and $E$ an upper triangular integer matrix of
size $n + 1$ with unit diagonal. Let $v_0, \dots, v_n$ be the Gram–Schmidt vectors of the family
$k \mapsto M u_k$ given by the columns $u_k$ of $U$, and let $B$ be a real number and $j < n$.
Suppose that $|\langle v_i, M (U E)_k \rangle| \le \|v_i\|^2 / 2$ for all $i < k$, where $(U E)_k$
is column $k$ of $U E$, that $\|v_l\|^2 \le B$ for every $l$, and that
$2 \|v_{j+1}\|^2 < \|v_j\|^2$. Let $U''$ be $U E$ with columns $j$ and $j + 1$ swapped. Then
$\det U'' = \pm 1$, the potential of the family given by $U''$ is at most $3/4$ of that of the
family given by $U$, the Gram–Schmidt vectors of the family given by $U''$ have squared norm at most
$B$, and its vectors have squared norm at most $(n + 1) B$. Here the potential of a family with
Gram–Schmidt vectors $w_0, \dots, w_n$ is $\prod_{l \le n} \|w_l\|^{2 (n + 1 - l)}$. -/
theorem step_spec {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.det ≠ 0)
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hU : U.det = 1 ∨ U.det = -1)
    {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hEut : E.IsUpperTriangular)
    (hEdiag : ∀ k, E k k = 1)
    (hsr : ∀ k j : Fin (n + 1), j < k →
      |⟪gramSchmidt ℝ (latBasis M U) j, latBasis M (U * E) k⟫| ≤
        ‖gramSchmidt ℝ (latBasis M U) j‖ ^ 2 / 2)
    {B : ℝ} (hB : ∀ l, ‖gramSchmidt ℝ (latBasis M U) l‖ ^ 2 ≤ B) (j : Fin n)
    (hviol : 2 * ‖gramSchmidt ℝ (latBasis M U) j.succ‖ ^ 2 <
      ‖gramSchmidt ℝ (latBasis M U) j.castSucc‖ ^ 2) :
    let U'' := (U * E).submatrix id (Equiv.swap j.castSucc j.succ)
    (U''.det = 1 ∨ U''.det = -1) ∧
      lllPot (latBasis M U'') ≤ 3 / 4 * lllPot (latBasis M U) ∧
      (∀ l, ‖gramSchmidt ℝ (latBasis M U'') l‖ ^ 2 ≤ B) ∧
      ∀ k, ‖latBasis M U'' k‖ ^ 2 ≤ (n + 1) * B := by
  intro U''
  set a := j.castSucc
  set c := j.succ
  have hac : a ≠ c := ne_of_lt Fin.castSucc_lt_succ
  have hU0 : U.det ≠ 0 := by rcases hU with h | h <;> rw [h] <;> decide
  -- determinants
  have hEdet : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hEut]
    simp [hEdiag]
  have hU''det : U''.det = -U.det := by
    simp only [U'']
    rw [Matrix.det_permute', Matrix.det_mul, hEdet, mul_one, Equiv.Perm.sign_swap hac]
    simp
  have hU'' : U''.det = 1 ∨ U''.det = -1 := by
    rw [hU''det]
    rcases hU with h | h <;> simp [h]
  have hU''0 : U''.det ≠ 0 := by rcases hU'' with h | h <;> rw [h] <;> decide
  have hU'0 : (U * E).det ≠ 0 := by rw [Matrix.det_mul, hEdet, mul_one]; exact hU0
  set b := latBasis M U
  set b' := latBasis M (U * E)
  have hb'' : latBasis M U'' = b' ∘ Equiv.swap a c := by
    funext k
    rfl
  -- the size reduction keeps the Gram–Schmidt vectors
  have hgs' : gramSchmidt ℝ b' = gramSchmidt ℝ b := by
    refine gramSchmidt_eq_of_sub_mem_span fun k => ?_
    have hexp : b' k = ∑ l, (E l k : ℝ) • b l := latBasis_mul M U E k
    have hsplit : b' k - b k = ∑ l ∈ Finset.Iio k, (E l k : ℝ) • b l := by
      rw [hexp, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => l < k)]
      have h1 : ∑ l ∈ Finset.univ.filter (fun l => ¬l < k), (E l k : ℝ) • b l = b k := by
        rw [Finset.sum_eq_single k]
        · simp [hEdiag]
        · intro l hl hlk
          have hlt : k < l := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hl).2)
            (Ne.symm hlk)
          simp [hEut hlt]
        · simp
      rw [h1, add_sub_cancel_right]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext l
      simp
    rw [hsplit]
    exact sum_mem fun l hl => smul_mem _ _ (subset_span ⟨l, by simpa using hl, rfl⟩)
  have hli' : LinearIndependent ℝ b' := linearIndependent_latBasis hM hU'0
  have hli : LinearIndependent ℝ b := linearIndependent_latBasis hM hU0
  have hli'' : LinearIndependent ℝ (latBasis M U'') := linearIndependent_latBasis hM hU''0
  set v := gramSchmidt ℝ b
  set w := gramSchmidt ℝ (latBasis M U'')
  have hvpos : ∀ l, 0 < ‖v l‖ ^ 2 := by
    intro l
    have := gramSchmidt_ne_zero l hli
    positivity
  have hwpos : ∀ l, 0 < ‖w l‖ ^ 2 := by
    intro l
    have := gramSchmidt_ne_zero l hli''
    positivity
  -- the Gram–Schmidt vectors after the swap
  have hrest : ∀ l, l ≠ a → l ≠ c → ‖w l‖ ^ 2 = ‖v l‖ ^ 2 := by
    intro l h1 h2
    have : w l = v l := by
      simp only [w, v, hb'']
      rcases lt_or_gt_of_ne h1 with h | h
      · rw [gramSchmidt_swap_of_lt b' j h, hgs']
      · have hcl : c < l := by
          have : a.val < l.val := h
          have hne : c.val ≠ l.val := fun e => h2 (Fin.ext e.symm)
          change c.val < l.val
          simp only [c, a, Fin.val_succ, Fin.val_castSucc] at this hne ⊢
          omega
        rw [gramSchmidt_swap_of_succ_lt b' j hcl, hgs']
    rw [this]
  have hwa : ‖w a‖ ^ 2 = ‖v c‖ ^ 2 + ⟪v a, b' c⟫ ^ 2 / ‖v a‖ ^ 2 := by
    simp only [w, v, hb'']
    rw [norm_sq_gramSchmidt_swap_castSucc b' j, hgs']
  have hsrac : ⟪v a, b' c⟫ ^ 2 / ‖v a‖ ^ 2 ≤ ‖v a‖ ^ 2 / 4 := by
    have h := hsr c a Fin.castSucc_lt_succ
    rw [div_le_iff₀ (hvpos a)]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h2
    nlinarith
  have hwa_lt : ‖w a‖ ^ 2 < 3 / 4 * ‖v a‖ ^ 2 := by
    rw [hwa]
    linarith
  have hwa_ge : ‖v c‖ ^ 2 ≤ ‖w a‖ ^ 2 := by
    rw [hwa]
    have : 0 ≤ ⟪v a, b' c⟫ ^ 2 / ‖v a‖ ^ 2 := by positivity
    linarith
  -- the product of the two changed norms is unchanged
  have hprod : ‖w a‖ ^ 2 * ‖w c‖ ^ 2 = ‖v a‖ ^ 2 * ‖v c‖ ^ 2 := by
    have hp1 := prod_norm_gramSchmidt_latBasis hM hU''0
    have hp2 := prod_norm_gramSchmidt_latBasis hM hU0
    have habs : |(U''.det : ℝ)| = |(U.det : ℝ)| := by rw [hU''det]; simp
    rw [habs, ← hp2] at hp1
    have hca : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ hca, ← Finset.mul_prod_erase Finset.univ
        (fun l => ‖gramSchmidt ℝ b l‖) (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ (fun l => ‖gramSchmidt ℝ b l‖) hca] at hp1
    have hR : ∏ l ∈ (Finset.univ.erase a).erase c, ‖gramSchmidt ℝ (latBasis M U'') l‖ =
        ∏ l ∈ (Finset.univ.erase a).erase c, ‖gramSchmidt ℝ b l‖ := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have h1 : l ≠ c := (Finset.mem_erase.mp hl).1
      have h2 : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have := hrest l h2 h1
      have hn := norm_nonneg (w l)
      have hm := norm_nonneg (v l)
      nlinarith [sq_nonneg (‖w l‖ - ‖v l‖), sq_nonneg (‖w l‖ + ‖v l‖)]
    rw [hR] at hp1
    have hRpos : 0 < ∏ l ∈ (Finset.univ.erase a).erase c, ‖gramSchmidt ℝ b l‖ :=
      Finset.prod_pos fun l _ => norm_pos_iff.mpr (gramSchmidt_ne_zero l hli)
    have h := mul_right_cancel₀ (ne_of_gt hRpos) (by linarith [hp1] :
      ‖w a‖ * ‖w c‖ * ∏ l ∈ (Finset.univ.erase a).erase c, ‖gramSchmidt ℝ b l‖ =
        ‖v a‖ * ‖v c‖ * ∏ l ∈ (Finset.univ.erase a).erase c, ‖gramSchmidt ℝ b l‖)
    have := congrArg (· ^ 2) h
    nlinarith [this]
  refine ⟨hU'', ?_, ?_, ?_⟩
  · -- the potential
    have he : (n + 1) - a.val = ((n + 1) - c.val) + 1 := by
      simp only [a, c, Fin.val_succ, Fin.val_castSucc]
      omega
    have key := prod_pow_swap (fun l => ‖v l‖ ^ 2) (fun l => ‖w l‖ ^ 2)
      (fun l : Fin (n + 1) => (n + 1) - l.val) hac he hrest hprod (ne_of_gt (hvpos a))
    simp only [lllPot]
    change ∏ l, (‖w l‖ ^ 2) ^ ((n + 1) - l.val) ≤ 3 / 4 * ∏ l, (‖v l‖ ^ 2) ^ ((n + 1) - l.val)
    rw [key]
    have hP : 0 ≤ ∏ l, (‖v l‖ ^ 2) ^ ((n + 1) - l.val) :=
      Finset.prod_nonneg fun l _ => by positivity
    have hr : ‖w a‖ ^ 2 / ‖v a‖ ^ 2 ≤ 3 / 4 := by
      rw [div_le_iff₀ (hvpos a)]
      linarith
    exact mul_le_mul_of_nonneg_right hr hP
  · -- the bound on the Gram–Schmidt norms
    intro l
    by_cases h1 : l = a
    · rw [h1]
      linarith [hB a, hvpos a]
    · by_cases h2 : l = c
      · rw [h2]
        have hwc : ‖w c‖ ^ 2 ≤ ‖v a‖ ^ 2 := by
          have h3 : ‖w c‖ ^ 2 * ‖w a‖ ^ 2 ≤ ‖v a‖ ^ 2 * ‖w a‖ ^ 2 := by
            calc ‖w c‖ ^ 2 * ‖w a‖ ^ 2 = ‖v a‖ ^ 2 * ‖v c‖ ^ 2 := by linarith [hprod]
              _ ≤ ‖v a‖ ^ 2 * ‖w a‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hwa_ge (le_of_lt (hvpos a))
          exact le_of_mul_le_mul_right h3 (hwpos a)
        linarith [hB a]
      · rw [hrest l h1 h2]
        exact hB l
  · -- the vectors are short
    intro k
    rw [hb'']
    simp only [Function.comp_apply]
    have hsr' : ∀ j' < Equiv.swap a c k, |⟪gramSchmidt ℝ b' j', b' (Equiv.swap a c k)⟫| ≤
        ‖gramSchmidt ℝ b' j'‖ ^ 2 / 2 := by
      intro j' hj'
      rw [hgs']
      exact hsr _ j' hj'
    have h := norm_sq_le_sum_of_sizeReduced b' hli' (Equiv.swap a c k) hsr'
    rw [hgs'] at h
    calc ‖b' (Equiv.swap a c k)‖ ^ 2 ≤ ∑ l, ‖gramSchmidt ℝ b l‖ ^ 2 := h
      _ ≤ ∑ _l : Fin (n + 1), B := Finset.sum_le_sum fun l _ => hB l
      _ = (n + 1) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

end MathlibExt.LatticeReduction
