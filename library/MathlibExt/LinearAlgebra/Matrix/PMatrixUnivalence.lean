/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PMatrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# P-matrices force unique sign patterns (Gale-Nikaido, Theorem 1 and its corollaries)

If `A` is a P-matrix, the only vector `x ≥ 0` with `A.mulVec x ≤ 0` is `x = 0`
(`Matrix.IsPMatrix.eq_zero_of_mulVec_nonpos_of_nonneg`, Gale-Nikaido's Theorem 1). This file
proves that fact and two corollaries used in Gale-Nikaido's proof of the global univalence
theorem (`MathlibExt.Analysis.Calculus.GlobalUnivalence`): a semipositive/positive existence
statement for `A.mulVec x` (Corollary 2, via a separation argument where Gale-Nikaido cite
Stiemke's theorem) and a uniform positive lower bound for `A.mulVec x` over the standard simplex
(Corollary 1, via the extreme value theorem).

## Main results

* `Matrix.IsPMatrix.eq_zero_of_mulVec_nonpos_of_nonneg`: Theorem 1.
* `Matrix.IsPMatrix.exists_pos_mulVec_pos`: Corollary 2.
* `Matrix.IsPMatrix.exists_pos_forall_mem_simplex_le_sup_mulVec`: Corollary 1.

## References

* D. Gale and H. Nikaido, *The Jacobian matrix and global univalence of mappings*,
  Math. Ann. 159 (1965) 81–93, Theorem 1 (p. 82) and Corollaries 1–2 (p. 83).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Set

namespace Matrix

/-- **Principal submatrices of a P-matrix are P-matrices.**

Source: derived here. -/
theorem IsPMatrix.submatrix {ι : Type} {A : Matrix ι ι ℝ} (hA : IsPMatrix A)
    {ι' : Type} (g : ι' → ι) (hg : Function.Injective g) :
    IsPMatrix (A.submatrix g g) := by
  intro ι'' _ _ f hf
  rw [Matrix.submatrix_submatrix]
  exact hA ι'' (g ∘ f) (hg.comp hf)

/-- **The inverse of a P-matrix has a positive diagonal.** If $A$ is a real
$(n+1) \times (n+1)$ P-matrix, then $(A^{-1})_{kk} > 0$ for every index $k$.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, proof of Theorem 1 (p. 82), stated
there without proof; derived here from the cofactor formula. -/
theorem IsPMatrix.inv_apply_self_pos {n : ℕ} {A : Matrix (Fin n.succ) (Fin n.succ) ℝ}
    (hA : IsPMatrix A) (k : Fin n.succ) : 0 < A⁻¹ k k := by
  classical
  have hdet : 0 < A.det := by
    have := hA (Fin n.succ) id Function.injective_id
    simpa using this
  have hunit : IsUnit A.det := (ne_of_gt hdet).isUnit
  rw [Matrix.nonsing_inv_apply A hunit]
  have hcof : 0 < Matrix.adjugate A k k := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix A k k]
    have hsign : ((-1 : ℝ) ^ (k + k : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul]
    exact hA (Fin n) k.succAbove (Fin.succAbove_right_injective)
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hval : (↑hunit.unit : ℝ) = A.det := hunit.unit_spec
  have hinv : (0:ℝ) < (↑hunit.unit⁻¹ : ℝ) := by
    rw [Units.val_inv_eq_inv_val, hval]
    exact inv_pos.mpr hdet
  exact mul_pos hinv hcof

/-- **A P-matrix maps no nonzero nonnegative vector into the nonpositive orthant.** If $A$ is a
real $n \times n$ P-matrix and $x \in \mathbb{R}^n$ satisfies $Ax \le 0$ and $x \ge 0$
coordinatewise, then $x = 0$.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, Theorem 1 (p. 82). -/
theorem IsPMatrix.eq_zero_of_mulVec_nonpos_of_nonneg :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsPMatrix A →
      ∀ x : Fin n → ℝ, A.mulVec x ≤ 0 → 0 ≤ x → x = 0 := by
  intro n
  induction n with
  | zero => intro A _ x _ _; funext i; exact i.elim0
  | succ n' ih =>
    intro A hA x hAx hx
    classical
    set k₀ : Fin n'.succ := 0 with hk₀
    have hdiag : 0 < A⁻¹ k₀ k₀ := hA.inv_apply_self_pos k₀
    set b : Fin n'.succ → ℝ := A⁻¹.col k₀ with hb
    have hb_k₀ : 0 < b k₀ := hdiag
    set S : Finset (Fin n'.succ) := Finset.univ.filter (fun i => 0 < b i) with hS
    have hS_ne : S.Nonempty := ⟨k₀, by simp [hS, hb_k₀]⟩
    obtain ⟨k, hkS, hkmin⟩ := S.exists_min_image (fun i => x i / b i) hS_ne
    set θ : ℝ := x k / b k with hθ
    have hbk_pos : 0 < b k := (Finset.mem_filter.mp hkS).2
    have hθ_nonneg : 0 ≤ θ := div_nonneg (hx k) hbk_pos.le
    set y : Fin n'.succ → ℝ := x - θ • b with hy
    have hAbk₀ : A.mulVec b = Pi.single k₀ 1 := by
      have hunit : IsUnit A.det := by
        have := hA (Fin n'.succ) id Function.injective_id
        simp only [Matrix.submatrix_id_id] at this
        exact (ne_of_gt this).isUnit
      have : b = A⁻¹.mulVec (Pi.single k₀ 1) := (Matrix.mulVec_single_one A⁻¹ k₀).symm
      rw [this, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    have hy_nonneg : 0 ≤ y := by
      intro i
      by_cases hi : i ∈ S
      · have hbi_pos : 0 < b i := (Finset.mem_filter.mp hi).2
        have hle : θ ≤ x i / b i := hkmin i hi
        have : θ * b i ≤ x i := by
          rwa [le_div_iff₀ hbi_pos] at hle
        simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linarith
      · have hbi_nonpos : b i ≤ 0 := by
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact hi
        have hprod : θ * b i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ_nonneg hbi_nonpos
        have hxi : 0 ≤ x i := hx i
        simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linarith
    have hy_k : y k = 0 := by
      simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hθ]
      have hbk_ne : b k ≠ 0 := ne_of_gt hbk_pos
      field_simp
      ring
    have hAy_nonpos : A.mulVec y ≤ 0 := by
      have heq : A.mulVec y = A.mulVec x - θ • A.mulVec b := by
        simp only [hy, Matrix.mulVec_sub, Matrix.mulVec_smul]
      rw [heq, hAbk₀]
      intro j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      by_cases hj : j = k₀
      · subst hj
        simp only [Pi.single_eq_same, mul_one]
        have hax_k0 : A.mulVec x k₀ ≤ 0 := hAx k₀
        linarith
      · simp only [Pi.single_eq_of_ne hj, mul_zero, sub_zero]
        exact hAx j
    set Â : Matrix (Fin n') (Fin n') ℝ := A.submatrix k.succAbove k.succAbove with hÂ
    have hÂ_P : IsPMatrix Â := hA.submatrix k.succAbove (Fin.succAbove_right_injective)
    set ŷ : Fin n' → ℝ := y ∘ k.succAbove with hŷ
    have hÂŷ_nonpos : Â.mulVec ŷ ≤ 0 := by
      intro i
      have : (Â.mulVec ŷ) i = (A.mulVec y) (k.succAbove i) := by
        simp only [hÂ, hŷ, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          Function.comp_apply]
        rw [Fin.sum_univ_succAbove (fun j => A (k.succAbove i) j * y j) k, hy_k, mul_zero,
          zero_add]
      rw [this]
      exact hAy_nonpos (k.succAbove i)
    have hŷ_nonneg : 0 ≤ ŷ := fun i => hy_nonneg (k.succAbove i)
    have hŷ_zero : ŷ = 0 := ih Â hÂ_P ŷ hÂŷ_nonpos hŷ_nonneg
    have hy_zero : y = 0 := by
      funext j
      by_cases hj : j = k
      · rw [hj]; exact hy_k
      · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq_iff.mpr hj
        have hŷ' : y ∘ k.succAbove = 0 := hŷ ▸ hŷ_zero
        have := congrFun hŷ' j'
        simp only [Function.comp_apply, hj', Pi.zero_apply] at this
        exact this
    have hx_eq : x = θ • b := by
      have h0 : x - θ • b = 0 := hy ▸ hy_zero
      exact sub_eq_zero.mp h0
    have hAx_eq : A.mulVec x = θ • Pi.single k₀ 1 := by
      rw [hx_eq, Matrix.mulVec_smul, hAbk₀]
    have hθ_zero : θ = 0 := by
      have hk₀_le : (A.mulVec x) k₀ ≤ 0 := hAx k₀
      rw [hAx_eq] at hk₀_le
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hk₀_le
      linarith
    rw [hx_eq, hθ_zero]
    simp

/-- **The transpose of a P-matrix is a P-matrix.**

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, proof of Corollary 2 (p. 83). -/
theorem IsPMatrix.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPMatrix A) :
    IsPMatrix Aᵀ := by
  intro ι' _ _ f hf
  have heq : Aᵀ.submatrix f f = (A.submatrix f f)ᵀ := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [heq, Matrix.det_transpose]
  exact hA ι' f hf

/-- **Changing the signs of matching rows and columns keeps a P-matrix.** If $A$ is a real
$n \times n$ P-matrix and $s_i = 1$ for $i \in K$, $s_i = -1$ otherwise, then $(s_i s_j A_{ij})$
is a P-matrix.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, proof of Theorem 2 (p. 83). -/
theorem IsPMatrix.signFlip_conj {n : ℕ} (K : Finset (Fin n)) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPMatrix A) :
    IsPMatrix (Matrix.of (fun i j =>
      (if i ∈ K then (1:ℝ) else -1) * (if j ∈ K then (1:ℝ) else -1) * A i j)) := by
  set signVec : Fin n → ℝ := fun i => if i ∈ K then 1 else -1 with hsignVec_def
  change IsPMatrix (Matrix.of (fun i j => signVec i * signVec j * A i j))
  intro ι' _ _ f hf
  have heq : (Matrix.of (fun i j => signVec i * signVec j * A i j)).submatrix f f =
      Matrix.diagonal (signVec ∘ f) * A.submatrix f f * Matrix.diagonal (signVec ∘ f) := by
    ext i' j'
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Function.comp_apply]
    ring
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hsq : (∏ i, (signVec ∘ f) i) * (∏ i, (signVec ∘ f) i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    have : ∀ i ∈ (Finset.univ : Finset ι'), (signVec ∘ f) i * (signVec ∘ f) i = 1 := by
      intro i _
      simp only [Function.comp_apply, hsignVec_def]
      split <;> ring
    rw [Finset.prod_congr rfl this]
    simp
  calc (∏ i, (signVec ∘ f) i) * (A.submatrix f f).det * (∏ i, (signVec ∘ f) i)
      = ((∏ i, (signVec ∘ f) i) * (∏ i, (signVec ∘ f) i)) * (A.submatrix f f).det := by ring
    _ = 1 * (A.submatrix f f).det := by rw [hsq]
    _ = (A.submatrix f f).det := by ring
    _ > 0 := hA ι' f hf

/-- **A P-matrix maps some nonnegative vector to a positive vector.** If $n > 0$ and $A$ is a
real $n \times n$ P-matrix, there is $x \ge 0$ with $(Ax)_i > 0$ for every $i$.

Source: derived here, from D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, Theorem 1
(p. 82) applied to $A^{\mathsf{T}}$, by a separation argument where their Corollary 2 (p. 83)
cites Stiemke's theorem. -/
theorem IsPMatrix.exists_nonneg_mulVec_pos {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPMatrix A) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ i, 0 < A.mulVec x i := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set NN : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Ici (0 : ℝ)) with hNN
  set K : Set (Fin n → ℝ) := A.mulVecLin '' NN with hK
  set topen : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)) with htopen
  have hNN_conv : Convex ℝ NN := convex_pi (fun i _ => convex_Ici 0)
  have hK_conv : Convex ℝ K := hNN_conv.linear_image A.mulVecLin
  have htopen_conv : Convex ℝ topen := convex_pi (fun i _ => convex_Ioi 0)
  have htopen_open : IsOpen topen := isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioi)
  by_contra hcon
  push Not at hcon
  have hdisj : Disjoint topen K := by
    rw [Set.disjoint_left]
    rintro y hy ⟨x, hxNN, rfl⟩
    have hx0 : ∀ i, 0 ≤ x i := fun i => hxNN i (mem_univ i)
    obtain ⟨i, hi⟩ := hcon x hx0
    exact absurd (hy i (mem_univ i)) (not_lt.mpr hi)
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open htopen_conv htopen_open hK_conv hdisj
  set p : Fin n → ℝ := fun i => f (Pi.single i 1) with hp
  have hfrepr : ∀ y, f y = ∑ i, p i * y i := by
    intro y
    have h := LinearMap.pi_apply_eq_sum_univ f.toLinearMap y
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    have heq : (fun j => if i = j then (1:ℝ) else 0) = Pi.single i (1:ℝ) := by
      funext j; simp [Pi.single_apply, eq_comm]
    rw [heq, smul_eq_mul, mul_comm, hp]
  -- (1) p ≤ 0 pointwise
  have hp_nonpos : ∀ i, p i ≤ 0 := by
    intro i₀
    by_contra hpi
    push Not at hpi
    set S : ℝ := ∑ j, p j with hS
    set s : ℝ := max 1 ((u + 1 - (S - p i₀)) / p i₀) with hs_def
    set a : Fin n → ℝ := fun j => if j = i₀ then s else 1 with ha_def
    have ha_mem : a ∈ topen := by
      intro j _
      simp only [ha_def]
      by_cases h : j = i₀
      · simp only [h, mem_Ioi]
        calc (0:ℝ) < 1 := one_pos
          _ ≤ s := le_max_left _ _
      · simp [h]
    have hfa : f a = p i₀ * s + (S - p i₀) := by
      rw [hfrepr]
      have hsplit : ∑ j, p j * a j = p i₀ * a i₀ + ∑ j ∈ Finset.univ.erase i₀, p j * a j := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i₀), add_comm]
      rw [hsplit]
      have ha_i0 : a i₀ = s := by simp [ha_def]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, p j * a j = ∑ j ∈ Finset.univ.erase i₀, p j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [ha_def, hne]
      rw [ha_i0, hrest]
      have hSsplit : S = p i₀ + ∑ j ∈ Finset.univ.erase i₀, p j := by
        rw [hS, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i₀), add_comm]
      linarith
    have hge : u + 1 ≤ p i₀ * s + (S - p i₀) := by
      have hsge : (u + 1 - (S - p i₀)) / p i₀ ≤ s := le_max_right _ _
      have : (u + 1 - (S - p i₀)) ≤ p i₀ * s := by
        rw [div_le_iff₀ hpi] at hsge
        linarith
      linarith
    have := hf1 a ha_mem
    rw [hfa] at this
    linarith
  -- (2) u ≥ 0
  have hu_nonneg : 0 ≤ u := by
    by_contra hu
    push Not at hu
    set S : ℝ := ∑ j, p j with hS
    have hS_nonpos : S ≤ 0 := Finset.sum_nonpos (fun i _ => hp_nonpos i)
    rcases eq_or_lt_of_le hS_nonpos with hS0 | hSneg
    · have hconst : (fun _ : Fin n => (1:ℝ)) ∈ topen := by intro j _; simp
      have hfconst : f (fun _ => (1:ℝ)) = S := by
        rw [hfrepr]; simp [← hS]
      have := hf1 _ hconst
      rw [hfconst] at this
      linarith
    · set c : ℝ := u / (2 * S) with hc_def
      have hc_pos : 0 < c := div_pos_of_neg_of_neg hu (by linarith)
      have hconst : (fun _ : Fin n => c) ∈ topen := by intro j _; simpa using hc_pos
      have hfconst : f (fun _ => c) = c * S := by
        rw [hfrepr, ← Finset.sum_mul, ← hS]
        ring
      have heq : c * S = u / 2 := by
        have hSne : S ≠ 0 := ne_of_lt hSneg
        rw [hc_def]
        field_simp
      have := hf1 _ hconst
      rw [hfconst, heq] at this
      linarith
  -- (3) Aᵀ.mulVec p ≥ 0 pointwise
  have hAtp_nonneg : ∀ i, 0 ≤ Aᵀ.mulVec p i := by
    intro i₀
    have hmem : A.mulVec (Pi.single i₀ 1) ∈ K := by
      refine ⟨Pi.single i₀ 1, ?_, rfl⟩
      intro j _
      simp only [mem_Ici, Pi.single_apply]
      split <;> norm_num
    have hub := hf2 _ hmem
    have hcol : A.mulVec (Pi.single i₀ 1) = A.col i₀ := Matrix.mulVec_single_one A i₀
    rw [hcol, hfrepr] at hub
    have hval : ∑ j, p j * A.col i₀ j = Aᵀ.mulVec p i₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hval] at hub
    linarith
  -- (4) Theorem 1 applied to Aᵀ forces p = 0, contradiction
  have hAt_P : IsPMatrix Aᵀ := hA.transpose
  have hq_nonneg : (0 : Fin n → ℝ) ≤ fun i => -p i := fun i => by simp [hp_nonpos i]
  have hAtq_nonpos : Aᵀ.mulVec (fun i => -p i) ≤ 0 := by
    have heq : (fun i => -p i) = -p := rfl
    rw [heq, Matrix.mulVec_neg]
    intro i
    simp only [Pi.neg_apply, Pi.zero_apply, neg_nonpos]
    exact hAtp_nonneg i
  have hq_eq : (fun i => -p i) = (0 : Fin n → ℝ) :=
    IsPMatrix.eq_zero_of_mulVec_nonpos_of_nonneg n Aᵀ hAt_P (fun i => -p i) hAtq_nonpos hq_nonneg
  have hp_zero : p = 0 := by
    funext i
    have := congrFun hq_eq i
    simpa using this
  -- With p = 0, f ≡ 0, contradicting 0 < u ≤ f(anything in K)
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  have hmem : A.mulVec (Pi.single i₀ 1) ∈ K :=
    ⟨Pi.single i₀ 1, fun j _ => by simp only [mem_Ici, Pi.single_apply]; split <;> norm_num, rfl⟩
  have hub := hf2 _ hmem
  rw [hfrepr] at hub
  simp only [hp_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hub
  have hconst1 : (fun _ : Fin n => (1:ℝ)) ∈ topen := by intro j _; simp
  have hub2 := hf1 _ hconst1
  rw [hfrepr] at hub2
  simp only [hp_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hub2
  linarith

/-- **A P-matrix maps some positive vector to a positive vector.** If $n > 0$ and $A$ is a real
$n \times n$ P-matrix, there is $x$ with $x_i > 0$ and $(Ax)_i > 0$ for every $i$.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, Corollary 2 (p. 83). -/
theorem IsPMatrix.exists_pos_mulVec_pos {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPMatrix A) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < A.mulVec x i := by
  classical
  obtain ⟨x, hx0, hAx_pos⟩ := hA.exists_nonneg_mulVec_pos hn
  have hNE : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set d : ℝ := Finset.univ.inf' hNE (fun i => A.mulVec x i) with hd_def
  have hd_pos : 0 < d := (Finset.lt_inf'_iff hNE).mpr (fun i _ => hAx_pos i)
  set one : Fin n → ℝ := fun _ => 1 with hone_def
  set M : ℝ := Finset.univ.sup' hNE (fun i => |A.mulVec one i|) with hM_def
  have hM_nonneg : 0 ≤ M :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i => |A.mulVec one i|) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  set ε : ℝ := d / (2 * (M + 1)) with hε_def
  have hε_pos : 0 < ε := by positivity
  refine ⟨x + ε • one, ?_, ?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, hone_def, smul_eq_mul, mul_one]
    linarith [hx0 i]
  · intro i
    have hAxi : d ≤ A.mulVec x i := Finset.inf'_le (fun i => A.mulVec x i) (Finset.mem_univ i)
    have hbound : |A.mulVec one i| ≤ M :=
      Finset.le_sup' (fun i => |A.mulVec one i|) (Finset.mem_univ i)
    have hlow : -M ≤ A.mulVec one i := neg_le_of_abs_le hbound
    have heq : A.mulVec (x + ε • one) i = A.mulVec x i + ε * A.mulVec one i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      simp
    rw [heq]
    have hεM : ε * M < d / 2 := by
      have h1 : ε * (2 * (M + 1)) = d := by
        rw [hε_def]
        field_simp
      nlinarith [hd_pos]
    nlinarith [hε_pos]

/-- **A P-matrix has a uniformly large component on the standard simplex.** If $n > 0$ and $A$
is a real $n \times n$ P-matrix, there is $\lambda > 0$ such that for every $x \ge 0$ with
$\sum_i x_i = 1$ some component of $Ax$ is at least $\lambda$.

Source: D. Gale and H. Nikaido, Math. Ann. 159 (1965) 81–93, Corollary 1 (p. 83), stated for
nonnegative vectors of norm $1$; here the norm is $\sum_i |x_i|$. -/
theorem IsPMatrix.exists_pos_forall_mem_simplex_le_sup_mulVec {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPMatrix A) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin n → ℝ, 0 ≤ x → ∑ i, x i = 1 →
      ∃ i, lam ≤ A.mulVec x i := by
  classical
  have hNEfin : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set Δ : Set (Fin n → ℝ) := {x | 0 ≤ x ∧ ∑ i, x i = 1} with hΔ_def
  set η : (Fin n → ℝ) → ℝ := fun x => Finset.univ.sup' hNEfin (fun i => A.mulVec x i) with hη_def
  have hΔ_sub : Δ ⊆ Set.univ.pi (fun _ : Fin n => Set.Icc (0:ℝ) 1) := by
    rintro x ⟨hx0, hxsum⟩ i _
    refine ⟨hx0 i, ?_⟩
    rw [← hxsum]
    exact Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ i)
  have hbox_compact : IsCompact (Set.univ.pi (fun _ : Fin n => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {x : Fin n → ℝ | 0 ≤ x} := by
      have : {x : Fin n → ℝ | 0 ≤ x} = Set.univ.pi (fun _ : Fin n => Set.Ici (0:ℝ)) := by
        ext x; simp [Pi.le_def]
      rw [this]
      exact isClosed_set_pi (fun _ _ => isClosed_Ici)
    have h2 : IsClosed {x : Fin n → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    exact h1.inter h2
  have hΔ_compact : IsCompact Δ := hbox_compact.of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_ne : Δ.Nonempty := ⟨Pi.single ⟨0, hn⟩ 1, by
    constructor
    · intro i
      simp only [Pi.single_apply]
      split <;> norm_num
    · simp⟩
  have hη_cont : Continuous η := by
    apply Continuous.finset_sup'_apply
    intro i _
    have heq : (fun x => A.mulVec x i) = (fun v : Fin n → ℝ => v i) ∘ A.mulVecLin := rfl
    rw [heq]
    exact (continuous_apply i).comp (LinearMap.continuous_of_finiteDimensional A.mulVecLin)
  obtain ⟨xbar, hxbar_mem, hxbar_min⟩ := hΔ_compact.exists_isMinOn hΔ_ne hη_cont.continuousOn
  refine ⟨η xbar, ?_, fun x hx0 hxsum => ?_⟩
  · by_contra hle
    push Not at hle
    have hxbar0 : 0 ≤ xbar := hxbar_mem.1
    have hAxbar_nonpos : A.mulVec xbar ≤ 0 := by
      intro i
      calc A.mulVec xbar i ≤ η xbar := Finset.le_sup' _ (Finset.mem_univ i)
        _ ≤ 0 := hle
    have hxbar_zero : xbar = 0 :=
      IsPMatrix.eq_zero_of_mulVec_nonpos_of_nonneg n A hA xbar hAxbar_nonpos hxbar0
    have : (0:ℝ) = 1 := by rw [← hxbar_mem.2, hxbar_zero]; simp
    norm_num at this
  · obtain ⟨i, _, hi⟩ := (Finset.le_sup'_iff hNEfin).mp (hxbar_min ⟨hx0, hxsum⟩)
    exact ⟨i, hi⟩

end Matrix
