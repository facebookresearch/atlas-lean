/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.Arnoldi
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Linarith

/-! # Cyclic starting vectors and the exact Lanczos basis

In an upper Hessenberg basis beginning at the starting vector, the coordinates of successive
Krylov vectors form a triangular matrix. Its diagonal evolves by multiplying by the next
subdiagonal coefficient. In the normalized Gram–Schmidt basis those diagonal coordinates are
the strictly positive Gram–Schmidt residual norms, which fixes the signs of the coefficients.
-/

public section

open Finset Submodule InnerProductSpace

namespace MathlibExt.Analysis.InnerProductSpace.Arnoldi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

private noncomputable abbrev coord (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (T : E →ₗ[ℝ] E)
    (r : E) (i j : Fin (n + 1)) := ⟪b i, krylovVec T r (n + 1) j⟫

private lemma coord_step (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (T : E →ₗ[ℝ] E) (r : E)
    (i : Fin (n + 1)) (j : Fin n) : coord b T r i j.succ =
      ∑ k, coord b T r k j.castSucc * ⟪b i, T (b k)⟫ := by
  have h : krylovVec T r (n + 1) j.succ = T (krylovVec T r (n + 1) j.castSucc) := by
    simp [krylovVec, pow_succ']
  change ⟪b i, krylovVec T r (n + 1) j.succ⟫ = _
  rw [h, ← b.sum_repr' (krylovVec T r (n + 1) j.castSucc)]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]

private lemma coord_next_diag (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (T : E →ₗ[ℝ] E) (r : E)
    (below : ∀ i j : Fin (n + 1), j.val + 1 < i.val → ⟪b i, T (b j)⟫ = 0)
    (tri : ∀ i j : Fin (n + 1), j < i → coord b T r i j = 0) (j : Fin n) :
    coord b T r j.succ j.succ =
      coord b T r j.castSucc j.castSucc * ⟪b j.succ, T (b j.castSucc)⟫ := by
  rw [coord_step]; apply sum_eq_single j.castSucc
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [below _ _ (by change k.val + 1 < j.val + 1; exact Nat.succ_lt_succ h), mul_zero]
    · rw [tri _ _ h, zero_mul]
  · simp

private lemma residual_inner (f : Fin (n + 1) → E) (hf : LinearIndependent ℝ f) (j : Fin (n + 1)) :
    0 < ⟪gramSchmidtNormed ℝ f j, f j⟫ := by
  let g := gramSchmidt ℝ f
  have nz : 0 < ‖g j‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero j hf)
  have e : ⟪g j, f j⟫ = ‖g j‖ ^ 2 := by
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ f j]
    rw [inner_add_right, inner_sum]
    have zero : ∀ k ∈ Finset.Iio j,
        ⟪g j, (⟪g k, f j⟫ / ‖g k‖ ^ 2) • g k⟫ = 0 := by
      intro k hk
      rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ f (mem_Iio.mp hk).ne.symm, mul_zero]
    change ⟪g j, g j⟫ + (∑ k ∈ Finset.Iio j, ⟪g j, (⟪g k, f j⟫ / ‖g k‖ ^ 2) • g k⟫) = _
    rw [sum_eq_zero zero, add_zero, real_inner_self_eq_norm_sq]
  change 0 < ⟪‖g j‖⁻¹ • g j, f j⟫
  rw [real_inner_smul_left, e]; positivity

private lemma span_of_unreduced (b : OrthonormalBasis (Fin (n + 1)) ℝ E) (T : E →ₗ[ℝ] E)
    (r : E) (h₀ : b 0 = r)
    (below : ∀ i j : Fin (n + 1), j.val + 1 < i.val → ⟪b i, T (b j)⟫ = 0)
    (pos : ∀ j : Fin n, 0 < ⟪b j.succ, T (b j.castSucc)⟫) :
    span ℝ (Set.range (krylovVec T r (n + 1))) = ⊤ := by
  have tri (j : Fin (n + 1)) : ∀ i : Fin (n + 1), j < i → coord b T r i j = 0 := by
    induction j using Fin.induction with
    | zero => intro i hi; simpa [coord, krylovVec, ← h₀] using b.orthonormal.2 hi.ne.symm
    | succ j ih =>
      intro i hi; rw [coord_step]; apply sum_eq_zero; intro k _
      by_cases h : j.castSucc < k
      · rw [ih k h, zero_mul]
      · have hkj : k.val ≤ j.val := le_of_not_gt h
        rw [below _ _ ((Nat.succ_le_succ hkj).trans_lt hi), mul_zero]
  have positive (j : Fin (n + 1)) : 0 < coord b T r j j := by
    induction j using Fin.induction with
    | zero => simp [coord, krylovVec, ← h₀, b.orthonormal.norm_eq_one]
    | succ j ih =>
      rw [coord_next_diag b T r below (fun i j hij ↦ tri j i hij)]; exact mul_pos ih (pos j)
  let S := span ℝ (Set.range (krylovVec T r (n + 1)))
  have mem (j : Fin (n + 1)) : b j ∈ S := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hs : (∑ k ∈ univ.erase j, coord b T r k j • b k) ∈ S := by
        apply Submodule.sum_mem; intro k hk
        rcases lt_or_gt_of_ne (ne_of_mem_erase hk) with h | h
        · exact S.smul_mem _ (ih k h)
        · rw [tri _ _ h, zero_smul]; exact S.zero_mem
      have hf : krylovVec T r (n + 1) j ∈ S := subset_span (Set.mem_range_self j)
      have eq := b.sum_repr' (krylovVec T r (n + 1) j)
      change (∑ k, coord b T r k j • b k) = _ at eq
      rw [← add_sum_erase univ _ (mem_univ j)] at eq
      have head : coord b T r j j • b j ∈ S := by
        rw [← eq] at hf; exact (S.add_mem_iff_left hs).mp hf
      have := S.smul_mem (coord b T r j j)⁻¹ head
      simpa only [smul_smul, inv_mul_cancel₀ (positive j).ne', one_smul] using this
  apply top_unique; rw [← b.toBasis.span_eq]; exact span_le.mpr (Set.range_subset_iff.mpr mem)

/-- **Lanczos characterization of a cyclic unit starting vector.**
Let $T$ be a symmetric linear operator on an $m$-dimensional real inner product space, with
$m\ge1$, and let $r$ be a unit vector. The vectors $r,Tr,\ldots,T^{m-1}r$ span the space
if and only if there is an ordered orthonormal basis starting with $r$ in which $T$ is
tridiagonal with every entry immediately below the diagonal strictly positive.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM (2003),
§§6.2–6.3, Propositions 6.2, 6.5–6.6, pp. 158, 161–162, and §6.6.1, Theorem 6.19 and
Algorithm 6.15, p. 194 (https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), for
Krylov growth, breakdown, and the symmetric Lanczos recurrence. The stated basis
equivalence is derived here in exact arithmetic. -/
theorem cyclic_iff_exists_lanczos_basis [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = n + 1) (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (r : E) (hr : ‖r‖ = 1) :
    span ℝ (Set.range (krylovVec T r (n + 1))) = ⊤ ↔
      ∃ b : OrthonormalBasis (Fin (n + 1)) ℝ E, b 0 = r ∧
        (∀ i j : Fin (n + 1), j.val + 1 < i.val ∨ i.val + 1 < j.val → ⟪b i, T (b j)⟫ = 0) ∧
        ∀ j : Fin n, 0 < ⟪b j.succ, T (b j.castSucc)⟫ := by
  classical
  constructor
  · intro spans
    let f := krylovVec T r (n + 1)
    have hdim : Module.finrank ℝ E = Fintype.card (Fin (n + 1)) := by simpa using hd
    have li : LinearIndependent ℝ f :=
      linearIndependent_of_top_le_span_of_card_eq_finrank spans.ge hdim.symm
    let b := gramSchmidtOrthonormalBasis hdim f
    have hb (i) : b i = gramSchmidtNormed ℝ f i := by
      apply gramSchmidtOrthonormalBasis_apply hdim
      have hunit := (orthonormal_arnoldiVec li).norm_eq_one i
      exact norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero)
    have h₀ : b 0 = r := by
      rw [hb, gramSchmidtNormed, show gramSchmidt ℝ f 0 = f 0 from gramSchmidt_bot ℝ f]
      simp [f, krylovVec, hr]
    have off (i j : Fin (n + 1)) (h : j.val + 1 < i.val ∨ i.val + 1 < j.val) :
        ⟪b i, T (b j)⟫ = 0 := by
      rw [hb, hb]; change hessenberg T r _ i j = 0
      exact h.elim (hessenberg_eq_zero li) (hessenberg_eq_zero_of_isSymmetric hT li)
    have tr (i j : Fin (n + 1)) (h : j < i) : coord b T r i j = 0 :=
      gramSchmidtOrthonormalBasis_inv_triangular hdim f h
    refine ⟨b, h₀, off, fun j ↦ ?_⟩
    have p (i : Fin (n + 1)) : 0 < coord b T r i i := by
      change 0 < ⟪b i, f i⟫; rw [hb]; exact residual_inner _ li _
    have eq := coord_next_diag b T r (fun i j h ↦ off i j (Or.inl h)) tr j
    exact pos_of_mul_pos_right (eq ▸ p j.succ) (p j.castSucc).le
  · rintro ⟨b, h₀, off, pos⟩
    exact span_of_unreduced b T r h₀ (fun i j h ↦ off i j (Or.inl h)) pos

end MathlibExt.Analysis.InnerProductSpace.Arnoldi
