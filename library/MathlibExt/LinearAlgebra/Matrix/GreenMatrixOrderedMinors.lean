/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring

/-!
# Ordered minors of a Green matrix

For $A_{ij}=p_{\min(i,j)}q_{\max(i,j)}$, every ordered minor is a product of endpoint terms
and consecutive two-by-two determinants, or vanishes for structural reasons. The generators
are arbitrary real tuples.
-/

open Finset

namespace Matrix.GreenMatrix

variable {m n : ℕ}

private def D (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let E := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  Fin.cases (E 0) (fun i ↦ E i.succ - E i.castSucc)

private lemma det_D : (D m).det = 1 := by
  have hD : (D m).IsLowerTriangular := by
    intro i j h
    change i < j at h
    cases i using Fin.cases with
    | zero => simp [D, h.ne]
    | succ i =>
      have h₁ : i.succ ≠ j := h.ne
      have h₂ : i.castSucc ≠ j := (lt_trans i.castSucc_lt_succ h).ne
      simp [D, h₁, h₂]
  rw [det_of_isLowerTriangular _ hD]; apply prod_eq_one; intro i _
  cases i using Fin.cases with
  | zero => simp [D]
  | succ i => simp [D, i.castSucc_lt_succ.ne]

private lemma drow (u : Fin (m + 2) → ℝ) (hz : u 0 = 0) (i : Fin (m + 1)) :
    (D m i) ⬝ᵥ (fun j ↦ u j.succ) = u i.succ - u i.castSucc := by
  cases i using Fin.cases with
  | zero => simp [D, dotProduct, Matrix.one_apply, ite_mul, hz]
  | succ i => simp [D, dotProduct, Matrix.one_apply, sub_mul, ite_mul, sum_sub_distrib]


private lemma increment {α : Type*} [LinearOrder α] (h : α → ℝ) (a b c d : α)
    (ab : a < b) (cd : c < d) :
    (h (min b d) - h (min a d)) - (h (min b c) - h (min a c)) =
      if max a c < min b d then h (min b d) - h (max a c) else 0 := by
  by_cases bc : b ≤ c
  · have hn : ¬max a c < min b d :=
      not_lt.mpr ((min_le_left ..).trans (bc.trans (le_max_right ..)))
    rw [ite_eq_right hn]
    simp [min_eq_left (bc.trans cd.le), min_eq_left (ab.le.trans (bc.trans cd.le)),
      min_eq_left bc, min_eq_left (ab.le.trans bc)]
  by_cases da : d ≤ a
  · have hn : ¬max a c < min b d :=
      not_lt.mpr ((min_le_right ..).trans (da.trans (le_max_left ..)))
    rw [ite_eq_right hn]
    simp [min_eq_right (da.trans ab.le), min_eq_right da,
      min_eq_right (cd.le.trans (da.trans ab.le)), min_eq_right (cd.le.trans da)]
  have hcross : max a c < min b d :=
    max_lt (lt_min ab (lt_of_not_ge da)) (lt_min (lt_of_not_ge bc) cd)
  rw [ite_eq_left hcross, min_eq_left (le_of_not_ge da), min_eq_right (le_of_not_ge bc)]
  rcases le_total a c with h₁ | h₁ <;> simp [h₁]


private def cut (I : Fin (m + 1) ↪o Fin n) : Fin (m + 2) → Fin (n + 1) :=
  Fin.cons 0 (fun i ↦ (I i).succ)

private lemma cut_mono (I : Fin (m + 1) ↪o Fin n) : StrictMono (cut I) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i; cases i using Fin.cases with
  | zero => simp [cut]
  | succ i => simp [cut]

-- Each entry is the increment over the intersection of two consecutive index intervals.
private def W (h : Fin (n + 1) → ℝ) (I J : Fin (m + 1) ↪o Fin n) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j ↦ if max (cut I i.castSucc) (cut J j.castSucc) < min (cut I i.succ) (cut J j.succ) then
    h (min (cut I i.succ) (cut J j.succ)) - h (max (cut I i.castSucc) (cut J j.castSucc)) else 0

private lemma difference (h : Fin (n + 1) → ℝ) (hz : h 0 = 0) (I J : Fin (m + 1) ↪o Fin n) :
    let K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j ↦ h (min (cut I i.succ) (cut J j.succ))
    D m * K * (D m)ᵀ = W h I J := by
  intro K
  let F := fun (i j : Fin (m + 2)) ↦ h (min (cut I i) (cut J j))
  have row (i j : Fin (m + 1)) : (D m * K) i j = F i.succ j.succ - F i.castSucc j.succ :=
    drow (fun s ↦ F s j.succ) (by simp [F, cut, hz]) i
  ext i j
  rw [Matrix.mul_apply]; simp only [row, transpose_apply]
  change _ ⬝ᵥ D m j = _
  rw [dotProduct_comm]
  have he := drow (fun t ↦ F i.succ t - F i.castSucc t) (by simp [F, cut]) j
  apply he.trans
  exact increment h _ _ _ _ ((cut_mono I) i.castSucc_lt_succ) ((cut_mono J) j.castSucc_lt_succ)


private lemma det_W (h : Fin (n + 1) → ℝ) (I J : Fin (m + 1) ↪o Fin n) :
    (W h I J).det = ∏ i, W h I J i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
  · simp
  · intro π _ hπ
    -- An inversion would require two interval intersections in opposite orders.
    have hn : ¬StrictMono π := fun hm ↦ hπ (Equiv.ext (congrFun hm.eq_id))
    simp only [StrictMono, not_forall, not_lt] at hn
    obtain ⟨a, b, hab, hba⟩ := hn
    have hπba : π b < π a := lt_of_le_of_ne hba (π.injective.ne hab.ne')
    have hu : cut J a.succ ≤ cut J b.castSucc := (cut_mono J).monotone (by simpa using hab)
    have hv : cut I (π b).succ ≤ cut I (π a).castSucc :=
      (cut_mono I).monotone (by simpa using hπba)
    have hz : W h I J (π a) a = 0 ∨ W h I J (π b) b = 0 := by
      unfold W; split_ifs <;> first | simp | order
    have hprod : ∏ i, W h I J (π i) i = 0 := by
      rcases hz with e | e
      · exact prod_eq_zero (mem_univ a) e
      · exact prod_eq_zero (mem_univ b) e
    rw [hprod, smul_zero]
  · simp

private def small (I J : Fin (m + 1) ↪o Fin n) (i : Fin (m + 1)) := min (I i) (J i)

private def large (I J : Fin (m + 1) ↪o Fin n) (i : Fin (m + 1)) := max (I i) (J i)

private def kernel (p q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ p (min i j) * q (max i j)

private def factor (p q : Fin n → ℝ) (I J : Fin (m + 1) ↪o Fin n) (s : Fin m) :=
  let v := small I J s.succ
  let u := large I J s.castSucc
  if u < v then p v * q u - p u * q v else 0

private lemma rearrange (q : Fin n → ℝ) (I J : Fin (m + 1) ↪o Fin n) :
    (∏ i, q (I i)) * (∏ i, q (J i)) = (q (small I J 0) * q (large I J (Fin.last m))) *
      ∏ s : Fin m, q (small I J s.succ) * q (large I J s.castSucc) := by
  have pair (i : Fin (m + 1)) : q (I i) * q (J i) = q (small I J i) * q (large I J i) := by
    rcases le_total (I i) (J i) with h | h <;> simp [small, large, h, mul_comm]
  rw [← prod_mul_distrib]; simp_rw [pair]; rw [prod_mul_distrib, prod_mul_distrib]
  rw [Fin.prod_univ_succ (fun i ↦ q (small I J i)),
    Fin.prod_univ_castSucc (fun i ↦ q (large I J i))]; ring

private lemma nonzero_formula (p q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0) (I J : Fin (m + 1) ↪o Fin n) :
    ((kernel p q).submatrix I J).det = p (small I J 0) * q (large I J (Fin.last m)) *
      ∏ s, factor p q I J s := by
  let h := fun i ↦ p i / q i
  let g : Fin (n + 1) → ℝ := Fin.cons 0 h
  let K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j ↦ h (min (I i) (J j))
  have mn (a b : Fin n) : min a.succ b.succ = (min a b).succ := by
    rcases le_total a b with h | h <;> simp [h]
  have mx (a b : Fin n) : max a.succ b.succ = (max a b).succ := by
    rcases le_total a b with h | h <;> simp [h]
  have eqK : D m * K * (D m)ᵀ = W g I J := by
    simpa [K, cut, g, mn] using difference g (by simp [g]) I J
  have detK : K.det = ∏ i, W g I J i i := by
    rw [← det_W, ← eqK, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_D,
      one_mul, mul_one]
  have w0 : W g I J 0 0 = h (small I J 0) := by simp [W, g, cut, mn, small]
  have ws (s : Fin m) : W g I J s.succ s.succ = if large I J s.castSucc < small I J s.succ then
      h (small I J s.succ) - h (large I J s.castSucc) else 0 := by
    simp [W, cut, mn, mx, small, large, g]
  have scaled : (kernel p q).submatrix I J =
      diagonal (fun i ↦ q (I i)) * K * diagonal (fun j ↦ q (J j)) := by
    ext i j; rw [submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp only [kernel, K, h]
    rcases le_total (I i) (J j) with le | le <;>
      simp only [min_eq_left le, max_eq_right le, min_eq_right le, max_eq_left le] <;>
      field_simp [hq]
  have term (s : Fin m) :
      (q (small I J s.succ) * q (large I J s.castSucc)) * W g I J s.succ s.succ =
        factor p q I J s := by
    rw [ws]; dsimp only [factor]; split_ifs <;> simp only [h, mul_zero]; field_simp [hq]
  rw [scaled, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, detK,
    Fin.prod_univ_succ (fun i ↦ W g I J i i), w0]
  calc
    _ = ((∏ i, q (I i)) * (∏ i, q (J i))) *
        (h (small I J 0) * ∏ s : Fin m, W g I J s.succ s.succ) := by ring
    _ = _ := by
      rw [rearrange]; let l := large I J (Fin.last m)
      have hz : q (small I J 0) * h (small I J 0) = p (small I J 0) := by
        dsimp only [h]; field_simp [hq]
      rw [show (q (small I J 0) * q l * _ * (h (small I J 0) * _)) =
        (q (small I J 0) * h (small I J 0)) * q l *
          ((∏ s : Fin m, q (small I J s.succ) * q (large I J s.castSucc)) *
          ∏ s : Fin m, W g I J s.succ s.succ) by ring]
      rw [hz, ← prod_mul_distrib]; simp_rw [term]; rfl


private lemma dense_good (b : Finset ℝ) : Dense ((b : Set ℝ)ᶜ) := by
  classical
  induction b using Finset.induction_on with
  | empty => simp
  | @insert x b _ ih =>
    have eq : ((↑(insert x b) : Set ℝ)ᶜ) = (b : Set ℝ)ᶜ ∩ {x}ᶜ := by ext; simp [and_comm]
    rw [eq]; exact ih.inter_of_isOpen_right (dense_compl_singleton x) isOpen_compl_singleton

private lemma shifted (p q : Fin n → ℝ) (I J : Fin (m + 1) ↪o Fin n) :
    ((kernel p q).submatrix I J).det = p (small I J 0) * q (large I J (Fin.last m)) *
      ∏ s, factor p q I J s := by
  classical
  let shift := fun (u : ℝ) (i : Fin n) ↦ q i + u
  let lhs := fun u ↦ ((kernel p (shift u)).submatrix I J).det
  let rhs := fun u ↦ p (small I J 0) * shift u (large I J (Fin.last m)) *
    ∏ s, factor p (shift u) I J s
  have hl : Continuous lhs := by
    apply Continuous.matrix_det; apply continuous_matrix; intro i j
    dsimp [lhs, shift, kernel, submatrix]; fun_prop
  have hr : Continuous rhs := by
    have hp : Continuous fun u ↦ ∏ i, factor p (shift u) I J i := by
      apply continuous_finsetProd; intro i _; dsimp [factor, shift]; split_ifs <;> fun_prop
    exact (continuous_const.mul (continuous_const.add continuous_id)).mul hp
  let b := Finset.univ.image (fun i ↦ -q i)
  have he : Set.EqOn lhs rhs ((b : Set ℝ)ᶜ) := by
    intro u hu
    apply nonzero_formula
    intro i hi
    apply hu
    exact mem_image.mpr ⟨i, mem_univ i, by dsimp [shift] at hi; linarith⟩
  have eq := he.closure hl hr (dense_good b 0)
  simpa [lhs, rhs, shift] using eq


/-- **Ordered minors of a Green matrix.**

Let $I_1<\cdots<I_r$ and $J_1<\cdots<J_r$ be nonempty row and column index tuples. Write
$k_s=\min(I_s,J_s)$ and $l_s=\max(I_s,J_s)$. For the real matrix
$A_{ij}=p_{\min(i,j)}q_{\max(i,j)}$, if $l_s<k_{s+1}$ for every $s<r$, then
$$\det A[I,J]=p_{k_1}q_{l_r}\prod_{s=1}^{r-1}
(p_{k_{s+1}}q_{l_s}-p_{l_s}q_{k_{s+1}}).$$
Otherwise the determinant is zero, including when two consecutive intervals touch. No sign,
nonvanishing, or total-nonnegativity hypothesis on the generators is needed.

Source: D. Guillot and J. Wu, *Total nonnegativity of GCD matrices and kernels*, Linear Algebra
and its Applications 578 (2019), 446–461, [DOI](https://doi.org/10.1016/j.laa.2019.05.016),
read in [arXiv:1901.01947v1](https://arxiv.org/pdf/1901.01947v1#page=7), Definition 1.11,
p. 4, and Theorem 3.1, equation (3.2), p. 7, attributed there to S. Karlin [20, Chapter 3,
Theorem 3.1]. -/
public theorem ordered_minor_det (p q : Fin n → ℝ) (I J : Fin (m + 1) ↪o Fin n) :
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ p (min i j) * q (max i j)
    let k := fun s ↦ min (I s) (J s)
    let l := fun s ↦ max (I s) (J s)
    (A.submatrix I J).det = if ∀ s : Fin m, l s.castSucc < k s.succ then
      p (k 0) * q (l (Fin.last m)) * ∏ s : Fin m,
        (p (k s.succ) * q (l s.castSucc) - p (l s.castSucc) * q (k s.succ)) else 0 := by
  intro A k l
  change ((kernel p q).submatrix I J).det = _
  rw [shifted]
  by_cases hs : ∀ s : Fin m, l s.castSucc < k s.succ
  · rw [ite_eq_left hs]; congr 1
    exact prod_congr rfl fun s _ ↦ ite_eq_left (hs s)
  · rw [ite_eq_right hs]; obtain ⟨s, hn⟩ := Classical.not_forall.mp hs
    have : factor p q I J s = 0 := ite_eq_right hn
    rw [prod_eq_zero (mem_univ s) this, mul_zero]

end Matrix.GreenMatrix
