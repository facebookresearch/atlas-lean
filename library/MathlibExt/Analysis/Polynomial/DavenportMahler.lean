/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant
import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-edge Davenport–Mahler root separation bound -/

public noncomputable section
namespace Polynomial
namespace DavenportMahler
open Finset Matrix

-- Count each unordered pair twice in the product of derivative evaluations.
private lemma paired {n : ℕ} (z : Fin n → ℂ) :
    (∏ i, ∏ j ∈ univ.erase i, ‖z i - z j‖) = ‖(vandermonde z).det‖ ^ 2 := by
  classical
  let H (i j : Fin n) := if i < j then ‖z j - z i‖ else 1
  have row (i : Fin n) : (∏ j ∈ univ.erase i, ‖z i - z j‖) = ∏ j, H i j * H j i := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp only [H, lt_irrefl, ite_false, mul_one]
    apply prod_congr rfl; intro j hj; rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with lt | gt
    · simp [lt, lt.asymm]
    · simp [gt, gt.asymm, norm_sub_rev]
  simp_rw [row, prod_mul_distrib]; rw [prod_comm (f := fun i j ↦ H j i)]
  have det : ‖(vandermonde z).det‖ = ∏ i, ∏ j, H i j := by
    rw [det_vandermonde, norm_prod]; apply prod_congr rfl; intro i _; rw [norm_prod]
    change _ = ∏ j : Fin n, if i < j then _ else _
    rw [← prod_filter]; apply prod_congr _ fun _ _ ↦ rfl; ext j; simp
  rw [det, pow_two]

-- Evaluate the resultant with the derivative, keeping both leading-coefficient powers.
private lemma discr_norm {p : ℂ[X]} {d : ℕ} (hd : 2 ≤ d) (deg : p.natDegree = d)
    (z : Fin d → ℂ) (roots : univ.val.map z = p.roots) :
    ‖p.discr‖ = ‖p.leadingCoeff‖ ^ (2 * (d - 1)) * ‖(vandermonde z).det‖ ^ 2 := by
  classical
  let L := p.leadingCoeff
  have ln : 0 < ‖L‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)))
  have fac : p = C L * ∏ i, (X - C (z i)) := by
    have e := (IsAlgClosed.splits p).eq_prod_roots; rw [← roots, Multiset.map_map] at e; exact e
  have der (i : Fin d) : p.derivative.eval (z i) = L * ∏ j ∈ univ.erase i, (z i - z j) := by
    conv_lhs => rw [fac, ← mul_prod_erase _ _ (mem_univ i), derivative_mul, derivative_C,
      zero_mul, zero_add, derivative_mul, derivative_X_sub_C, one_mul]
    simp [eval_prod]
  have res := resultant_deriv (natDegree_pos_iff_degree_pos.mp (show 0 < p.natDegree by omega))
  rw [resultant_eq_prod_eval _ _ _ (natDegree_derivative_le p) (IsAlgClosed.splits p), deg,
    ← roots, Multiset.map_map] at res
  have h := congrArg norm res
  change ‖L ^ (d - 1) * ∏ i, p.derivative.eval (z i)‖ = ‖(-1 : ℂ) ^ _ * L * p.discr‖ at h
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod,
    der, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, paired] at h
  apply mul_left_cancel₀ ln.ne'
  change ‖L‖ * ‖p.discr‖ = ‖L‖ * (‖L‖ ^ (2 * (d - 1)) * _)
  rw [← h, ← mul_assoc, ← pow_add]; rw [← mul_assoc, ← pow_succ']; congr 2; omega

private lemma pow_diff {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (one : 1 ≤ R)
    {k n : ℕ} (kn : k ≤ n) : ‖a ^ k - b ^ k‖ ≤ k * R ^ n * ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∑ i ∈ range k, ‖a ^ i * b ^ (k - 1 - i)‖ := norm_sum_le ..
    _ ≤ ∑ _i ∈ range k, R ^ n := by
      apply sum_le_sum; intro i hi; rw [norm_mul, norm_pow, norm_pow]; trans R ^ i * R ^ (k - 1 - i)
      · gcongr
      · rw [← pow_add]; apply pow_le_pow_right₀ one; have := mem_range.mp hi; omega
    _ = _ := by simp [nsmul_eq_mul]

private lemma squares (n : ℕ) : 3 * (∑ k ∈ range n, (k : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; nlinarith [show 0 ≤ (n : ℝ) by positivity]

private lemma det_bound {d : ℕ} (z : Fin d → ℂ) (s t : Fin d) (ne : t ≠ s)
    (order : ‖z s‖ ≤ ‖z t‖) :
    3 * ‖(vandermonde z).det‖ ^ 2 ≤ (d : ℝ) ^ (d + 2) * (∏ i, max 1 ‖z i‖) ^ (2 * (d - 1)) *
      ‖z t - z s‖ ^ 2 := by
  classical
  let R (i : Fin d) := max 1 ‖z i‖
  let V := vandermonde z
  -- Subtract the smaller-modulus row from the larger one. Its new length contains the gap.
  let A := V.updateRow t (V t + (-1 : ℂ) • V s)
  have det : A.det = V.det := det_updateRow_add_smul_self _ ne _
  let N (i : Fin d) := ∑ j : Fin d, Complex.normSq (A i j)
  have h := MathlibExt.LinearAlgebra.Matrix.HadamardDeterminant.hadamard_determinant_inequality A
  have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  change ‖A.det‖ ^ 2 ≤ (∏ i, Real.sqrt (N i)) ^ 2 at h2
  have nn (i : Fin d) : 0 ≤ N i := sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [← prod_pow] at h2; simp only [Real.sq_sqrt (nn _)] at h2
  let U (i : Fin d) := (d : ℝ) * R i ^ (2 * (d - 1))
  let E := (d : ℝ) ^ 2 * ‖z t - z s‖ ^ 2 / 3
  have hN (i : Fin d) : N i ≤ U i * (if i = t then E else 1) := by
    by_cases it : i = t
    · subst i; simp only [ite_true]
      have c (j : Fin d) : ‖A t j‖ ≤ (j : ℝ) * (R t) ^ (d - 1) * ‖z t - z s‖ := by
        simpa [A, V, updateRow_self, sub_eq_add_neg] using
          pow_diff (le_max_right 1 _) (order.trans (le_max_right 1 _)) (le_max_left 1 _)
            (show (j : ℕ) ≤ d - 1 by omega)
      let K := (R t ^ (d - 1)) ^ 2 * ‖z t - z s‖ ^ 2
      have sum : N t ≤ ∑ j : Fin d, ((j : ℕ) : ℝ) ^ 2 * K := by
        apply sum_le_sum; intro j _; rw [← Complex.sq_norm]
        calc
          _ ≤ ((j : ℝ) * R t ^ (d - 1) * ‖z t - z s‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (c j)
          _ = _ := by dsimp only [K]; ring
      rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2) d] at sum
      have ss := mul_le_mul_of_nonneg_right (squares d) (show 0 ≤ K by dsimp [K, R]; positivity)
      dsimp only [U, E]; rw [Nat.mul_comm 2, pow_mul]; dsimp only [K] at ss sum
      nlinarith [sum, ss]
    · rw [ite_eq_right it, mul_one]
      calc
        N i ≤ ∑ _j : Fin d, R i ^ (2 * (d - 1)) := by
          apply sum_le_sum; intro j _; rw [← Complex.sq_norm]
          simp only [A, updateRow_ne it, V, vandermonde_apply, norm_pow]
          rw [Nat.mul_comm 2, pow_mul]; exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
            ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
              (pow_le_pow_right₀ (le_max_left 1 _) (by omega)))
        _ = _ := by simp [U, nsmul_eq_mul]
  have tot := prod_le_prod₀ (s := univ) (fun i _ ↦ nn i) (fun i _ ↦ hN i)
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ t)] at tot
  have u : (∏ i, U i) = (d : ℝ) ^ d * (∏ i, R i) ^ (2 * (d - 1)) := by
    simp [U, prod_mul_distrib, prod_pow]
  rw [u] at tot
  have bound := h2.trans tot; rw [det] at bound; dsimp only [E] at bound
  change 3 * ‖V.det‖ ^ 2 ≤ (d : ℝ) ^ (d + 2) * (∏ i, R i) ^ (2 * (d - 1)) * ‖z t - z s‖ ^ 2
  rw [pow_add]; linarith

end DavenportMahler

open DavenportMahler Finset in
/-- **Davenport–Mahler separation of a single pair of roots.** If $a\ne b$ are roots of a complex
polynomial $p$ of degree $d\ge2$, then $d^{d+2}M(p)^{2d-2}|a-b|^2\ge3|\operatorname{disc}(p)|$.
Here $M(p)$ is the multiplicative Mahler measure. The bound is informative for squarefree $p$;
if $p$ has repeated roots its discriminant vanishes.

Source: P. Escorcielo and D. Perrucci, *On the Davenport–Mahler bound*, Journal of Complexity
41 (2017), 72–81, [DOI](https://doi.org/10.1016/j.jco.2016.12.001), read in
[arXiv:1606.06572v1](https://arxiv.org/pdf/1606.06572v1), Introduction, Theorem 1, p. 1,
for the directed-graph product inequality, quoted there from Eigenwillig, Sharma and Yap [5,
Theorem 3.1]. The authors credit Mahler [9] for minimum separation and Davenport [2] for joint
products (those works were not read). Here a single edge is directed from the root of smaller
modulus to that of larger modulus (either order for a tie), and the bound is squared. -/
theorem davenport_mahler_root_separation (p : ℂ[X]) (hd : 2 ≤ p.natDegree) {a b : ℂ}
    (ha : a ∈ p.roots) (hb : b ∈ p.roots) (hab : a ≠ b) :
    3 * ‖p.discr‖ ≤ (p.natDegree : ℝ) ^ (p.natDegree + 2) *
      p.mahlerMeasure ^ (2 * (p.natDegree - 1)) * ‖a - b‖ ^ 2 := by
  classical
  let d := p.natDegree
  have card : Fintype.card p.roots = d := by
    simp [d, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  let e : Fin d ≃ p.roots := (Fintype.equivFinOfCardEq card).symm
  let z (i : Fin d) : ℂ := (e i : p.roots)
  have roots : univ.val.map z = p.roots := by
    calc
      _ = ((univ.map e.toEmbedding).val.map (fun r : p.roots ↦ (r : ℂ))) := by
        rw [Finset.map_val, Multiset.map_map]; rfl
      _ = _ := by rw [Finset.map_univ_equiv, Multiset.map_univ_coe]
  obtain ⟨s, _, hs⟩ := Multiset.mem_map.mp (roots ▸ ha : a ∈ univ.val.map z)
  obtain ⟨t, _, ht⟩ := Multiset.mem_map.mp (roots ▸ hb : b ∈ univ.val.map z)
  have ne : t ≠ s := by intro eq; subst t; exact hab (hs.symm.trans ht)
  have bd : 3 * ‖(Matrix.vandermonde z).det‖ ^ 2 ≤
      (d : ℝ) ^ (d + 2) * (∏ i, max 1 ‖z i‖) ^ (2 * (d - 1)) * ‖a - b‖ ^ 2 := by
    rcases le_total ‖z s‖ ‖z t‖ with h | h
    · simpa [hs, ht, norm_sub_rev] using det_bound z s t ne h
    · simpa [hs, ht] using det_bound z t s ne.symm h
  have disc := discr_norm hd rfl z roots
  have mm : p.mahlerMeasure = ‖p.leadingCoeff‖ * ∏ i, max 1 ‖z i‖ := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, ← roots, Multiset.map_map]; rfl
  rw [disc, mm, mul_pow]; change 3 * _ ≤ (d : ℝ) ^ _ * _ * _
  have scaled := mul_le_mul_of_nonneg_left bd
    (pow_nonneg (norm_nonneg p.leadingCoeff) (2 * (d - 1)))
  linarith

end Polynomial
