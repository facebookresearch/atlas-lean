/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import MathlibExt.LinearAlgebra.Matrix.PositivePerron
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dmitriev–Dynkin's sector for stochastic eigenvalues

A stationary distribution converts a positive stochastic matrix into a balanced flow.
After adding diagonal holding weights, Birkhoff's theorem decomposes this flow into
permutations. Their eigenvalues are roots of unity of orders at most the matrix size.
-/

public section
namespace Matrix
namespace StochasticSector

open Finset Complex Function

private abbrev sector (n : ℕ) (w : ℂ) := |w.im| ≤ Real.cot (Real.pi / n) * w.re

private lemma sector_sum {ι : Type*} [Fintype ι] {n : ℕ} (w : ι → ℂ) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, sector n (w i)) : sector n (∑ i, (a i : ℂ) * w i) := by
  unfold sector
  simp only [im_sum, re_sum, mul_im, mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero, add_zero,
    mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro i _
  rw [abs_mul, abs_of_nonneg (ha i)]; simpa only [mul_left_comm] using
    mul_le_mul_of_nonneg_left (hw i) (ha i)

private lemma circle {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hmn : m ≤ n)
    {z : ℂ} (hz : z ^ m = 1) : sector n (1 - z) := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨j, hj, eq⟩ := (Complex.isPrimitiveRoot_exp m hm.ne').eq_pow_of_pow_eq_one hz
  rcases Nat.eq_zero_or_pos j with rfl | jp
  · simp_all [sector]
  let b := Real.pi / n
  let a := Real.pi * j / m
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have bp : 0 < b := div_pos Real.pi_pos np
  have bsmall : b ≤ Real.pi / 2 := by dsimp [b]; gcongr; exact_mod_cast hn
  have ab : b ≤ a := by
    dsimp [a, b]; apply (div_le_div_iff₀ np mp).mpr
    have h : (m : ℝ) ≤ j * n := by
      calc (m : ℝ) ≤ n := by exact_mod_cast hmn
           _ ≤ _ := le_mul_of_one_le_left np.le (by exact_mod_cast jp)
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have ba : a ≤ Real.pi - b := by
    have j1 : (j : ℝ) ≤ m - 1 := by linarith [show (j : ℝ) + 1 ≤ m by exact_mod_cast hj]
    have sm : b ≤ Real.pi / m := by dsimp [b]; gcongr
    dsimp [a]; apply (div_le_iff₀ mp).mpr
    nlinarith [mul_le_mul_of_nonneg_left j1 Real.pi_pos.le, (le_div_iff₀ mp).mp sm]
  have sb := Real.sin_pos_of_pos_of_lt_pi bp (by linarith [bsmall, Real.pi_pos])
  have sa := Real.sin_nonneg_of_nonneg_of_le_pi (bp.le.trans ab) (by linarith)
  have low := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ab)
    (show a - b ≤ Real.pi by linarith)
  have high := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ a + b by linarith)
    (show a + b ≤ Real.pi by linarith)
  rw [Real.sin_sub] at low; rw [Real.sin_add] at high
  have form : z = Complex.exp (((2 * a : ℝ) : ℂ) * I) := by
    rw [← eq, ← Complex.exp_nat_mul]; congr 1; dsimp [a]; push_cast; ring
  rw [form]; change |(1 - Complex.exp (((2 * a : ℝ) : ℂ) * I)).im| ≤ Real.cot b * _
  simp only [sub_im, one_im, zero_sub, abs_neg, sub_re, one_re, exp_ofReal_mul_I_im,
    exp_ofReal_mul_I_re, Real.sin_two_mul, Real.cos_two_mul_eq_one_sub, Real.cot_eq_cos_div_sin]
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) sa)]
  rw [div_mul_eq_mul_div]; apply (le_div_iff₀ sb).mpr
  have step : |Real.cos a| * Real.sin b ≤ Real.cos b * Real.sin a := by
    rcases le_total 0 (Real.cos a) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  nlinarith only [mul_nonneg sa (sub_nonneg.mpr step)]

private lemma eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {z : ℂ} :
    z ∈ spectrum ℂ A ↔ ∃ x ≠ (0 : ι → ℂ), A *ᵥ x = z • x := by
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, eval_charpoly,
    ← exists_mulVec_eq_zero_iff]; apply exists_congr; intro x; apply and_congr_right; intro _
  simp only [sub_mulVec, sub_eq_zero, scalar_apply]; constructor <;> intro h <;> ext i <;>
    simpa [mulVec_diagonal, eq_comm] using congrFun h i

private lemma perm_root {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) {z : ℂ}
    (hz : z ∈ spectrum ℂ (σ.permMatrix ℂ)) : sector n (1 - z) := by
  obtain ⟨x, nx, eq⟩ := eigenvector.mp hz
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact nx (funext h)
  rw [permMatrix_mulVec] at eq
  have iter (k : ℕ) : x (σ^[k] i) = z ^ k * x i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      rw [show x (σ (σ^[k] i)) = z * x (σ^[k] i) from congrFun eq _, ih, pow_succ']; ring
  let m := minimalPeriod σ i
  apply circle hn (minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i))
    (show m ≤ n by simpa using (minimalPeriod_le_card (f := σ) (x := i)))
  have e := iter m; rw [show σ^[m] i = i from iterate_minimalPeriod] at e
  exact mul_right_cancel₀ hi (by simpa using e.symm : z ^ m * x i = 1 * x i)

private abbrev energy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :=
  star x ⬝ᵥ (x - M *ᵥ x)

private lemma perm_energy {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    sector n (energy (σ.permMatrix ℂ) x) := by
  let M := σ.permMatrix ℂ
  have normal : IsStarNormal M := ⟨by
    change Mᴴ * M = M * Mᴴ; simp [M, ← permMatrix_mul]⟩
  obtain ⟨U, unit, d, diag⟩ := exists_unitary_diagonal_of_isStarNormal normal
  have uu := mem_unitaryGroup_iff.mp unit
  have dspec (k) : d k ∈ spectrum ℂ M := by
    have similar : (U * (star U * M)).charpoly = (star U * M * U).charpoly := charpoly_mul_comm ..
    rw [← Matrix.mul_assoc, uu, Matrix.one_mul, diag] at similar
    rw [mem_spectrum_iff_isRoot_charpoly, similar, charpoly_diagonal]
    simp only [Polynomial.IsRoot, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact prod_eq_zero (mem_univ k) (sub_self _)
  let y := star U *ᵥ x
  have ux : U *ᵥ y = x := by change U *ᵥ (star U *ᵥ x) = x; rw [mulVec_mulVec, uu, one_mulVec]
  have transform : M * U = U * diagonal d := by
    rw [← diag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, uu, Matrix.one_mul]
  have expr : energy M x = ∑ k, (normSq (y k) : ℂ) * (1 - d k) := by
    have changeBasis : star x ᵥ* U = star y := by
      dsimp only [y]; rw [star_mulVec]; change star x ᵥ* U = star x ᵥ* star (star U); rw [star_star]
    have eq : x - M *ᵥ x = U *ᵥ (y - diagonal d *ᵥ y) := by
      rw [mulVec_sub, ux, mulVec_mulVec, ← transform, ← mulVec_mulVec, ux]
    change star x ⬝ᵥ (x - M *ᵥ x) = _; rw [eq, dotProduct_mulVec, changeBasis]
    apply sum_congr rfl; intro i _; change star (y i) * (y i - (diagonal d *ᵥ y) i) = _
    rw [mulVec_diagonal, normSq_eq_conj_mul_self]; change _ = star (y i) * y i * _; ring
  rw [expr]; exact sector_sum _ _ (fun k ↦ normSq_nonneg _) (fun k ↦ perm_root hn σ (dspec k))

private noncomputable abbrev arcSum {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℂ) :=
  ∑ i, ∑ j, (P i j : ℂ) * (star (x i) * (x i - x j))

private lemma doubly {n : ℕ} (hn : 2 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hp : P ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → ℂ) : sector n (arcSum P x) := by
  classical
  obtain ⟨w, hw, _, h⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hp
  have perm (σ : Equiv.Perm (Fin n)) : arcSum (σ.permMatrix ℝ) x = energy (σ.permMatrix ℂ) x := by
    dsimp only [arcSum, energy, dotProduct]; rw [permMatrix_mulVec]
    apply sum_congr rfl; intro i _
    rw [sum_eq_single (σ i)]
    · simp [Equiv.Perm.permMatrix]
    · intro j _ ne; simp [Equiv.Perm.permMatrix, ne.symm]
    · simp
  have linear : arcSum P x = ∑ σ, (w σ : ℂ) * arcSum (σ.permMatrix ℝ) x := by
    rw [← h]; dsimp only [arcSum]; simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ofReal_sum, ofReal_mul, sum_mul, mul_assoc, mul_sum]
    apply Eq.trans (sum_congr rfl fun i _ ↦ sum_comm); rw [sum_comm]
  rw [linear]; apply sector_sum _ _ hw; intro σ; rw [perm]; exact perm_energy hn σ x

private noncomputable abbrev cx {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) := P.map (algebraMap ℝ ℂ)

private lemma positive {n : ℕ} (hn : 2 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hp : P ∈ rowStochastic ℝ (Fin n)) (pos : ∀ i j, 0 < P i j) {z : ℂ}
    (hz : z ∈ spectrum ℂ (cx P)) : sector n (1 - z) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨r, u, _, hu, stat, _⟩ := (MetaMathlibExt.Matrix.isIrreducible_of_pos
    (A := Pᵀ) (fun i j ↦ pos j i)).perron_frobenius
  rw [mulVec_transpose] at stat
  have mass : 0 < ∑ i, u i := sum_pos (fun i _ ↦ hu i) univ_nonempty
  have val : r = 1 := by
    have e := congrArg (fun v : Fin n → ℝ ↦ v ⬝ᵥ 1) stat
    rw [← dotProduct_mulVec, hp.2, smul_dotProduct, smul_eq_mul] at e
    simp only [dotProduct, Pi.one_apply, mul_one] at e
    exact mul_right_cancel₀ mass.ne' (by rw [one_mul]; exact e.symm)
  subst r; rw [one_smul] at stat
  let p (i : Fin n) := u i / ∑ j, u j
  have pp (i) := div_pos (hu i) mass
  have ple (i) : p i ≤ 1 := (div_le_one mass).mpr (single_le_sum (fun j _ ↦ (hu j).le) (mem_univ i))
  have bal (j) : ∑ i, p i * P i j = p j := by
    dsimp [p]; simp_rw [div_mul_eq_mul_div]; rw [← sum_div]
    exact congrArg (· / ∑ i, u i) (congrFun stat j)
  let D : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦ p i * P i j + if i = j then 1 - p i else 0
  have ds : D ∈ doublyStochastic ℝ (Fin n) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun i j ↦ add_nonneg (mul_nonneg (pp i).le (hp.1 i j)) ?_, ?_, ?_⟩
    · split_ifs <;> simp [ple]
    · intro i; simp [D, sum_add_distrib, ← mul_sum, sum_row_of_mem_rowStochastic hp]
    · intro j; simp [D, sum_add_distrib, bal]
  obtain ⟨x, xn, eig⟩ := eigenvector.mp hz
  let m := ∑ i, p i * normSq (x i)
  have pm : 0 < m := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact xn (funext h)
    exact sum_pos' (fun i _ ↦ mul_nonneg (pp i).le (normSq_nonneg _))
      ⟨i, mem_univ i, mul_pos (pp i) (normSq_pos.mpr hi)⟩
  have e : arcSum D x = (m : ℂ) * (1 - z) := by
    dsimp only [arcSum, m]; rw [ofReal_sum, sum_mul]; apply sum_congr rfl; intro i _
    have row : ∑ j, (P i j : ℂ) = 1 := by exact_mod_cast sum_row_of_mem_rowStochastic hp i
    have ev : ∑ j, (P i j : ℂ) * x j = z * x i := congrFun eig i
    calc ∑ j, (D i j : ℂ) * (star (x i) * (x i - x j)) =
        (p i : ℂ) * star (x i) * ∑ j, ((P i j : ℂ) * x i - (P i j : ℂ) * x j) := by
          rw [mul_sum]; apply sum_congr rfl; intro j _; by_cases eq : i = j
          · subst j; simp [D]
          · simp [D, eq]; ring
         _ = _ := by
           rw [sum_sub_distrib, ← sum_mul, row, ev, ofReal_mul, normSq_eq_conj_mul_self]
           change (p i : ℂ) * star (x i) * (1 * x i - z * x i) =
             (p i : ℂ) * (star (x i) * x i) * (1 - z); ring
  have h := doubly hn D ds x
  rw [e] at h; dsimp only [sector] at h ⊢
  rw [im_ofReal_mul, re_ofReal_mul, abs_mul, abs_of_pos pm] at h
  exact le_of_mul_le_mul_left (by simpa [mul_left_comm] using h : m * |(1 - z).im| ≤ m * _) pm

-- Mixing with uniform transitions preserves left eigenvectors for z ≠ 1 and multiplies
-- their eigenvalue by 1-t: the entries of each such vector sum to zero.
private lemma general {n : ℕ} (hn : 2 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hp : P ∈ rowStochastic ℝ (Fin n)) {z : ℂ} (hz : z ∈ spectrum ℂ (cx P)) : sector n (1 - z) := by
  let : NeZero n := ⟨by omega⟩
  by_cases trivial : z = 1
  · simp [trivial, sector]
  obtain ⟨x, xn, eig⟩ := eigenvector.mp (show z ∈ spectrum ℂ (cx P)ᵀ by simpa using hz)
  rw [mulVec_transpose] at eig
  have row (i) : ∑ j, (P i j : ℂ) = 1 := by exact_mod_cast sum_row_of_mem_rowStochastic hp i
  have xs : ∑ i, x i = 0 := by
    have eq : (∑ j, ∑ i, x i * (P i j : ℂ)) = z * ∑ i, x i := by
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ congrFun eig j
    rw [sum_comm] at eq; simp_rw [← mul_sum, row, mul_one] at eq
    have vanish : (z - 1) * (∑ i, x i) = 0 := by linear_combination -eq
    exact (mul_eq_zero.mp vanish).resolve_left (sub_ne_zero.mpr trivial)
  let T (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦ (1 - t) * P i j + t / n
  have approx (t : ℝ) (ht : 0 < t) (h1 : t < 1) : sector n (1 - ((1 - t : ℝ) : ℂ) * z) := by
    have np : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have pos (i j) : 0 < T t i j :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1.le) (hp.1 i j)) (div_pos ht np)
    have rows (i) : ∑ j, T t i j = 1 := by
      simp [T, sum_add_distrib, ← mul_sum, sum_row_of_mem_rowStochastic hp]
      field_simp; ring
    apply positive hn _ (mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ (pos i j).le, rows⟩) pos
    rw [← spectrum_transpose]; refine eigenvector.mpr ⟨x, xn, ?_⟩; rw [mulVec_transpose]; ext j
    have ev : ∑ i, x i * (P i j : ℂ) = z * x j := congrFun eig j
    calc ∑ i, x i * ((T t i j : ℝ) : ℂ) =
        ((1 - t : ℝ) : ℂ) * ∑ i, x i * (P i j : ℂ) + (∑ i, x i) * ((t / n : ℝ) : ℂ) := by
          rw [mul_sum, sum_mul, ← sum_add_distrib]; apply sum_congr rfl; intro i _
          simp [T]; ring
         _ = _ := by rw [ev, xs, zero_mul, add_zero]; change _ = _ * x j; ring
  let f (t : ℝ) := 1 - ((1 - t : ℝ) : ℂ) * z
  have c : Continuous f := by dsimp [f]; fun_prop
  have H : |(f 0).im| ≤ Real.cot (Real.pi / n) * (f 0).re := by
    apply le_of_tendsto_of_tendsto
      ((((Complex.continuous_im.comp c).abs).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (((continuous_const.mul (Complex.continuous_re.comp c)).tendsto 0).mono_left
        nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact approx t ht.1 ht.2
  simpa [sector, f] using H

end StochasticSector

open StochasticSector in
/-- **Dmitriev–Dynkin sector bound for stochastic eigenvalues.** If an $n\times n$ real
matrix is entrywise nonnegative with each row summing to one, $n\ge2$, every complex
eigenvalue $z$ satisfies $|\operatorname{Im}z|\le\cot(\pi/n)(1-\operatorname{Re}z)$.

Source: R. Agaev and P. Chebotarev, *On the spectra of nonsymmetric Laplacian matrices*,
Linear Algebra Appl. 399 (2005), 157–168, [DOI](https://doi.org/10.1016/j.laa.2004.09.003),
read in [arXiv:math/0508176v1](https://arxiv.org/pdf/math/0508176v1), §1 p. 2, (4).
They attribute the Laplacian angle bound to Dmitriev and Dynkin [7] (not read) and give
the correspondence $L=\alpha(I-P)$. This is its stochastic Cartesian form. -/
theorem abs_im_le_cot_mul_one_sub_re_of_rowStochastic {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ rowStochastic ℝ (Fin n))
    {z : ℂ} (hz : z ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ))) :
    |z.im| ≤ Real.cot (Real.pi / n) * (1 - z.re) := by
  simpa [sector] using general hn P hP hz

open Complex StochasticSector in
/-- **The directed cycle attains the stochastic sector bound.** For $n\ge2$ the directed
$n$-cycle has the eigenvalue $z=\exp(2\pi i/n)$, and
$|\operatorname{Im}z|=\cot(\pi/n)(1-\operatorname{Re}z)$.

Source: R. Agaev and P. Chebotarev, *On the spectra of nonsymmetric Laplacian matrices*,
Linear Algebra Appl. 399 (2005), 157–168, [DOI](https://doi.org/10.1016/j.laa.2004.09.003),
read in [arXiv:math/0508176v1](https://arxiv.org/pdf/math/0508176v1), §4 p. 8, (17)–(18),
for the circulant permutation and its characteristic polynomial $X^n-1$. They display the
negative-angle root; the positive-angle equality is derived here. -/
theorem directed_cycle_attains_stochastic_sector {n : ℕ} (hn : 2 ≤ n) :
    let P := (finRotate n).permMatrix ℝ
    let z := Complex.exp (2 * Real.pi * Complex.I / n)
    P ∈ rowStochastic ℝ (Fin n) ∧ z ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)) ∧
      |z.im| = Real.cot (Real.pi / n) * (1 - z.re) := by
  let : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  intro P z
  refine ⟨permMatrix_mem_rowStochastic, eigenvector.mpr ?_, ?_⟩
  · let v (i : Fin n) := z ^ i.val
    refine ⟨v, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congrFun h (0 : Fin n)), ?_⟩
    have cm : P.map (algebraMap ℝ ℂ) = (finRotate n).permMatrix ℂ := by
      ext i j
      change (((finRotate n).toPEquiv.toMatrix i j : ℝ) : ℂ) = _
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
      split_ifs <;> norm_num
    rw [cm, permMatrix_mulVec]; ext i
    have root : z ^ n = 1 := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
    change z ^ (finRotate n i).val = z * z ^ i.val
    by_cases last : i.val + 1 < n
    · simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt last, pow_succ']
    · have e : i.val + 1 = n := by omega
      rw [finRotate_apply, Fin.val_add]
      have lastPower : z * z ^ i.val = 1 := by rw [← pow_succ', e, root]
      simp [lastPower, e]
  · let b := Real.pi / n
    have pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have bp : 0 < b := div_pos Real.pi_pos pos
    have small : b ≤ Real.pi / 2 := by dsimp [b]; gcongr; exact_mod_cast hn
    have sb := Real.sin_pos_of_pos_of_lt_pi bp (by linarith [Real.pi_pos])
    have cb := Real.cos_nonneg_of_mem_Icc
      (show b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], small⟩)
    have form : z = Complex.exp (((2 * b : ℝ) : ℂ) * I) := by dsimp [z, b]; push_cast; ring
    rw [form, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re, Real.cot_eq_cos_div_sin, Real.sin_two_mul,
      Real.cos_two_mul_eq_one_sub, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) sb.le) cb)]
    change _ = Real.cos b / Real.sin b * _; field_simp; ring

end Matrix
