/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectrum of the unscaled centro-skew tridiagonal matrix

Factoring through the consecutive differences reduces the characteristic polynomial to that
of the skew tridiagonal matrix one size smaller. Sine modes give the nonconstant labels.
In positive even order the extra zero root is defective: the constant vector ends a
nontrivial chain.
-/

open Matrix Polynomial

namespace Matrix.CentroSkew

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- **Unscaled centro-skew tridiagonal matrix with opposite endpoint corrections.**

In order $n\ge2$, the subdiagonal entries are $-1$, the superdiagonal entries are $1$, and
the endpoint diagonal entries are $-1$ and $1$ respectively. All other entries vanish. The
same entry formula gives the empty matrix in order zero and the zero matrix in order one.

Source: A. Behn, K. R. Driessel and I. R. Hentzel, *The Eigen-Problem for Some Special
Near-Toeplitz Centro-Skew Tridiagonal Matrices*,
[arXiv:1101.5788v1, p. 1](https://arxiv.org/pdf/1101.5788v1#page=1). The authors take
$n\ge2$; the entry formula at smaller sizes is extended here. -/
@[expose] public noncomputable def tridiagonal (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    (if j.val = i.val + 1 then 1 else 0) - (if i.val = j.val + 1 then 1 else 0) +
      (if i.val + 1 = n ∧ j = i then 1 else 0) - (if i.val = 0 ∧ j = i then 1 else 0)

private noncomputable def K (m : ℕ) : Mat m := Matrix.of fun i j ↦
  (if j.val = i.val + 1 then 1 else 0) - (if i.val = j.val + 1 then 1 else 0)
private noncomputable def lam {m : ℕ} (j : Fin m) : ℂ :=
  2 * Complex.I * (Real.cos (((j.val : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)) : ℂ)
private noncomputable def lift (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℂ := Matrix.of fun i j ↦
  (if i = j.castSucc then 1 else 0) + (if i = j.succ then 1 else 0)
private noncomputable def diff (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦
  (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0)

section

private lemma sum_lift_succ (m : ℕ) (i j : Fin (m + 1)) :
    (∑ k : Fin m, if j = k.succ then lift m i k else 0) =
      (if j.val = i.val + 1 then 1 else 0) + (if j.val ≠ 0 ∧ j = i then 1 else 0) := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · have hk (k : Fin m) : 0 ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp [hk]
  · simp only [Fin.succ_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [lift, Fin.ext_iff, eq_comm]

private lemma sum_lift_castSucc (m : ℕ) (i j : Fin (m + 1)) :
    (∑ k : Fin m, if j = k.castSucc then lift m i k else 0) =
      (if j.val ≠ m ∧ j = i then 1 else 0) + (if i.val = j.val + 1 then 1 else 0) := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · have h : i.val ≠ m + 1 := Nat.ne_of_lt i.isLt
    have hk (k : Fin m) : Fin.last m ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
    simp [h, hk]
  · simp only [Fin.castSucc_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [lift, Fin.ext_iff, eq_comm, (Nat.ne_of_lt k.isLt).symm]

/- Factoring `tridiagonal` as lift after difference accounts for both endpoint corrections. -/
private theorem lift_mul_diff (m : ℕ) : lift m * diff m = tridiagonal (m + 1) := by
  ext i j
  simp only [Matrix.mul_apply, diff, Matrix.of_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, sum_lift_succ, sum_lift_castSucc, tridiagonal, Nat.add_right_cancel_iff]
  by_cases h : j = i
  · subst j
    simp [ite_not]
    split_ifs <;> norm_num
  · simp [h]

/- In the reverse product the two diagonal contributions cancel. -/
private theorem diff_mul_lift (m : ℕ) : diff m * lift m = K m := by
  ext i j
  simp only [Matrix.mul_apply, diff, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [lift, K, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    Nat.add_right_cancel_iff, eq_comm]
  ring

/- The larger matrix has the characteristic polynomial of `K` times one extra `X`. -/
private theorem charpoly_reduction (m : ℕ) :
    (tridiagonal (m + 1)).charpoly = X * (K m).charpoly := by
  simpa [lift_mul_diff, diff_mul_lift] using
    Matrix.charpoly_mul_comm_of_le (lift m) (diff m) (by simp)

end

section

open Complex Matrix

/- With a zero at either boundary, the action of `K` is a difference of neighbors. -/
private lemma mulVec_K_padded {m : ℕ} (f : ℕ → ℂ) (h₀ : f 0 = 0) (h₁ : f (m + 1) = 0)
    (i : Fin m) : ((K m).mulVec (fun k ↦ f (k.val + 1))) i = f (i.val + 2) - f i.val := by
  classical
  simp only [Matrix.mulVec, dotProduct, K, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib]
  congr 1
  · by_cases h : i.val + 1 < m
    · let t : Fin m := ⟨i.val + 1, h⟩
      have he (k : Fin m) : k.val = i.val + 1 ↔ k = t := by
        change k.val = t.val ↔ k = t
        exact Fin.ext_iff.symm
      simp [he, t]
    · have he (k : Fin m) : k.val ≠ i.val + 1 := by omega
      have hm : i.val + 2 = m + 1 := by omega
      simp [he, hm, h₁]
  · cases hi : i.val with
    | zero => simp [h₀]
    | succ r =>
      let t : Fin m := ⟨r, by omega⟩
      have he (k : Fin m) : r = k.val ↔ k = t := by
        rw [Fin.ext_iff]
        exact eq_comm
      simp [he, t]

private noncomputable def sineTerm (θ : ℝ) (n : ℕ) : ℂ :=
  I ^ n * (Real.sin ((n : ℝ) * θ) : ℂ)

/- The sine addition formulas give the same two-step difference at every index. -/
private lemma sineTerm_step (θ : ℝ) (n : ℕ) :
    sineTerm θ (n + 2) - sineTerm θ n = 2 * I * (Real.cos θ : ℂ) * sineTerm θ (n + 1) := by
  have h : Real.sin ((↑(n + 2 : ℕ) : ℝ) * θ) + Real.sin ((n : ℝ) * θ) =
      2 * Real.cos θ * Real.sin ((↑(n + 1 : ℕ) : ℝ) * θ) := by
    let x := (↑(n + 1 : ℕ) : ℝ) * θ
    change _ = 2 * Real.cos θ * Real.sin x
    rw [show (↑(n + 2 : ℕ) : ℝ) * θ = x + θ by dsimp [x]; push_cast; ring,
      show (n : ℝ) * θ = x - θ by dsimp [x]; push_cast; ring, Real.sin_add, Real.sin_sub]
    ring
  have hc := congrArg ((↑) : ℝ → ℂ) h
  push_cast at hc
  unfold sineTerm
  calc
    _ = -(I ^ n) * ((Real.sin ((↑(n + 2 : ℕ) : ℝ) * θ) : ℂ) + Real.sin ((n : ℝ) * θ)) := by
      rw [pow_add, I_sq]; ring
    _ = 2 * (I ^ n * I ^ 2) * (Real.cos θ : ℂ) * Real.sin ((↑(n + 1 : ℕ) : ℝ) * θ) := by
      push_cast
      rw [hc, I_sq]; ring
    _ = _ := by rw [pow_succ]; ring

/- Each discrete sine mode supplies an eigenvalue of `K`, including in dimension one. -/
private theorem hasEigenvalue_K_lam {m : ℕ} (j : Fin m) :
    Module.End.HasEigenvalue (K m).mulVecLin (lam j) := by
  let θ : ℝ := ((j.val : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)
  let v : Fin m → ℂ := fun k ↦ sineTerm θ (k.val + 1)
  have hd : 0 < (m : ℝ) + 1 := by positivity
  have hsin : Real.sin θ ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
    · dsimp [θ]; positivity
    · dsimp [θ]
      rw [div_lt_iff₀ hd, mul_comm Real.pi]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right j.isLt 1) Real.pi_pos
  have hend : sineTerm θ (m + 1) = 0 := by
    have hang : (↑(m + 1 : ℕ) : ℝ) * θ = (↑(j.val + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [θ]; push_cast; field_simp
    rw [sineTerm, hang, Real.sin_nat_mul_pi]
    simp
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · funext i
    change (K m).mulVec (fun k ↦ sineTerm θ (k.val + 1)) i = _
    rw [mulVec_K_padded _ (by simp [sineTerm]) hend]
    exact sineTerm_step θ i.val
  · intro hv
    have h := congrFun hv (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin m)
    change sineTerm θ 1 = 0 at h
    have hs : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin
    apply mul_ne_zero I_ne_zero hs
    simpa only [sineTerm, pow_one, Nat.cast_one, one_mul] using h

end

section

private theorem labelAngle_mem_Icc {m : ℕ} (j : Fin m) :
    ((j.val : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity), mul_comm Real.pi]
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  exact_mod_cast Nat.succ_le_succ j.isLt.le

/- The cosine labels are pairwise distinct. -/
private theorem lam_injective (m : ℕ) : Function.Injective (@lam m) := by
  intro i j hij
  rw [lam, lam, mul_right_inj' (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    Complex.ofReal_inj] at hij
  have h := Real.injOn_cos (labelAngle_mem_Icc i) (labelAngle_mem_Icc j) hij
  rw [div_left_inj₀ (by positivity), mul_left_inj' Real.pi_ne_zero, add_left_inj] at h
  exact Fin.ext (by exact_mod_cast h)

/- A label vanishes exactly when its angle is the midpoint of `[0, π]`. -/
private theorem lam_eq_zero_iff {m : ℕ} (j : Fin m) : lam j = 0 ↔ 2 * (j.val + 1) = m + 1 := by
  have hmid : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [lam, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    Complex.ofReal_eq_zero, ← Real.cos_pi_div_two,
    Real.injOn_cos.eq_iff (labelAngle_mem_Icc j) hmid,
    div_eq_div_iff (by positivity) two_ne_zero]
  rw [show ((j.val : ℝ) + 1) * Real.pi * 2 = (2 * (j.val + 1 : ℝ)) * Real.pi by ring,
    mul_comm Real.pi, mul_left_inj' Real.pi_ne_zero]
  norm_cast

/- When `m + 1` is odd, there is no middle index and no label vanishes. -/
private theorem lam_ne_zero_of_odd {m : ℕ} (ho : Odd (m + 1)) (j : Fin m) : lam j ≠ 0 := by
  intro hj
  obtain ⟨k, hk⟩ := ho
  have := (lam_eq_zero_iff j).mp hj
  omega

end

section

variable {n : ℕ} (M : Mat n)

/- A full set of distinct eigenvalues gives a basis with exactly the prescribed labels. -/
private theorem exists_eigenbasis_of_injective_labels (d : Fin n → ℂ) (hd : Function.Injective d)
    (he : ∀ j, Module.End.HasEigenvalue M.mulVecLin (d j)) :
    ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ), ∀ j, M *ᵥ b j = d j • b j := by
  classical
  choose v hv using fun j ↦ (he j).exists_hasEigenvector
  have hi := Module.End.eigenvectors_linearIndependent' M.mulVecLin d hd v hv
  refine ⟨basisOfPiSpaceOfLinearIndependent hi, ?_⟩
  intro j
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  exact (hv j).apply_eq_smul

private theorem toMatrix_eq_diagonal_of_eigenbasis (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (d : Fin n → ℂ) (hb : ∀ j, M *ᵥ b j = d j • b j) :
    M.mulVecLin.toMatrix b b = diagonal d := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [LinearMap.toMatrix_apply, hb]
  · simp [LinearMap.toMatrix_apply, hb, h]

/- The characteristic polynomial is the product over the supplied labels in an eigenbasis. -/
private theorem charpoly_of_eigenbasis (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (d : Fin n → ℂ) (hb : ∀ j, M *ᵥ b j = d j • b j) :
    M.charpoly = ∏ j, (X - C (d j)) := by
  rw [← M.charpoly_mulVecLin, ← M.mulVecLin.charpoly_toMatrix b,
    toMatrix_eq_diagonal_of_eigenbasis M b d hb, charpoly_diagonal]

/- A full set of distinct eigenvalues gives the complete factorization of the charpoly. -/
private theorem charpoly_of_injective_labels (d : Fin n → ℂ) (hd : Function.Injective d)
    (he : ∀ j, Module.End.HasEigenvalue M.mulVecLin (d j)) : M.charpoly = ∏ j, (X - C (d j)) := by
  obtain ⟨b, hb⟩ := exists_eigenbasis_of_injective_labels M d hd he
  exact charpoly_of_eigenbasis M b d hb

/- For a matrix with an eigenbasis, the image and the kernel intersect only at zero. -/
private theorem eq_zero_of_eigenbasis_of_mulVec_chain (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (d : Fin n → ℂ) (hb : ∀ j, M *ᵥ b j = d j • b j)
    (v w : Fin n → ℂ) (hv : M *ᵥ v = w) (hw : M *ᵥ w = 0) : w = 0 := by
  have coord (x : Fin n → ℂ) (j : Fin n) : d j * b.repr x j = b.repr (M *ᵥ x) j := by
    have h := congrFun (M.mulVecLin.toMatrix_mulVec_repr b b x) j
    rwa [toMatrix_eq_diagonal_of_eigenbasis M b d hb, mulVec_diagonal] at h
  apply b.repr.injective
  ext j
  have hvj := coord v j
  have hwj := coord w j
  rw [hv] at hvj
  rw [hw, map_zero, Finsupp.zero_apply] at hwj
  rcases mul_eq_zero.mp hwj with hd | hzero
  · simpa [hd] using hvj.symm
  · simpa using hzero

end

section

open Matrix

/- The row action is a difference of neighbors, repeating the endpoint when a neighbor
would lie outside the index set. -/
private theorem R_mulVec_apply {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    ((tridiagonal n) *ᵥ x) i =
      x ⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩ -
      x ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  let a : Fin n := ⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩
  let b : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
  have hrow (j : Fin n) : tridiagonal n i j =
      (if j = a then 1 else 0) - (if j = b then 1 else 0) := by
    simp only [tridiagonal, Matrix.of_apply, Fin.ext_iff, a, b]
    split_ifs <;> first | norm_num; done | exfalso; omega
  change ((tridiagonal n) *ᵥ x) i = x a - x b
  simp [Matrix.mulVec, dotProduct, hrow, sub_mul, Finset.sum_sub_distrib, ite_mul]

/- The vector with entries `0, 1, 1, 2, 2, …`, starting at index zero. -/
private def evenChainVec (n : ℕ) (i : Fin n) : ℂ := ((i.val + 1) / 2 : ℕ)

/- In even dimension the difference of the two neighbors is one, including at the last row. -/
private theorem R_mulVec_evenChainVec {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    (tridiagonal n) *ᵥ evenChainVec n = fun _ ↦ 1 := by
  obtain ⟨k, hk⟩ := he
  funext i
  rw [R_mulVec_apply]
  simp only [evenChainVec]
  have hstep : (min (i.val + 1) (n - 1) + 1) / 2 = (i.val - 1 + 1) / 2 + 1 := by
    have := i.isLt
    omega
  rw [hstep, Nat.cast_add, Nat.cast_one]
  abel

/- A constant vector is killed because both neighbor values are equal. -/
private theorem R_mulVec_one (n : ℕ) : (tridiagonal n) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
  funext i
  simp [R_mulVec_apply]

/- In every positive even dimension, `tridiagonal n` has a length-two chain at zero. -/
private theorem even_chain {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ∃ v w : Fin n → ℂ, w ≠ 0 ∧ (tridiagonal n) *ᵥ v = w ∧ (tridiagonal n) *ᵥ w = 0 := by
  refine ⟨evenChainVec n, fun _ ↦ 1, ?_, R_mulVec_evenChainVec hn he, R_mulVec_one n⟩
  intro h
  exact one_ne_zero (congrFun h ⟨0, by omega⟩)

end

section

private theorem zero_mode_labels {m : ℕ} (hx : Function.Injective (@lam m))
    (hnz : ∀ j : Fin m, lam j ≠ 0) :
    Function.Injective (Fin.cases (0 : ℂ) (@lam m)) := by
  intro i j
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simp
  · intro h
    exact (hnz b h.symm).elim
  · intro h
    exact (hnz a h).elim
  · intro h
    exact congrArg Fin.succ (hx h)

private theorem all_labels_eigen {m : ℕ} (M : Mat (m + 1))
    (h : M.charpoly = X * ∏ j : Fin m, (X - C (lam j))) (i : Fin (m + 1)) :
    Module.End.HasEigenvalue M.mulVecLin (Fin.cases (0 : ℂ) (@lam m) i) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin, h]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Polynomial.IsRoot]
  · change (X * ∏ l : Fin m, (X - C (lam l))).eval (lam j) = 0
    simp only [eval_mul, eval_X, eval_prod, eval_sub, eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]

end

private theorem product_formula (m : ℕ) :
    (tridiagonal (m + 1)).charpoly = X * ∏ j : Fin m, (X - C (lam j)) := by
  rw [charpoly_reduction,
    charpoly_of_injective_labels (K m) lam (lam_injective m) hasEigenvalue_K_lam]

/-- **Characteristic polynomial of the unscaled centro-skew tridiagonal matrix.**

For the order-$n$ ($n≥2$) tridiagonal matrix $R_n$ with subdiagonal $-1$, superdiagonal $1$,
endpoint diagonal entries $-1,1$ and all other entries zero, the complex characteristic polynomial
is $X\prod_{j=1}^{n-1}(X-2i\cos(j\pi/n))$. This includes multiplicities: in even order, the
middle cosine supplies a second zero eigenvalue.

Source: A. Behn, K. R. Driessel and I. R. Hentzel, *The Eigen-Problem for Some Special
Near-Toeplitz Centro-Skew Tridiagonal Matrices*,
[arXiv:1101.5788v1, Proposition 6, p. 7](https://arxiv.org/pdf/1101.5788v1#page=7).
The eigenvalue list is stated there, and the even-order double zero is noted on p. 2. The
characteristic-polynomial formulation is proved here. -/
public theorem charpoly_tridiagonal (n : ℕ) (hn : 2 ≤ n) :
    (tridiagonal n).charpoly = X * ∏ j : Fin (n - 1),
      (X - C (2 * Complex.I * (Real.cos (((j.val : ℝ) + 1) * Real.pi / n) : ℂ))) := by
  cases n with
  | zero => omega
  | succ m =>
    simpa only [Nat.succ_sub_one, lam, Nat.cast_succ] using product_formula m

/-- **The unscaled centro-skew tridiagonal matrix is diagonalizable exactly in odd order.**

Let $R_n$ have subdiagonal $-1$, superdiagonal $1$, diagonal endpoints $-1,1$, and zeros
elsewhere. For $n\ge2$, the space $\mathbb C^n$ has a basis of eigenvectors of $R_n$ if and
only if $n$ is odd. In particular the repeated zero in even order is not semisimple.

Source: A. Behn, K. R. Driessel and I. R. Hentzel, *The Eigen-Problem for Some Special
Near-Toeplitz Centro-Skew Tridiagonal Matrices*,
[arXiv:1101.5788v1, Proposition 6, p. 7](https://arxiv.org/pdf/1101.5788v1#page=7), gives
the eigenvalues. The diagonalizability criterion is proved here. -/
public theorem tridiagonal_eigenbasis_iff_odd (n : ℕ) (hn : 2 ≤ n) :
    (∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (d : Fin n → ℂ),
      ∀ j, tridiagonal n *ᵥ b j = d j • b j) ↔ Odd n := by
  constructor
  · rintro ⟨b, d, hb⟩
    by_contra h
    obtain ⟨v, w, hw, hvw, hw0⟩ := even_chain hn (Nat.not_odd_iff_even.mp h)
    exact hw (eq_zero_of_eigenbasis_of_mulVec_chain (tridiagonal n) b d hb v w hvw hw0)
  · intro ho
    cases n with
    | zero => omega
    | succ m =>
      let d : Fin (m + 1) → ℂ := Fin.cases (0 : ℂ) (@lam m)
      have hi : Function.Injective d := zero_mode_labels (lam_injective m) (lam_ne_zero_of_odd ho)
      obtain ⟨b, hb⟩ := exists_eigenbasis_of_injective_labels (tridiagonal (m + 1)) d hi
        (all_labels_eigen _ (product_formula m))
      exact ⟨b, d, hb⟩

end Matrix.CentroSkew
