/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Matrix.DavisKahan
import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius

/-!
# Wedin's combined residual bound for singular subspaces

In singular coordinates the left and right residuals couple in pairs. Both their sum and
their difference are needed; bounding either residual alone would permit cancellation.
Padding both sides by zeros handles the unmatched directions of a rectangular matrix.
-/

public section

open Finset
open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix

namespace Wedin

private def pad {n : ℕ} (f : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then f ⟨i, h⟩ else 0

private lemma sum_rows {m n N : ℕ} (bound : m ≤ N) (M : Matrix (Fin m) (Fin n) ℝ)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ i ∈ univ.filter (fun i : Fin m ↦ Q i.val), ∑ j, M i j ^ 2) =
    ∑ t ∈ (range N).filter Q, ∑ j, (pad (M · j) t) ^ 2 := by
  classical
  let f (t : ℕ) := if Q t then ∑ j, (pad (M · j) t) ^ 2 else 0
  rw [sum_filter, sum_filter]
  change _ = ∑ t ∈ range N, f t
  have eq : (∑ i : Fin m, f i.val) = ∑ t ∈ range N, f t := by
    rw [Fin.sum_univ_eq_sum_range]
    apply sum_subset (range_mono bound); intro i _ hn
    have hi : ¬ i < m := by simpa using hn
    simp [f, pad, hi]
  simpa [f, pad] using eq

private lemma norm_sq_sum {m n N : ℕ} (bound : m ≤ N) (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ t ∈ range N, ∑ j, (pad (M · j) t) ^ 2 := by
  rw [← EckartYoungFrobenius.frobSq_eq_norm_sq, EckartYoungFrobenius.frobSq]
  simpa using sum_rows bound M (fun _ ↦ True)

private lemma norm_transpose_mul_sq {m n : ℕ} (P : orthogonalGroup (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖(P : Matrix (Fin m) (Fin m) ℝ)ᵀ * M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_mul_of_orthonormalCols]
  simpa only [transpose_transpose] using (mem_orthogonalGroup_iff _ _).mp P.prop

private lemma angles_sum {m d N : ℕ} (bound : m ≤ N) (P : orthogonalGroup (Fin m) ℝ)
    (e : Fin d ↪ Fin m) (X : Matrix (Fin m) (Fin d) ℝ) (hX : Xᵀ * X = 1)
    (Q : ℕ → Prop) [DecidablePred Q] (hq : ∀ i : Fin m, Q i ↔ i ∉ Set.range e) :
    let p : Matrix (Fin m) (Fin m) ℝ := P
    sinPrincipalAnglesNorm (p.submatrix id e) X ^ 2 =
      ∑ t ∈ (range N).filter Q, ∑ j, (pad (fun i ↦ (pᵀ * X) i j) t) ^ 2 := by
  classical
  intro p; rw [sinPrincipalAnglesNorm_sq_eq_sum_compl P e X hX, ← sum_rows bound (pᵀ * X) Q]
  congr 1; ext i; simp [hq, Set.mem_range]

-- A complementary singular value s and an approximate singular value t give one
-- symmetric two-by-two residual block, with gains |s-t| and s+t.
private lemma pair_bound {s t δ : ℝ} (hs : 0 ≤ s) (hd : 0 < δ) (ht : δ ≤ t)
    (gap : δ ≤ |s - t|) (x y : ℝ) :
    δ ^ 2 * (x ^ 2 + y ^ 2) ≤ (s * y - t * x) ^ 2 + (s * x - t * y) ^ 2 := by
  have h := pow_le_pow_left₀ hd.le gap 2
  rw [sq_abs] at h
  have lo := mul_le_mul_of_nonneg_right h (sq_nonneg (x + y))
  have hi := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hd.le (show δ ≤ s + t by linarith) 2) (sq_nonneg (x - y))
  nlinarith only [lo, hi]

private abbrev rect {m n : ℕ} (s : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then s j else 0

private def sigmaAt {n : ℕ} (m : ℕ) (s : Fin n → ℝ) (t : ℕ) : ℝ :=
  if t < m then pad s t else 0

private lemma rect_left {m n k : ℕ} (s : Fin n → ℝ) (Y : Matrix (Fin n) (Fin k) ℝ)
    (t : ℕ) (j : Fin k) : pad (fun i ↦ ((rect (m := m) s) * Y) i j) t =
      sigmaAt m s t * pad (Y · j) t := by
  classical
  by_cases hm : t < m <;> by_cases hn : t < n <;>
    simp only [pad, sigmaAt, hm, hn, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]
  · rw [Matrix.mul_apply, sum_eq_single (⟨t, hn⟩ : Fin n)]
    · simp [rect]
    · intro i _ hi; simp [rect, show t ≠ i.val from fun eq ↦ hi (Fin.ext eq.symm)]
    · simp
  · rw [Matrix.mul_apply]; apply sum_eq_zero; intro i _
    simp [rect, show t ≠ i.val from fun eq ↦ hn (eq ▸ i.isLt)]

private lemma rect_right {m n k : ℕ} (s : Fin n → ℝ) (X : Matrix (Fin m) (Fin k) ℝ)
    (t : ℕ) (j : Fin k) : pad (fun i ↦ ((rect (m := m) s)ᵀ * X) i j) t =
      sigmaAt m s t * pad (X · j) t := by
  classical
  by_cases hn : t < n <;> by_cases hm : t < m <;>
    simp only [pad, sigmaAt, hm, hn, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]
  · rw [Matrix.mul_apply, sum_eq_single (⟨t, hm⟩ : Fin m)]
    · simp [rect]
    · intro i _ hi; simp [rect, transpose_apply, show i.val ≠ t from fun eq ↦ hi (Fin.ext eq)]
    · simp
  · rw [Matrix.mul_apply]; apply sum_eq_zero; intro i _
    simp [rect, transpose_apply, show i.val ≠ t from fun eq ↦ hm (eq ▸ i.isLt)]

end Wedin

open Wedin in
/-- **Wedin's combined sine theorem for singular subspaces.** In a full real rectangular SVD,
select equally indexed left and right columns. Suppose the approximate orthonormal frames have
nonnegative diagonal values at least $\delta>0$, at distance at least $\delta$ from every
unselected paired singular value. The sum of the two squared Frobenius sine norms times
$\delta^2$ is bounded by the sum of the squared Frobenius norms of the two residuals.

Source: G. W. Stewart, *Perturbation Theory for the Singular Value Decomposition*,
in *SVD and Signal Processing II* (Elsevier, 1991); read in the September 1990
[UMIACS-TR-90-124 / CS-TR-2539 report](https://hdl.handle.net/1903/552),
§7 pp. 10–11, Theorem 4 (5)–(7), attributing the result to P.-Å. Wedin. Stewart uses the
selected singular vectors of a perturbed matrix and assumes at least as many rows as columns.
The formulation for arbitrary approximate orthonormal frames and either shape is derived here. -/
theorem wedin_sinTheta {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : orthogonalGroup (Fin m) ℝ) (V : orthogonalGroup (Fin n) ℝ) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i)
    (svd : A = (U : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.of (fun i j ↦ if i.val = j.val then s j else 0) * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (e : Fin k ↪ Fin m) (f : Fin k ↪ Fin n) (paired : ∀ j, (e j).val = (f j).val)
    (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin k) ℝ)
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (t : Fin k → ℝ) {δ : ℝ} (hd : 0 < δ)
    (ghost : ∀ j, δ ≤ t j)
    (gap : ∀ i : Fin n, i.val < m → i ∉ Set.range f → ∀ j, δ ≤ |s i - t j|) :
    let u : Matrix (Fin m) (Fin m) ℝ := U
    let v : Matrix (Fin n) (Fin n) ℝ := V
    δ ^ 2 * (sinPrincipalAnglesNorm (u.submatrix id e) X ^ 2 +
      sinPrincipalAnglesNorm (v.submatrix id f) Y ^ 2) ≤
      ‖A * Y - X * diagonal t‖ ^ 2 + ‖Aᵀ * X - Y * diagonal t‖ ^ 2 := by
  classical
  intro u v
  let N := max m n
  let Q (a : ℕ) := a ∉ Set.range (fun j ↦ (f j).val)
  have qr (i : Fin n) : Q i.val ↔ i ∉ Set.range f := by simp [Q, Set.mem_range, Fin.ext_iff]
  have ql (i : Fin m) : Q i.val ↔ i ∉ Set.range e := by
    simp [Q, Set.mem_range, Fin.ext_iff, paired]
  let B := uᵀ * X
  let C := vᵀ * Y
  let R := A * Y - X * diagonal t
  let S := Aᵀ * X - Y * diagonal t
  have hu : uᵀ * u = 1 := (mem_orthogonalGroup_iff' _ _).mp U.prop
  have hv : vᵀ * v = 1 := (mem_orthogonalGroup_iff' _ _).mp V.prop
  have rotL : uᵀ * R = rect s * C - B * diagonal t := by
    change uᵀ * (A * Y - X * diagonal t) = _
    change A = u * rect s * vᵀ at svd
    rw [svd, Matrix.mul_sub]; simp only [← Matrix.mul_assoc, hu, Matrix.one_mul, B, C]
  have rotR : vᵀ * S = (rect s)ᵀ * B - C * diagonal t := by
    change vᵀ * (Aᵀ * X - Y * diagonal t) = _
    change A = u * rect s * vᵀ at svd
    rw [svd, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_sub]
    simp only [← Matrix.mul_assoc, hv, Matrix.one_mul, C, B]
  have component {d : ℕ} (M F Z : Matrix (Fin d) (Fin k) ℝ) (eq : Z = M - F * diagonal t)
      (i : ℕ) (j) : pad (Z · j) i = pad (M · j) i - t j * pad (F · j) i := by
    by_cases hi : i < d <;> simp [pad, hi, eq, mul_diagonal, mul_comm]
  have estimate (i : ℕ) (hi : Q i) (j : Fin k) :
      δ ^ 2 * (pad (B · j) i ^ 2 + pad (C · j) i ^ 2) ≤
        pad ((uᵀ * R) · j) i ^ 2 + pad ((vᵀ * S) · j) i ^ 2 := by
    rw [component _ _ _ rotL, component _ _ _ rotR, rect_left, rect_right]
    have hn : 0 ≤ sigmaAt m s i := by
      by_cases h : i < m <;> by_cases h' : i < n <;> simp [sigmaAt, pad, h, h', hs]
    have hg : δ ≤ |sigmaAt m s i - t j| := by
      by_cases h : i < m
      · by_cases h' : i < n
        · simpa [sigmaAt, pad, h, h'] using gap ⟨i, h'⟩ h ((qr ⟨i, h'⟩).mp hi) j
        · simpa [sigmaAt, pad, h, h', abs_of_nonneg (hd.le.trans (ghost j))] using ghost j
      · simpa [sigmaAt, h, abs_of_nonneg (hd.le.trans (ghost j))] using ghost j
    exact pair_bound hn hd (ghost j) hg _ _
  rw [angles_sum (le_max_left m n) U e X hX Q ql, angles_sum (le_max_right m n) V f Y hY Q qr]
  change _ ≤ ‖R‖ ^ 2 + ‖S‖ ^ 2
  rw [← norm_transpose_mul_sq U R, ← norm_transpose_mul_sq V S,
    norm_sq_sum (le_max_left m n), norm_sq_sum (le_max_right m n)]
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  calc
    _ ≤ ∑ i ∈ (range N).filter Q, ((∑ j, pad ((uᵀ * R) · j) i ^ 2) +
        ∑ j, pad ((vᵀ * S) · j) i ^ 2) := by
      apply sum_le_sum; intro i hi; rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      exact sum_le_sum fun j _ ↦ estimate i (mem_filter.mp hi).2 j
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity

end Matrix
