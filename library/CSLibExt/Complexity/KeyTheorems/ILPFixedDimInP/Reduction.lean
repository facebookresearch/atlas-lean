/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: lattice reduction in polynomial time
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.ReductionStep
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.MaxVolumeTuple
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTimeKit.ListBasic
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith

/-!
# Integer linear programming in fixed dimension: lattice reduction in polynomial time

For the rows of an invertible rational matrix `M` of size `n + 1`, the iteration `lllIter n` of the
reduction step from the identity matrix, with a padding of the state that makes room for every step
that the potential allows, reaches an integer matrix `U` with `det U = ±1` such that the basis
`k ↦ M u_k` is reduced: its Gram–Schmidt vectors `v` satisfy `‖v_j‖² ≤ 2 ‖v_{j+1}‖²`. This is the
lattice reduction `lllRed` (`isPolyTime_lllRed`, `lllRed_spec`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open MetaMathlibExt.BitstringEncoding InnerProductSpace Matrix MathlibExt.LatticeReduction
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Classes (RatEnc toRat)

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ### Bounds on the potential -/

-- The sum of the exponents of the potential.
private def potExp (n : ℕ) : ℕ := ∑ l : Fin (n + 1), ((n + 1) - l.val)

private theorem one_le_potExp (n : ℕ) : 1 ≤ potExp n := by
  unfold potExp
  calc 1 ≤ (n + 1) - (0 : Fin (n + 1)).val := by simp
    _ ≤ ∑ l : Fin (n + 1), ((n + 1) - l.val) :=
        Finset.single_le_sum (f := fun l : Fin (n + 1) => (n + 1) - l.val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

private theorem lllPot_le {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) {B : ℝ}
    (hB : ∀ l, ‖gramSchmidt ℝ b l‖ ^ 2 ≤ B) : lllPot b ≤ B ^ potExp n := by
  unfold lllPot potExp
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun l _ => by positivity) fun l _ =>
    pow_le_pow_left₀ (by positivity) (hB l) _

private theorem lllPot_ge {n : ℕ} (b : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ l, c ≤ ‖gramSchmidt ℝ b l‖ ^ 2) : c ^ potExp n ≤ lllPot b := by
  unfold lllPot potExp
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun l _ => by positivity) fun l _ => pow_le_pow_left₀ hc0 (hc l) _

/-! ### Iterating -/

-- The iteration ends at a reduced basis: from a valid state whose padding is long enough, after
-- `|s₀| + 1` steps the matrix `U` still has `det U = ±1` and its basis satisfies the ratio
-- condition.
private theorem lllIter_spec {n : ℕ} (s0 : LState) (hM : (Mmat (n + 1) s0.1.1).det ≠ 0)
    (hU : (Umat (n + 1) s0.1.2).det = 1 ∨ (Umat (n + 1) s0.1.2).det = -1) {B : ℝ}
    (hB : ∀ l, ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) s0.1.1) (Umat (n + 1) s0.1.2)) l‖ ^ 2 ≤ B)
    (hE2 : ∀ x : Fin (n + 1) → ℤ,
      ‖(WithLp.toLp 2 (Mmat (n + 1) s0.1.1 *ᵥ fun i => (x i : ℝ)) :
        EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 ≤ (n + 1) * B → ∀ i, (x i).natAbs ≤ s0.2.1)
    (hcount : (B ^ (n + 1) / (Mmat (n + 1) s0.1.1).det ^ 2) ^ potExp n <
      (4 / 3 : ℝ) ^ ((bitEncode s0).length + 1)) :
    ((Umat (n + 1) (lllIter n s0).1.2).det = 1 ∨ (Umat (n + 1) (lllIter n s0).1.2).det = -1) ∧
      ∀ j : Fin n, ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) s0.1.1)
        (Umat (n + 1) (lllIter n s0).1.2)) j.castSucc‖ ^ 2 ≤
        2 * ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) s0.1.1)
          (Umat (n + 1) (lllIter n s0).1.2)) j.succ‖ ^ 2 := by
  set M := Mmat (n + 1) s0.1.1
  set f := lllStep n
  set K := (bitEncode s0).length + 1
  -- the invariant
  have inv : ∀ i, (f^[i] s0).1.1 = s0.1.1 ∧ (f^[i] s0).2 = s0.2 ∧
      ((Umat (n + 1) (f^[i] s0).1.2).det = 1 ∨ (Umat (n + 1) (f^[i] s0).1.2).det = -1) ∧
      ∀ l, ‖gramSchmidt ℝ (latBasis M (Umat (n + 1) (f^[i] s0).1.2)) l‖ ^ 2 ≤ B := by
    intro i
    induction i with
    | zero => exact ⟨rfl, rfl, hU, hB⟩
    | succ i ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [Function.iterate_succ_apply']
      set t := f^[i] s0
      have hMt : (Mmat (n + 1) t.1.1).det ≠ 0 := by rw [h1]; exact hM
      have hBt : ∀ l, ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) t.1.1) (Umat (n + 1) t.1.2)) l‖ ^ 2
          ≤ B := by rw [h1]; exact h4
      have hEt : ∀ x : Fin (n + 1) → ℤ,
          ‖(WithLp.toLp 2 (Mmat (n + 1) t.1.1 *ᵥ fun i => (x i : ℝ)) :
            EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 ≤ (n + 1) * B → ∀ i, (x i).natAbs ≤ t.2.1 := by
        rw [h1, h2]; exact hE2
      rcases lllStep_spec t hMt h3 hBt hEt with ⟨he, -⟩ | ⟨e1, e2, e3, -, e5⟩
      · have he' : f t = t := he
        rw [he']; exact ⟨h1, h2, h3, h4⟩
      · refine ⟨e1.trans h1, e2.trans h2, e3, ?_⟩
        rw [h1] at e5
        exact e5
  have hiter : lllIter n s0 = f^[K] s0 := rfl
  obtain ⟨-, -, hUK, -⟩ := inv K
  rw [hiter]
  refine ⟨hUK, fun j => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  -- every step is a strict reduction
  have hdec : ∀ i ≤ K, lllPot (latBasis M (Umat (n + 1) (f^[i] s0).1.2)) ≤
      (3 / 4 : ℝ) ^ i * lllPot (latBasis M (Umat (n + 1) s0.1.2)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, h3, h4⟩ := inv i
      set t := f^[i] s0 with ht
      have hMt : (Mmat (n + 1) t.1.1).det ≠ 0 := by rw [h1]; exact hM
      have hBt : ∀ l, ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) t.1.1) (Umat (n + 1) t.1.2)) l‖ ^ 2
          ≤ B := by rw [h1]; exact h4
      have hEt : ∀ x : Fin (n + 1) → ℤ,
          ‖(WithLp.toLp 2 (Mmat (n + 1) t.1.1 *ᵥ fun i => (x i : ℝ)) :
            EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 ≤ (n + 1) * B → ∀ i, (x i).natAbs ≤ t.2.1 := by
        rw [h1, h2]; exact hE2
      rw [Function.iterate_succ_apply']
      rcases lllStep_spec t hMt h3 hBt hEt with ⟨he, hno⟩ | ⟨e1, -, -, e4, -⟩
      · exfalso
        have he' : f t = t := he
        have hfix : f^[K] s0 = t := by
          have : K = (K - i) + i := by omega
          rw [this, Function.iterate_add_apply]
          exact Function.iterate_fixed he' _
        have := hno j
        rw [h1] at this
        rw [hfix] at hcon
        exact this hcon
      · rw [h1] at e4
        calc lllPot (latBasis M (Umat (n + 1) (f t).1.2))
            ≤ 3 / 4 * lllPot (latBasis M (Umat (n + 1) t.1.2)) := e4
          _ ≤ 3 / 4 * ((3 / 4 : ℝ) ^ i * lllPot (latBasis M (Umat (n + 1) s0.1.2))) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
          _ = (3 / 4 : ℝ) ^ (i + 1) * lllPot (latBasis M (Umat (n + 1) s0.1.2)) := by ring
  -- the bounds on the potential
  obtain ⟨-, -, hUK', hBK⟩ := inv K
  have hlow := norm_sq_gramSchmidt_ge hM hUK' hBK
  have hBpos : 0 < B := by
    have := norm_sq_gramSchmidt_ge hM hU hB 0
    have hU0 : (Umat (n + 1) s0.1.2).det ≠ 0 := by rcases hU with h | h <;> rw [h] <;> decide
    have hv := gramSchmidt_ne_zero (0 : Fin (n + 1)) (linearIndependent_latBasis hM hU0)
    have : 0 < ‖gramSchmidt ℝ (latBasis M (Umat (n + 1) s0.1.2)) 0‖ ^ 2 := by positivity
    linarith [hB 0]
  have hc0 : 0 ≤ M.det ^ 2 / B ^ (n + 1 - 1) := by positivity
  have hlo := lllPot_ge _ hc0 hlow
  have hhi := lllPot_le _ hB
  have hK := hdec K le_rfl
  have hdet : 0 < M.det ^ 2 := by positivity
  -- combine
  have key : (M.det ^ 2 / B ^ n) ^ potExp n ≤ (3 / 4 : ℝ) ^ K * B ^ potExp n := by
    have : n + 1 - 1 = n := by omega
    rw [this] at hlo
    calc (M.det ^ 2 / B ^ n) ^ potExp n ≤ lllPot (latBasis M (Umat (n + 1) (f^[K] s0).1.2)) := hlo
      _ ≤ (3 / 4 : ℝ) ^ K * lllPot (latBasis M (Umat (n + 1) s0.1.2)) := hK
      _ ≤ (3 / 4 : ℝ) ^ K * B ^ potExp n := mul_le_mul_of_nonneg_left hhi (by positivity)
  have key2 : (4 / 3 : ℝ) ^ K ≤ (B ^ (n + 1) / M.det ^ 2) ^ potExp n := by
    have hpos : 0 < (M.det ^ 2 / B ^ n) ^ potExp n := by positivity
    have h1 : (4 / 3 : ℝ) ^ K * (M.det ^ 2 / B ^ n) ^ potExp n ≤ B ^ potExp n := by
      calc (4 / 3 : ℝ) ^ K * (M.det ^ 2 / B ^ n) ^ potExp n
          ≤ (4 / 3 : ℝ) ^ K * ((3 / 4 : ℝ) ^ K * B ^ potExp n) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = ((4 / 3 : ℝ) ^ K * (3 / 4 : ℝ) ^ K) * B ^ potExp n := by ring
        _ = B ^ potExp n := by rw [← mul_pow]; norm_num
    have e : B ^ potExp n =
        (B ^ (n + 1) / M.det ^ 2) ^ potExp n * (M.det ^ 2 / B ^ n) ^ potExp n := by
      rw [← mul_pow]
      congr 1
      have hd : M.det ^ 2 ≠ 0 := ne_of_gt hdet
      have hb : B ^ n ≠ 0 := pow_ne_zero _ (ne_of_gt hBpos)
      field_simp
      ring
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 hpos
  exact absurd hcount (not_lt.mpr key2)

/-! ### The initial state -/

-- The sum of the squared numerators of the first `m` entries of a rational vector.
private def sqMagRow : ℕ → List RatEnc → ℕ
  | 0, _ => 0
  | m + 1, w => sqMagRow m w + (qg w m).2.1 * (qg w m).2.1

-- The sum of `sqMagRow N` over the first `m` rows.
private def sqMag (N : ℕ) : ℕ → QRows → ℕ
  | 0, _ => 0
  | m + 1, M => sqMag N m M + sqMagRow N (qgv M m)

private theorem sqMagRow_eq (m : ℕ) (w : List RatEnc) :
    sqMagRow m w = ∑ l ∈ Finset.range m, (qg w l).2.1 ^ 2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sqMagRow, ih, Finset.sum_range_succ, sq]

private theorem sqMag_eq (N m : ℕ) (M : QRows) :
    sqMag N m M = ∑ i ∈ Finset.range m, sqMagRow N (qgv M i) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sqMag, ih, Finset.sum_range_succ]

private theorem isPolyTime_sqMagRow (m : ℕ) : IsPolyTime (sqMagRow m) := by
  induction m with
  | zero => exact const 0
  | succ m ih =>
    have hq : IsPolyTime (fun w : List RatEnc => (qg w m).2.1) :=
      (isPolyTime_qg m).comp (snd.comp fst)
    exact polyAddNat ih (polyMulNat hq hq)

private theorem isPolyTime_sqMag (N m : ℕ) : IsPolyTime (sqMag N m) := by
  induction m with
  | zero => exact const 0
  | succ m ih =>
    exact polyAddNat ih ((isPolyTime_qgv m).comp (isPolyTime_sqMagRow N))

private theorem sum_sq_row_le {N : ℕ} (M : QRows) (i : Fin N) :
    ∑ l : Fin N, (toRat (qg (qgv M i) l) : ℝ) ^ 2 ≤ sqMagRow N (qgv M i) := by
  rw [sqMagRow_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun l _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_toRat_le (qg (qgv M i) l)) 2
  rw [sq_abs] at h
  have h' : ((toRat (qg (qgv M i) l) ^ 2 : ℚ) : ℝ) ≤ (((qg (qgv M i) l).2.1 : ℚ) ^ 2 : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  push_cast
  exact h'

-- The identity matrix, by columns.
private def idCols (N : ℕ) : ZCols :=
  (List.range N).map fun k => (List.range N).map fun i => if i = k then (1, true) else (0, true)

private theorem Umat_idCols (N : ℕ) : Umat N (idCols N) = 1 := by
  ext i k
  simp only [Umat, Matrix.of_apply, zcol, idCols]
  rw [qgv_range_map k.isLt, rowEnt_range_map i.isLt]
  by_cases h : i = k
  · subst h
    simp [decodeIntILP]
  · have h' : (i : ℕ) ≠ k := fun e => h (Fin.ext e)
    simp [h', decodeIntILP, Matrix.one_apply_ne h]

-- The entry bound and the padding of the initial state.
private noncomputable def lllE2 (n : ℕ) (Mq : QRows) : ℕ :=
  (n + 1) * sqMag (n + 1) (n + 1) Mq * sqMag (n + 1) (n + 1) (invQ (n + 1) Mq)

private noncomputable def lllPadLen (n : ℕ) (Mq : QRows) : ℕ :=
  3 * potExp n * ((n + 1) * (sqMag (n + 1) (n + 1) Mq).size +
    2 * (ratCode.det (n + 1) Mq).2.2.size) + 1

private noncomputable def lllInit (n : ℕ) (Mq : QRows) : LState :=
  ((Mq, idCols (n + 1)), (lllE2 n Mq, List.replicate (lllPadLen n Mq) true))

/-- **Lattice reduction with its transform.** For a natural number $n$ and the rows of a rational
matrix $M$, read as a square matrix of size $n + 1$, the columns of the integer matrix that the
iterated lattice reduction `lllIter n` reaches from the identity matrix, with an entry bound and a
number of steps computed from $M$. -/
@[no_expose] noncomputable def lllRed (n : ℕ) (Mq : QRows) : ZCols :=
  (lllIter n (lllInit n Mq)).1.2

private theorem isPolyTime_lllInit (n : ℕ) : IsPolyTime (lllInit n) := by
  have hMn : IsPolyTime (sqMag (n + 1) (n + 1)) := isPolyTime_sqMag (n + 1) (n + 1)
  have hD : IsPolyTime (fun Mq : QRows => (ratCode.det (n + 1) Mq).2.2) :=
    (ratCode.isPolyTime_det (n + 1)).comp (snd.comp snd)
  have hE2 : IsPolyTime (lllE2 n) :=
    polyMulNat (polyMulNat (const (n + 1)) hMn) ((isPolyTime_invQ (n + 1)).comp hMn)
  have hlen : IsPolyTime (lllPadLen n) :=
    polyAddNat (polyMulNat (const (3 * potExp n)) (polyAddNat (polyMulNat (const (n + 1))
      (polySizeNat hMn)) (polyMulNat (const 2) (polySizeNat hD)))) (const 1)
  obtain ⟨q1, hq1⟩ := polyLengthBound hMn
  obtain ⟨q2, hq2⟩ := polyLengthBound hD
  have hpad : IsPolyTime (fun Mq : QRows => List.replicate (lllPadLen n Mq) true) := by
    refine polyListReplicate hlen (const true)
      (.C (3 * potExp n) * (.C (n + 1) * q1 + .C 2 * q2) + 1) fun Mq => ?_
    have h1 := hq1 Mq
    have h2 := hq2 Mq
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at h1 h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      lllPadLen]
    gcongr
  exact pair (pair polyId (const _)) (pair hE2 hpad)

/-- **Lattice reduction is polynomial-time.** For a fixed natural number $n$, the map `lllRed n` is
polynomial-time computable. It sends the rows of a rational matrix of size $n + 1$ to the columns of
the integer matrix that the iterated lattice reduction reaches from the identity matrix. -/
theorem isPolyTime_lllRed (n : ℕ) : IsPolyTime (lllRed n) :=
  ((isPolyTime_lllInit n).comp (isPolyTime_lllIter n)).comp (fst.comp snd)

private theorem lllInit_fst_fst (n : ℕ) (Mq : QRows) : (lllInit n Mq).1.1 = Mq := rfl
private theorem lllInit_fst_snd (n : ℕ) (Mq : QRows) : (lllInit n Mq).1.2 = idCols (n + 1) := rfl
private theorem lllInit_snd_fst (n : ℕ) (Mq : QRows) : (lllInit n Mq).2.1 = lllE2 n Mq := rfl
private theorem lllInit_snd_snd (n : ℕ) (Mq : QRows) :
    (lllInit n Mq).2.2 = List.replicate (lllPadLen n Mq) true := rfl

/-- **The lattice reduction yields a reduced basis.** Let $M$ be a rational matrix of size $n + 1$
given by a list of exactly $n + 1$ rows, with $\det M \ne 0$. Then the integer matrix $U$ of size
$n + 1$ with columns `lllRed n M` has $\det U = \pm 1$, and the Gram–Schmidt vectors
$v_0, \dots, v_n$ of the vectors $M u_0, \dots, M u_n$ for the columns $u_k$ of $U$ satisfy
$\|v_j\|^2 \le 2 \|v_{j+1}\|^2$ for every $j < n$. -/
theorem lllRed_spec {n : ℕ} {Mq : QRows} (hlen : Mq.length = n + 1)
    (hM : (Mmat (n + 1) Mq).det ≠ 0) :
    ((Umat (n + 1) (lllRed n Mq)).det = 1 ∨ (Umat (n + 1) (lllRed n Mq)).det = -1) ∧
      ∀ j : Fin n, ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) Mq) (Umat (n + 1) (lllRed n Mq)))
        j.castSucc‖ ^ 2 ≤
        2 * ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) Mq) (Umat (n + 1) (lllRed n Mq)))
          j.succ‖ ^ 2 := by
  -- the Gram–Schmidt norms of the initial basis
  have hB : ∀ l, ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) Mq) (Umat (n + 1) (idCols (n + 1)))) l‖ ^ 2
      ≤ ((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ) := by
    intro l
    have h1 := norm_gramSchmidt_le_norm (latBasis (Mmat (n + 1) Mq) (Umat (n + 1) (idCols (n + 1))))
      l
    have h2 : ‖latBasis (Mmat (n + 1) Mq) (Umat (n + 1) (idCols (n + 1))) l‖ ^ 2 =
        ∑ i : Fin (n + 1), (toRat (qg (qgv Mq i) l) : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, Umat_idCols]
      simp [latBasis, Matrix.mulVec, dotProduct, Matrix.one_apply, Mmat]
    have h3 : ∑ i : Fin (n + 1), (toRat (qg (qgv Mq i) l) : ℝ) ^ 2 ≤
        ((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ) := by
      calc ∑ i : Fin (n + 1), (toRat (qg (qgv Mq i) l) : ℝ) ^ 2
          ≤ ∑ i : Fin (n + 1), ((sqMagRow (n + 1) (qgv Mq i) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact le_trans (Finset.single_le_sum (f := fun l : Fin (n + 1) =>
              (toRat (qg (qgv Mq i) l) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l))
              (sum_sq_row_le Mq i)
        _ = ((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ) := by
            rw [sqMag_eq, Nat.cast_sum,
              Fin.sum_univ_eq_sum_range (fun i => ((sqMagRow (n + 1) (qgv Mq i) : ℕ) : ℝ))]
    have hn := norm_nonneg (gramSchmidt ℝ (latBasis (Mmat (n + 1) Mq)
      (Umat (n + 1) (idCols (n + 1)))) l)
    nlinarith
  -- the entry bound
  have hTM : (Mmat (n + 1) (invQ (n + 1) Mq)) * Mmat (n + 1) Mq = 1 := by
    rw [invQ_spec hlen, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM)]
  have hE2 : ∀ x : Fin (n + 1) → ℤ,
      ‖(WithLp.toLp 2 (Mmat (n + 1) Mq *ᵥ fun i => (x i : ℝ)) :
        EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 ≤ ((n : ℝ) + 1) * ((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ)
        → ∀ i, (x i).natAbs ≤ lllE2 n Mq := by
    intro x hx i
    set y := Mmat (n + 1) Mq *ᵥ fun i => (x i : ℝ)
    have hxy : (fun i => (x i : ℝ)) = Mmat (n + 1) (invQ (n + 1) Mq) *ᵥ y := by
      rw [Matrix.mulVec_mulVec, hTM, Matrix.one_mulVec]
    have hxi : (x i : ℝ) = ∑ l, Mmat (n + 1) (invQ (n + 1) Mq) i l * y l := by
      have := congrFun hxy i
      simpa [Matrix.mulVec, dotProduct] using this
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun l => Mmat (n + 1) (invQ (n + 1) Mq) i l) y
    rw [← hxi] at hcs
    have hy : ∑ l, y l ^ 2 ≤ ((n : ℝ) + 1) * ((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq] at hx
      simpa [Real.norm_eq_abs, sq_abs] using hx
    have hTi : ∑ l, Mmat (n + 1) (invQ (n + 1) Mq) i l ^ 2 ≤
        ((sqMag (n + 1) (n + 1) (invQ (n + 1) Mq) : ℕ) : ℝ) := by
      have h1 := sum_sq_row_le (invQ (n + 1) Mq) i
      have h2 : sqMagRow (n + 1) (qgv (invQ (n + 1) Mq) i) ≤
          sqMag (n + 1) (n + 1) (invQ (n + 1) Mq) := by
        rw [sqMag_eq]
        exact Finset.single_le_sum (f := fun i => sqMagRow (n + 1) (qgv (invQ (n + 1) Mq) i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr i.isLt)
      calc ∑ l, Mmat (n + 1) (invQ (n + 1) Mq) i l ^ 2
          ≤ ((sqMagRow (n + 1) (qgv (invQ (n + 1) Mq) i) : ℕ) : ℝ) := h1
        _ ≤ ((sqMag (n + 1) (n + 1) (invQ (n + 1) Mq) : ℕ) : ℝ) := by exact_mod_cast h2
    have hsq : ((x i).natAbs : ℝ) ^ 2 ≤ (lllE2 n Mq : ℝ) := by
      have e : ((x i).natAbs : ℝ) ^ 2 = (x i : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [e]
      calc (x i : ℝ) ^ 2 ≤ (∑ l, Mmat (n + 1) (invQ (n + 1) Mq) i l ^ 2) * ∑ l, y l ^ 2 := hcs
        _ ≤ ((sqMag (n + 1) (n + 1) (invQ (n + 1) Mq) : ℕ) : ℝ) *
            (((n : ℝ) + 1) * ((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ)) :=
            mul_le_mul hTi hy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (lllE2 n Mq : ℝ) := by
            simp only [lllE2]
            push_cast
            ring
    have hsq' : (x i).natAbs ^ 2 ≤ lllE2 n Mq := by exact_mod_cast hsq
    have : (x i).natAbs ≤ (x i).natAbs ^ 2 := by
      rcases Nat.eq_zero_or_pos (x i).natAbs with h | h
      · rw [h]; simp
      · nlinarith
    exact le_trans this hsq'
  -- the number of steps
  have hcount : (((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ) ^ (n + 1) / (Mmat (n + 1) Mq).det ^ 2) ^
      potExp n < (4 / 3 : ℝ) ^ ((bitEncode (lllInit n Mq)).length + 1) := by
    set Mn := sqMag (n + 1) (n + 1) Mq
    set s1 := Mn.size
    set r := ratCode.det (n + 1) Mq with hr
    set D := r.2.2
    set s2 := D.size
    set X := (n + 1) * s1 + 2 * s2
    set R := potExp n * X
    have hMn : (Mn : ℝ) ^ (n + 1) < (2 : ℝ) ^ ((n + 1) * s1) := by
      rw [mul_comm, pow_mul]
      exact pow_lt_pow_left₀ (by exact_mod_cast Nat.lt_size_self Mn) (by positivity) (by omega)
    have hdetv : (Mmat (n + 1) Mq).det ^ 2 = (r.2.1 : ℝ) ^ 2 / (D : ℝ) ^ 2 := by
      rw [det_Mmat, ← hr, toRat]
      cases r.1 <;> simp [D, div_pow]
    have hDpos : 0 < D := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      apply hM
      rw [← sq_eq_zero_iff, hdetv, h0]
      simp
    have hinv : 1 / (Mmat (n + 1) Mq).det ^ 2 ≤ (D : ℝ) ^ 2 := by
      have ha : r.2.1 ≠ 0 := by
        intro h0
        apply hM
        rw [← sq_eq_zero_iff, hdetv, h0]
        simp
      have ha1 : (1 : ℝ) ≤ (r.2.1 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
      have ha2 : (1 : ℝ) ≤ (r.2.1 : ℝ) ^ 2 := one_le_pow₀ ha1
      have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
      rw [hdetv, one_div, inv_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hD : (D : ℝ) ^ 2 < (2 : ℝ) ^ (2 * s2) := by
      have h1 : (D : ℝ) < (2 : ℝ) ^ s2 := by exact_mod_cast Nat.lt_size_self D
      rw [mul_comm 2 s2, pow_mul]
      exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    have hbase : (Mn : ℝ) ^ (n + 1) / (Mmat (n + 1) Mq).det ^ 2 < (2 : ℝ) ^ X := by
      have hD0 : (0 : ℝ) < (D : ℝ) ^ 2 := by
        have : (0 : ℝ) < D := by exact_mod_cast hDpos
        positivity
      rw [div_eq_mul_one_div]
      calc (Mn : ℝ) ^ (n + 1) * (1 / (Mmat (n + 1) Mq).det ^ 2)
          ≤ (Mn : ℝ) ^ (n + 1) * (D : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ < (2 : ℝ) ^ ((n + 1) * s1) * (D : ℝ) ^ 2 := mul_lt_mul_of_pos_right hMn hD0
        _ ≤ (2 : ℝ) ^ ((n + 1) * s1) * (2 : ℝ) ^ (2 * s2) :=
            mul_le_mul_of_nonneg_left (le_of_lt hD) (by positivity)
        _ = (2 : ℝ) ^ X := (pow_add _ _ _).symm
    have hS : potExp n ≠ 0 := by have := one_le_potExp n; omega
    have h1 : ((Mn : ℝ) ^ (n + 1) / (Mmat (n + 1) Mq).det ^ 2) ^ potExp n < (2 : ℝ) ^ R := by
      rw [show R = X * potExp n from mul_comm _ _, pow_mul]
      exact pow_lt_pow_left₀ hbase (by positivity) hS
    have hlen0 : 3 * R ≤ (bitEncode (lllInit n Mq)).length + 1 := by
      have e1 : (bitEncode (lllInit n Mq)).length = 2 * (bitEncode (lllInit n Mq).1).length + 1 +
          (bitEncode (lllInit n Mq).2).length := len_pair (lllInit n Mq).1 (lllInit n Mq).2
      have e2 : (bitEncode (lllInit n Mq).2).length = 2 * (bitEncode (lllInit n Mq).2.1).length +
          1 + (bitEncode (lllInit n Mq).2.2).length :=
        len_pair (lllInit n Mq).2.1 (lllInit n Mq).2.2
      have e3 : (bitEncode (lllInit n Mq).2.2).length = 3 * lllPadLen n Mq := by
        rw [len_bits, lllInit_snd_snd, List.length_replicate]
      have e4 : lllPadLen n Mq = 3 * R + 1 := by
        simp only [lllPadLen, R, X, Mn, s1, D, s2]
        ring
      omega
    have h2 : (2 : ℝ) ^ R ≤ (4 / 3 : ℝ) ^ ((bitEncode (lllInit n Mq)).length + 1) := by
      calc (2 : ℝ) ^ R ≤ ((4 / 3 : ℝ) ^ 3) ^ R :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) R
        _ = (4 / 3 : ℝ) ^ (3 * R) := by rw [← pow_mul]
        _ ≤ (4 / 3 : ℝ) ^ ((bitEncode (lllInit n Mq)).length + 1) :=
            pow_le_pow_right₀ (by norm_num) hlen0
    exact lt_of_lt_of_le h1 h2
  have hU0 : (Umat (n + 1) (idCols (n + 1))).det = 1 ∨
      (Umat (n + 1) (idCols (n + 1))).det = -1 := by
    left; rw [Umat_idCols, Matrix.det_one]
  have hM' : (Mmat (n + 1) (lllInit n Mq).1.1).det ≠ 0 := by rw [lllInit_fst_fst]; exact hM
  have hU' : (Umat (n + 1) (lllInit n Mq).1.2).det = 1 ∨
      (Umat (n + 1) (lllInit n Mq).1.2).det = -1 := by rw [lllInit_fst_snd]; exact hU0
  have hB' : ∀ l, ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) (lllInit n Mq).1.1)
      (Umat (n + 1) (lllInit n Mq).1.2)) l‖ ^ 2 ≤ ((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ) := by
    rw [lllInit_fst_fst, lllInit_fst_snd]; exact hB
  have hE2' : ∀ x : Fin (n + 1) → ℤ,
      ‖(WithLp.toLp 2 (Mmat (n + 1) (lllInit n Mq).1.1 *ᵥ fun i => (x i : ℝ)) :
        EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 ≤ ((n : ℝ) + 1) * ((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ)
        → ∀ i, (x i).natAbs ≤ (lllInit n Mq).2.1 := by
    rw [lllInit_fst_fst, lllInit_snd_fst]; exact hE2
  have hcount' : (((sqMag (n + 1) (n + 1) Mq : ℕ) : ℝ) ^ (n + 1) /
      (Mmat (n + 1) (lllInit n Mq).1.1).det ^ 2) ^ potExp n <
      (4 / 3 : ℝ) ^ ((bitEncode (lllInit n Mq)).length + 1) := by
    rw [lllInit_fst_fst]; exact hcount
  have h := lllIter_spec (lllInit n Mq) hM' hU' hB' hE2' hcount'
  rw [lllInit_fst_fst] at h
  exact h

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
