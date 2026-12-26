/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-! # Dixon–Anderson integration with integer parameters

Successive derivative evaluations at the nodes give a confluent Vandermonde determinant.
Applying them to primitives of weighted monomials evaluates the determinant of moments.
-/

public noncomputable section
namespace DixonAnderson
open Finset Matrix Polynomial MeasureTheory Set
open scoped Polynomial Matrix BigOperators Interval

private abbrev Dual := ℝ[X] →ₗ[ℝ] ℝ

private abbrev Labels {n} (r : Fin n → ℕ) := (i : Fin n) × Fin (r i)

private abbrev idx {n} (r : Fin n → ℕ) : Labels r ≃ Fin (∑ i, r i) := finSigmaFinEquiv

private abbrev jet (x : ℝ) (j : ℕ) : Dual := (lcoeff ℝ j).comp (taylor x)

private def table {ι} (p : ι → ℝ[X]) (f : ι → Dual) : Matrix ι ι ℝ := of fun i j ↦ f j (p i)

private lemma basis_det {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (e : ι ≃ Fin N) (p : ι → ℝ[X]) (f : ι → Dual) (hp : ∀ i, (p i).natDegree ≤ (e i).val) :
    (table p f).det = (∏ i, (p i).coeff (e i).val) * (table (fun i ↦ X ^ (e i).val) f).det := by
  let C : Matrix ι ι ℝ := of fun i j ↦ (p i).coeff (e j).val
  have hc : C.det = ∏ i, (p i).coeff (e i).val := by
    rw [← det_submatrix_equiv_self e.symm]
    have tri : (C.submatrix e.symm e.symm).IsLowerTriangular := by
      intro i j lt; change (p _).coeff (e (e.symm j)).val = 0
      rw [e.apply_symm_apply]; exact coeff_eq_zero_of_natDegree_lt ((hp _).trans_lt
        (by simpa using lt))
    rw [det_of_isLowerTriangular _ tri, ← Equiv.prod_comp e]; simp [C, submatrix_apply]
  have exp (i) : p i = ∑ j : ι, (p i).coeff (e j).val • (X ^ (e j).val : ℝ[X]) := by
    rw [e.sum_comp (fun j : Fin N ↦ (p i).coeff j.val • (X ^ j.val : ℝ[X])),
      Fin.sum_univ_eq_sum_range (fun k ↦ (p i).coeff k • (X ^ k : ℝ[X]))]
    simpa only [smul_eq_C_mul] using (p i).as_sum_range_C_mul_X_pow' ((hp i).trans_lt (e i).isLt)
  have mat : table p f = C * table (fun i ↦ X ^ (e i).val) f := by
    ext i j; change f j (p i) = _; conv_lhs => rw [exp i]
    simp [Matrix.mul_apply, C, table, map_sum]
  rw [mat, det_mul, hc]

private abbrev offset {n} (r : Fin n → ℕ) (i : Fin n) := ∑ k ∈ Finset.Iio i, r k

private lemma index_eq {n} {r : Fin n → ℕ} (u : Labels r) :
    (idx r u).val = offset r u.1 + u.2.val := by
  rw [finSigmaFinEquiv_apply]; congr 1
  apply sum_bij (fun i _ ↦ Fin.castLE u.1.isLt.le i)
  · intro i _; exact mem_Iio.mpr i.isLt
  · intro i _ j _ h; exact Fin.ext (congrArg (fun k : Fin n ↦ k.val) h)
  · intro i hi; exact ⟨⟨i.val, show i < u.1 from Finset.mem_Iio.mp hi⟩, mem_univ _, rfl⟩
  · intros; rfl

private lemma offset_le {n} (r : Fin n → ℕ) {i j : Fin n} (lt : i < j) :
    offset r i + r i ≤ offset r j := by
  rw [add_comm, ← sum_insert (s := Finset.Iio i) (by simp : i ∉ Finset.Iio i)]
  apply sum_le_sum_of_subset; intro k hk; rcases mem_insert.mp hk with rfl | h
  · exact mem_Iio.mpr lt
  · exact mem_Iio.mpr ((mem_Iio.mp h).trans lt)

-- Newton polynomials: all full factors at earlier nodes, followed by a partial
-- power at the current node. Their degrees enumerate every monomial degree once.

private def pref {n} (a : Fin n → ℝ) (r : Fin n → ℕ) (i : Fin n) : ℝ[X] :=
  ∏ k ∈ Finset.Iio i, (X - C (a k)) ^ (r k)

private def weight {n} (a : Fin n → ℝ) (r : Fin n → ℕ) : ℝ[X] := ∏ k, (X - C (a k)) ^ (r k)

private lemma factor_monic (x : ℝ) (d : ℕ) : ((X - C x) ^ d).IsMonicOfDegree d := by
  exact ⟨by rw [natDegree_pow, natDegree_X_sub_C, mul_one], (monic_X_sub_C x).pow _⟩

private lemma prod_monic {ι : Type*} (S : Finset ι) (a : ι → ℝ) (r : ι → ℕ) :
    (∏ i ∈ S, (X - C (a i)) ^ (r i)).IsMonicOfDegree (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi]; exact (factor_monic ..).mul ih

private lemma jet_zero {x : ℝ} {k d} {p : ℝ[X]} (lt : k < d) (dv : (X - C x) ^ d ∣ p) :
    jet x k p = 0 := by
  obtain ⟨q, rfl⟩ := dv; change (taylor x _).coeff k = 0
  rw [taylor_mul, taylor_pow, taylor_X_sub_C, coeff_X_pow_mul']; simp [lt.not_ge]

private lemma jet_diag (x : ℝ) (k) (q : ℝ[X]) : jet x k (q * (X - C x) ^ k) = q.eval x := by
  change (taylor x _).coeff k = _; rw [taylor_mul, taylor_pow, taylor_X_sub_C, coeff_mul_X_pow']
  simp

private def conf {n} (a : Fin n → ℝ) (r : Fin n → ℕ) :=
  table (fun u : Labels r ↦ X ^ (idx r u).val) (fun u ↦ jet (a u.1) u.2.val)

private abbrev gaps {n} (a : Fin n → ℝ) (f : Fin n → Fin n → ℕ) :=
  ∏ j, ∏ i ∈ Finset.Iio j, |a j - a i| ^ (f i j)

-- Normalized jets (Taylor coefficients) remove the factorials from this Vandermonde.
-- The factors reappear when differentiating the primitive columns.

private lemma confluent {n} (a : Fin n → ℝ) (r : Fin n → ℕ) :
    |(conf a r).det| = gaps a (fun i j ↦ r i * r j) := by
  let e := idx r
  let p (u : Labels r) := pref a r u.1 * (X - C (a u.1)) ^ u.2.val
  let J (u : Labels r) := jet (a u.1) u.2.val
  have mon (u) : (p u).IsMonicOfDegree (e u).val := by
    rw [index_eq]; exact (prod_monic (Finset.Iio u.1) a r).mul (factor_monic ..)
  have detEq : (table p J).det = (conf a r).det := by
    rw [basis_det e p J (fun u ↦ (mon u).natDegree_eq.le)]
    have top (u) : (p u).coeff (e u).val = 1 := by rw [← (mon u).natDegree_eq]; exact (mon u).monic
    simp only [top, prod_const_one, one_mul]; rfl
  have tri : ((table p J).submatrix e.symm e.symm).IsUpperTriangular := by
    intro i j lt; let u := e.symm i; let v := e.symm j
    change jet (a v.1) v.2.val (p u) = 0
    have less : offset r v.1 + v.2.val < offset r u.1 + u.2.val := by
      rw [← index_eq v, ← index_eq u]; change (e (e.symm j)).val < (e (e.symm i)).val
      rw [e.apply_symm_apply, e.apply_symm_apply]; exact lt
    rcases lt_trichotomy v.1 u.1 with before | same | after
    · apply jet_zero v.2.isLt; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _
        (mem_Iio.mpr before)) _
    · have hq : v.2.val < u.2.val := by have he := congrArg (offset r) same; omega
      rw [congrArg a same]; exact jet_zero hq (dvd_mul_left ..)
    · have := offset_le r after; have := u.2.isLt; omega
  have dg (u : Labels r) : J u (p u) = (pref a r u.1).eval (a u.1) := jet_diag ..
  rw [← detEq, ← det_submatrix_equiv_self e.symm, det_of_isUpperTriangular tri,
    ← Equiv.prod_comp e]; simp only [submatrix_apply, Equiv.symm_apply_apply, table, of_apply, dg]
  rw [Fintype.prod_sigma]; simp only [prod_const, card_univ, Fintype.card_fin, Finset.abs_prod,
    abs_pow, pref, eval_prod, eval_pow, eval_sub, eval_X, eval_C, ← Finset.prod_pow, ← pow_mul,
      gaps]

private def prim (p : ℝ[X]) : ℝ[X] := p.sum fun k c ↦ monomial (k + 1) (c / (k + 1: ℝ))

private lemma prim_coeff (p : ℝ[X]) (k : ℕ) : (prim p).coeff (k + 1) = p.coeff k / (k + 1: ℝ) := by
  rw [prim, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Nat.add_right_cancel_iff]
  rw [sum_ite_eq, ite_eq_left_iff]; intro h; simp [notMem_support_iff.mp h]

private lemma prim_deriv (p : ℝ[X]) : derivative (prim p) = p := by
  ext k; rw [coeff_derivative, prim_coeff]; field_simp

private lemma prim_deg (p : ℝ[X]) {k : ℕ} (hp : p.natDegree ≤ k) : (prim p).natDegree ≤ k + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [prim_coeff, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega)), zero_div]

private lemma prim_jet (p : ℝ[X]) (x : ℝ) (k : ℕ) : jet x (k + 1) (prim p) = jet x k p /
  (k + 1: ℝ) := by
  change (taylor x (prim p)).coeff (k + 1) = (taylor x p).coeff k / _
  rw [eq_div_iff (by positivity), ← prim_deriv p, taylor_derivative, coeff_derivative, prim_deriv]

private lemma primitive_ftc (p : ℝ[X]) (a b : ℝ) :
    ∫ t in a..b, p.eval t = (prim p).eval b - (prim p).eval a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((Polynomial.continuous p).intervalIntegrable a b)
  intro x _; simpa only [prim_deriv] using (prim p).hasDerivAt x

private def more {n} (r : Fin n → ℕ) : Labels r ⊕ Fin n ≃ Labels (fun i ↦ r i + 1) where
  toFun := Sum.elim (fun u ↦ ⟨u.1, u.2.succ⟩) (fun i ↦ ⟨i, 0⟩)
  invFun u := Fin.cases (.inr u.1) (fun q ↦ .inl ⟨u.1, q⟩) u.2
  left_inv u := by rcases u with ⟨i, q⟩ | i <;> rfl
  right_inv u := by obtain ⟨i, q⟩ := u; refine Fin.cases ?_ (fun q ↦ ?_) q <;> rfl

-- Changing the two enumerations of a determinant independently preserves its absolute value.

private lemma from_jet_table {ι : Type*} [Fintype ι] [DecidableEq ι] {n N} (a : Fin n → ℝ)
    (r : Fin n → ℕ) (u : ι ≃ Labels r) (e : ι ≃ Fin N) (num : N = ∑ i, r i)
    (p : ι → ℝ[X]) (hp : ∀ i, (p i).natDegree ≤ (e i).val) :
    |(table p (fun j ↦ jet (a (u j).1) (u j).2.val)).det| =
      |∏ i, (p i).coeff (e i).val| * gaps a (fun i j ↦ r i * r j) := by
  rw [basis_det e p _ hp, abs_mul, ← confluent]
  congr 1
  let v := (e.trans (finCongr num)).trans (idx r).symm
  have eq : table (fun i ↦ X ^ (e i).val) (fun j ↦ jet (a (u j).1) (u j).2.val) =
      (conf a r).submatrix v u := by
    ext i j; change jet _ _ (X ^ (e i).val) = jet _ _ (X ^ (idx r (v i)).val)
    rw [show idx r (v i) = Fin.cast num (e i) from (idx r).apply_symm_apply _]; rfl
  rw [eq, abs_det_submatrix_equiv_equiv]

-- Subtract the next column from each column except the last. The right multiplier is
-- lower unitriangular. Expansion along the resulting last row leaves the differences.

private lemma differences {m} (F : Fin m → ℝ → ℝ) (a : Fin (m + 1) → ℝ) :
    (of fun (i j : Fin (m + 1)) ↦ Fin.lastCases 1 (fun k ↦ F k (a j)) i).det =
      (of fun (i j : Fin m) ↦ F i (a j.castSucc) - F i (a j.succ)).det := by
  classical
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := of fun i j ↦ Fin.lastCases 1 (fun k ↦ F k (a j)) i
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := of fun i j ↦
    (if i = j then 1 else 0) - Fin.lastCases 0 (fun k ↦ if i = k.succ then 1 else 0) j
  have tri : D.IsLowerTriangular := by
    intro i j lt; change i < j at lt; refine Fin.lastCases (motive:=fun j ↦ i < j → D i j =
      0) ?_ ?_ j lt
    · intro h; simp [D, h.ne]
    · intro k h; have ne : i ≠ k.succ := (h.trans Fin.castSucc_lt_succ).ne; simp [D, h.ne, ne]
  have dd : D.det = 1 := by
    rw [det_of_isLowerTriangular _ tri]; apply prod_eq_one; intro i _
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [D, Fin.castSucc_lt_succ.ne]
  let T := E * D
  have ent (i) (j : Fin m) : T i j.castSucc = E i j.castSucc - E i j.succ := by
    simp [T, Matrix.mul_apply, D, mul_sub, sum_sub_distrib, mul_ite]
  have last (i) : T i (Fin.last m) = E i (Fin.last m) := by simp [T, Matrix.mul_apply, D, mul_ite]
  have one : T (Fin.last m) (Fin.last m) = 1 := by simp [last, E]
  have zeros (i : Fin m) : T (Fin.last m) i.castSucc = 0 := by simp [ent, E]
  have exp : T.det = (of fun (i j : Fin m) ↦ F i (a j.castSucc) - F i (a j.succ)).det := by
    rw [Matrix.det_succ_row T (Fin.last m)]
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp only [one, mul_one, Fin.val_last, Fin.succAbove_last]
      have even : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [even, one_mul]; congr 1; ext i j; simp [submatrix_apply, ent, E]
    · intro b _ ne; obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr ne; simp [zeros]
    · simp
  change E.det = _; rw [← exp]; simp [T, det_mul, dd]

private abbrev raw {m} (a : Fin (m + 1) → ℝ) (r : Fin (m + 1) → ℕ) := of fun (i j : Fin m) ↦
  ∫ t in a j.succ..a j.castSucc, (weight a r * X ^ i.val).eval t

private lemma prod_succ_inv (n : ℕ) : (∏ i : Fin n, ((i.val : ℝ) + 1)⁻¹) = (n.factorial : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, _root_.mul_inv_rev]

private lemma gap_product {n} (a : Fin n → ℝ) (r : Fin n → ℕ) :
    gaps a (fun i j ↦ (r i + 1) * (r j + 1)) =
      gaps a (fun i j ↦ r i * r j) * gaps a (fun i j ↦ r i + r j + 1) := by
  simp only [gaps, show ∀ i j, (r i + 1) * (r j + 1) = r i * r j + (r i + r j + 1) by intros; ring,
    pow_add, Finset.prod_mul_distrib]

private lemma raw_evaluation {m} (a : Fin (m + 1) → ℝ) (order : StrictAnti a) (r : Fin (m + 1)
  → ℕ) :
    |(raw a r).det| = (∏ i, ((r i).factorial : ℝ)) / ((∑ i, r i) + m).factorial *
        gaps a (fun i j ↦ r i + r j + 1) := by
  classical
  let R := ∑ i, r i; let N := R + (m + 1); let I := Labels r ⊕ Fin (m + 1)
  let row : I ≃ Fin N := ((idx r).sumCongr (Equiv.refl _)).trans finSumFinEquiv
  let e := row.trans (finRotate N)
  have num : N = ∑ i, (r i + 1) := by simp [N, R, sum_add_distrib]
  let W := weight a r
  let P (i : Fin m) := W * X ^ i.val
  have mon (i) : (P i).IsMonicOfDegree (R + i.val) := (prod_monic univ a r).mul ⟨natDegree_X_pow _,
    monic_X_pow _⟩
  -- The polynomials are low primitives, weighted primitives and a final constant.
  -- Rotating the degree numbering puts the constant at degree zero.
  let Q (j : Fin (m + 1)) : ℝ[X] := Fin.lastCases 1 (fun i ↦ prim (P i)) j
  let p : I → ℝ[X] := Sum.elim (fun u ↦ prim (X ^ (idx r u).val)) Q
  have rot (i : Fin N) (lt : i.val + 1 < N) : (finRotate N i).val = i.val + 1 := by
    rw [finRotate_apply, Fin.val_add_one]
    have ne : i ≠ Fin.last (R + m) := by
      intro eq; have := congrArg Fin.val eq; simp [N] at this; omega
    simp [ne]
  have left (u : Labels r) : (e (.inl u)).val = (idx r u).val + 1 := by
    change (finRotate N ((idx r u).castAdd (m + 1))).val = _
    apply rot; change (idx r u).val + 1 < R + (m + 1)
    have h : (idx r u).val < R := (idx r u).isLt; omega
  have right (i : Fin m) : (e (.inr i.castSucc)).val = R + i.val + 1 := by
    change (finRotate N (Fin.natAdd R i.castSucc)).val = _; exact rot _ (by simp [N]; omega)
  have last : (e (.inr (Fin.last m))).val = 0 := by
    change (finRotate N (Fin.natAdd R (Fin.last m))).val = 0
    have : NeZero N := ⟨by dsimp [N]; omega⟩; rw [finRotate_apply, Fin.val_add]
    simp [N, Nat.add_mod_mod, ← Nat.add_assoc]
  have qc (i : Fin m) : Q i.castSucc = prim (P i) := Fin.lastCases_castSucc ..
  have pc (i : Fin m) : p (.inr i.castSucc) = prim (P i) := qc i
  have hp (u : I) : (p u).natDegree ≤ (e u).val := by
    cases u with
    | inl u => rw [left]; apply prim_deg; simp
    | inr j => refine Fin.lastCases ?_ (fun i ↦ ?_) j
               · rw [last]; simp [p, Q]
               · rw [right, pc]; exact prim_deg _ (mon i).natDegree_eq.le
  let μ (k : Fin N) : ℝ := if k.val = 0 then 1 else (k.val : ℝ)⁻¹
  have coeff (u : I) : (p u).coeff (e u).val = μ (e u) := by
    unfold μ; cases u with
    | inl u => rw [left]; change (prim _).coeff (_ + 1) = _; simp [prim_coeff]
    | inr j => refine Fin.lastCases ?_ (fun i ↦ ?_) j
               · rw [last]; simp [p, Q]
               · rw [right, pc, prim_coeff]
                 have top : (P i).coeff (R + i.val) = 1 := by
                   rw [← (mon i).natDegree_eq]; exact (mon i).monic
                 simp [top]
  have fac : (∏ k : Fin N, μ k) = ((R + m).factorial : ℝ)⁻¹ := by
    let u : Fin N ≃ Fin ((R + m) + 1) := finCongr (by dsimp [N]; omega)
    have val (i) : (u.symm i).val = i.val := rfl
    rw [← Equiv.prod_comp u.symm, Fin.prod_univ_succ]
    simp only [μ, val, Fin.val_zero, ite_true, one_mul, Fin.val_succ, Nat.succ_ne_zero, ite_false,
      Nat.cast_add, Nat.cast_one]; exact prod_succ_inv _
  let J (u : I) := jet (a ((more r u).1)) (more r u).2.val
  have full := from_jet_table a (fun i ↦ r i + 1) (more r) e num p hp
  change |(table p J).det| = _ at full
  simp_rw [coeff] at full; rw [Equiv.prod_comp e μ, fac,
    abs_of_nonneg (show 0 ≤ ((R + m).factorial : ℝ)⁻¹ by positivity)] at full
  let d (u : Labels r) : ℝ := ((u.2.val: ℝ) + 1)⁻¹
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := of fun i j ↦ (Q i).eval (a j)
  let B : Matrix (Labels r) (Fin (m + 1)) ℝ := of fun u j ↦ (prim (X ^ (idx r u).val)).eval (a j)
  -- Jets of positive order yield the reduced confluent matrix on low primitives
  -- and vanish on weighted primitives. Order-zero jets retain the primitive values.
  have block : table p J = fromBlocks ((conf a r) * diagonal d) B 0 E := by
    ext u v; cases u with
    | inl u =>
      cases v with
      | inl v =>
        change jet (a v.1) (v.2.val + 1) (prim (X ^ (idx r u).val)) = _
        rw [prim_jet]; simp [conf, table, d, div_eq_mul_inv]
      | inr j => apply taylor_coeff_zero
    | inr j =>
      cases v with
      | inl v =>
        change jet _ (v.2.val + 1) (Q j) = 0
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [show Q (Fin.last m) = 1 by simp [Q] ]
          change (taylor _ (1 : ℝ[X])).coeff (v.2.val + 1) = 0
          rw [taylor_one]; apply coeff_eq_zero_of_natDegree_lt; simp
        · rw [qc, prim_jet]; change jet (a v.1) _ _ / _ = 0
          have dv : (X - C (a v.1)) ^ r v.1 ∣ P i :=
            dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ v.1)) _
          rw [jet_zero v.2.isLt dv, zero_div]
      | inr j => apply taylor_coeff_zero
  have evals : E.det = (raw a r).det := by
    let F (i : Fin m) (t : ℝ) := (prim (P i)).eval t
    have eq : E = of fun (i j : Fin (m + 1)) ↦ Fin.lastCases 1 (fun k ↦ F k (a j)) i := by
      ext i j; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [Q, E, F]
    rw [eq, differences]; congr 1; ext i j; exact (primitive_ftc (P i) _ _).symm
  have scale : ∏ u : Labels r, d u = (∏ i, ((r i).factorial : ℝ))⁻¹ := by
    rw [Fintype.prod_sigma, ← Finset.prod_inv_distrib]; apply prod_congr rfl; intro i _
    exact prod_succ_inv _
  rw [block, det_fromBlocks_zero₂₁, det_mul, det_diagonal, evals, scale, abs_mul, abs_mul,
    confluent,
    abs_of_nonneg (show 0 ≤ (∏ i, ((r i).factorial : ℝ))⁻¹ by positivity), gap_product] at full
  have nz : gaps a (fun i j ↦ r i * r j) ≠ 0 := by
    apply prod_ne_zero_iff.mpr; intro j _; apply prod_ne_zero_iff.mpr; intro i hi
    apply pow_ne_zero; apply abs_ne_zero.mpr
    exact sub_ne_zero.mpr (order (Finset.mem_Iio.mp hi)).ne
  have fnz : (∏ i, ((r i).factorial : ℝ)) ≠ 0 := by positivity
  apply mul_left_cancel₀ nz
  change _ = _ * (((∏ i, ((r i).factorial : ℝ)) / ((R + m).factorial : ℝ)) * gaps a (fun i j ↦
    r i + r j + 1))
  field_simp [fnz] at full ⊢; linear_combination full

private abbrev density {n} (a : Fin n → ℝ) (r : Fin n → ℕ) (t : ℝ) := ∏ k, |t - a k| ^ (r k)

private abbrev mom {m} (a : Fin (m + 1) → ℝ) (r : Fin (m + 1) → ℕ) := of fun (i j : Fin m) ↦
  ∫ t in a j.succ..a j.castSucc, t ^ i.val * density a r t

private lemma signed_raw {m} (a : Fin (m + 1) → ℝ) (ha : StrictAnti a) (r : Fin (m + 1) → ℕ) :
    |(raw a r).det| = |(mom a r).det| := by
  let sign (j : Fin m) (k : Fin (m + 1)) : ℝ := if k ≤ j.castSucc then -1 else 1
  let d (j : Fin m) := ∏ k, (sign j k) ^ (r k)
  have eq : raw a r = mom a r * diagonal d := by
    ext i j; rw [mul_diagonal]; change (∫ t in _.._,
      (weight a r * X ^ i.val).eval t) = (∫ t in _.._, t ^ i.val * density a r t) * d j
    rw [← intervalIntegral.integral_mul_const]; apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le (ha Fin.castSucc_lt_succ).le] at ht
    have factor (k) : t - a k = |t - a k| * sign j k := by
      by_cases h : k ≤ j.castSucc
      · rw [abs_of_nonpos (sub_nonpos.mpr (ht.2.trans (ha.antitone h)))]; simp [sign, h]
      · have le : j.succ ≤ k := by change j.val + 1 ≤ k.val; exact lt_of_not_ge h
        rw [abs_of_nonneg (sub_nonneg.mpr ((ha.antitone le).trans ht.1))]; simp [sign, h]
    simp only [weight, eval_mul, eval_prod, eval_pow, eval_X, eval_sub, eval_C]
    have prod : (∏ k, (t - a k) ^ (r k)) = density a r t * d j := by
      rw [← prod_mul_distrib]; apply prod_congr rfl; intro k _; rw [← mul_pow, ← factor]
    rw [prod]; ring
  have norm (j : Fin m) : |d j| = 1 := by
    simp only [d, Finset.abs_prod, abs_pow]; apply prod_eq_one; intro k _; unfold sign
    split_ifs <;> simp
  rw [eq, det_mul, det_diagonal, abs_mul, Finset.abs_prod]
  simp only [norm, prod_const_one, mul_one]

private abbrev box {m} (a : Fin (m + 1) → ℝ) :=
  Set.univ.pi (fun i : Fin m ↦ Ioo (a i.succ) (a i.castSucc))

private abbrev direct {m} (a : Fin (m + 1) → ℝ) (r : Fin (m + 1) → ℕ) :=
  ∫ x : Fin m → ℝ in box a, (∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)) * ∏ i, density a r (x i)

private lemma box_signed {m} (a : Fin (m + 1) → ℝ) (ha : StrictAnti a) (r : Fin (m + 1) → ℕ) :
    direct a r = (diagonal (fun i : Fin m ↦ (-1 : ℝ) ^ i.val) * mom a r).det := by
  let μ (i : Fin m) := (volume : Measure ℝ).restrict (Ioo (a i.succ) (a i.castSucc))
  let f (i : Fin m) (t : ℝ) := (-t) ^ i.val * density a r t
  let V (x : Fin m → ℝ) := (vandermonde fun i ↦ -(x i))ᵀ * diagonal (fun i ↦ density a r (x i))
  have vd (x) : (V x).det = (∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)) * ∏ i, density a r (x i) := by
    simp [V, det_mul, det_transpose, det_diagonal, det_vandermonde, sub_eq_add_neg, add_comm]
  have ent (x i j) : V x i j = f i (x j) := by simp [V, mul_diagonal, vandermonde_apply, f]
  let B := of fun (i j : Fin m) ↦ ∫ t, f i t ∂μ j
  have int (i j) : Integrable (f i) (μ j) := by
    have c : Continuous (f i) := by dsimp [f, density]; fun_prop
    exact (c.continuousOn.integrableOn_Icc (a:=a j.succ)
      (b:=a j.castSucc)).mono_set Ioo_subset_Icc_self
  -- Each permutation term is a product of one-dimensional integrable functions.
  have Fub : direct a r = B.det := by
    change (∫ x in box a, _) = _
    simp_rw [← vd]; change (∫ x, (V x).det ∂((Measure.pi fun _ : Fin m ↦
      (volume : Measure ℝ)).restrict _)) = _
    rw [Measure.restrict_pi_pi]; change (∫ x, (V x).det ∂Measure.pi μ) = B.det
    simp only [det_apply', ent]; rw [integral_finsetSum]
    · apply sum_congr rfl; intro σ _; rw [integral_const_mul]; congr 1
      apply integral_fintype_prod_eq_prod
    · intro σ _; apply Integrable.const_mul; exact Integrable.fintype_prod (fun i ↦ int (σ i) i)
  rw [Fub]; congr 1; ext i j; change (∫ t in Ioo _ _, f i t) = _
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (ha Fin.castSucc_lt_succ).le, diagonal_mul]
  change _ = _ * (∫ t in _.._, _); rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _; change (-t) ^ i.val * _ = _; rw [show -t = (-1 : ℝ) * t by ring, mul_pow]; ring

private lemma box_eq_abs {m} (a : Fin (m + 1) → ℝ) (ha : StrictAnti a) (r : Fin (m + 1) → ℕ) :
    direct a r = |(mom a r).det| := by
  have nonneg : 0 ≤ direct a r := by
    apply setIntegral_nonneg (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioo)); intro x hx
    apply mul_nonneg _ (prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
    apply prod_nonneg; intro i _; apply prod_nonneg; intro j hij
    have E (k : Fin m) := hx k (Set.mem_univ k)
    have le : i.succ ≤ j.castSucc := Finset.mem_Ioi.mp hij
    exact sub_nonneg.mpr ((E j).2.le.trans ((ha.antitone le).trans (E i).1.le))
  calc direct a r = |direct a r| := (abs_of_nonneg nonneg).symm
       _ = _ := by rw [box_signed a ha r, det_mul, det_diagonal, abs_mul, Finset.abs_prod]; simp

/-- **Interval moments for the Dixon–Anderson integral.** Columns correspond to consecutive
node intervals and rows to powers starting at zero. For positive integer parameters,
entry $(i,j)$ is the integral of
$t^i\prod_k |t-a_k|^{s_k-1}$ from $a_{j+1}$ to $a_j$.

Source: P. J. Forrester and S. O. Warnaar, *The importance of the Selberg integral*, Bull. Amer.
Math. Soc. 45 (2008), 489–534, [DOI](https://doi.org/10.1090/S0273-0979-08-01221-4),
read in [arXiv:0710.3981v1](https://arxiv.org/pdf/0710.3981v1), §2, (2.25), p. 13,
transposed and specialized to integer parameters. -/
@[expose] def intervalMoments {m} (a : Fin (m + 1) → ℝ) (s : Fin (m + 1) → ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  of fun i j ↦ ∫ t in a j.succ..a j.castSucc, t ^ i.val * ∏ k, |t - a k| ^ (s k - 1)

/-- **Dixon–Anderson moment determinant for integer parameters.** For strictly decreasing
nodes and integers $s_j\ge2$, the absolute determinant of the interval moments equals
$\prod_j(s_j-1)!/(\sum_j s_j-1)!$ times $\prod_{i<j}(a_i-a_j)^{s_i+s_j-1}$.

Source: P. J. Forrester and S. O. Warnaar, *The importance of the Selberg integral*, Bull. Amer.
Math. Soc. 45 (2008), 489–534, [DOI](https://doi.org/10.1090/S0273-0979-08-01221-4),
read in [arXiv:0710.3981v1](https://arxiv.org/pdf/0710.3981v1), §2, (2.24)–(2.25),
pp. 13–14, at integer parameters; Forrester–Warnaar trace the integral to A. L. Dixon (1905)
and G. W. Anderson (1991) and, for the determinant form, to A. Varchenko. With descending
intervals and ascending powers, the absolute value removes the orientation sign. The extra
zero-dimensional case is proved here, using the empty determinant convention. -/
theorem abs_det_intervalMoments {m} (a : Fin (m + 1) → ℝ) (ha : StrictAnti a)
    (s : Fin (m + 1) → ℕ) (hs : ∀ i, 2 ≤ s i) : |(intervalMoments a s).det| =
    (∏ i, ((s i - 1).factorial : ℝ)) / ((∑ i, s i) - 1).factorial *
      ∏ j, ∏ i ∈ Finset.Iio j, (a i - a j) ^ (s i + s j - 1) := by
  let r (i) := s i - 1
  have eq (i) : s i = r i + 1 := by have := hs i; dsimp [r]; omega
  have sum : (∑ i, s i) - 1 = (∑ i, r i) + m := by simp_rw [eq]; simp [sum_add_distrib]
  change |(mom a r).det| = _; rw [← signed_raw a ha r, raw_evaluation a ha r, sum]; congr 1
  apply prod_congr rfl; intro j _; apply prod_congr rfl; intro i hi
  rw [abs_of_neg (sub_neg.mpr (ha (Finset.mem_Iio.mp hi))), neg_sub]; congr 1
  change r i + r j + 1 = s i + s j - 1; rw [eq i, eq j]; omega

/-- **Dixon–Anderson integral on the interlacing box.** Let $a_0>\cdots>a_m$ be real
nodes and $s_j\ge2$ be integers. On $a_{i+1}<x_i<a_i$ the integral of the descending Vandermonde
$\prod_{i<j}(x_i-x_j)$ times $\prod_{i,k}|x_i-a_k|^{s_k-1}$ equals the absolute interval
moment determinant, hence the factorial and node-gap product.

Source: P. J. Forrester and S. O. Warnaar, *The importance of the Selberg integral*, Bull. Amer.
Math. Soc. 45 (2008), 489–534, [DOI](https://doi.org/10.1090/S0273-0979-08-01221-4),
read in [arXiv:0710.3981v1](https://arxiv.org/pdf/0710.3981v1), §2, (2.24)–(2.25),
pp. 13–14, specialized to integer parameters; Forrester–Warnaar trace the integral to
A. L. Dixon (1905) and G. W. Anderson (1991) and, for the determinant form, to A. Varchenko.
The extra case $m=0$ is proved here, using the empty-product convention; it gives one. -/
theorem integral_interlacing {m} (a : Fin (m + 1) → ℝ) (ha : StrictAnti a)
    (s : Fin (m + 1) → ℕ) (hs : ∀ i, 2 ≤ s i) :
    (∫ x : Fin m → ℝ in Set.univ.pi (fun i ↦ Ioo (a i.succ) (a i.castSucc)),
      (∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)) * ∏ i, ∏ k, |x i - a k| ^ (s k - 1)) =
      |(intervalMoments a s).det| ∧ |(intervalMoments a s).det| =
      (∏ i, ((s i - 1).factorial : ℝ)) / ((∑ i, s i) - 1).factorial *
        ∏ j, ∏ i ∈ Finset.Iio j, (a i - a j) ^ (s i + s j - 1) :=
  ⟨box_eq_abs a ha _, abs_det_intervalMoments a ha s hs⟩

end DixonAnderson
