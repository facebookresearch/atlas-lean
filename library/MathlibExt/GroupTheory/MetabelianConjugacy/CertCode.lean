/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianConjugacy.MatCode
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Data.List.GetD
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Matrix.Basis

/-!
# Codes for products of powers, exponentials and integer combinations

Primitive recursive codes for products of integer powers of matrices, truncated exponentials,
entrywise pairings and integer combinations of vectors, with the values they code.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal.RatCode

open Matrix

/-- A code for an integer. -/
def zcode (z : ℤ) : Zc := (z.toNat, (-z).toNat)

/-- The integer code of an integer has that integer as its value. -/
theorem zval_zcode (z : ℤ) : zval (zcode z) = z := by
  simp [zval, zcode]; omega

/-- A code for a rational number. -/
noncomputable def qcode (t : ℚ) : Qc := (qval_surjective t).choose

/-- The chosen code of a rational number has that number as its value. -/
theorem qval_qcode (t : ℚ) : qval (qcode t) = t := (qval_surjective t).choose_spec

/-- A code for a matrix. -/
noncomputable def mcode (D : ℕ) (M : Matrix (Fin D) (Fin D) ℚ) : Mc :=
  mk D fun i j => if h : i < D ∧ j < D then qcode (M ⟨i, h.1⟩ ⟨j, h.2⟩) else qzero

/-- The chosen code of a rational matrix has that matrix as its value. -/
theorem mval_mcode (D : ℕ) (M : Matrix (Fin D) (Fin D) ℚ) : mval D (mcode D M) = M := by
  funext i j
  rw [mcode, mval_mk]
  simp [qval_qcode]

/-- An integer power of a matrix code, using a code for the inverse for negative exponents. -/
def zp (D : ℕ) (W W' : Mc) (z : Zc) : Mc :=
  if z.2 ≤ z.1 then mpow D W (z.1 - z.2) else mpow D W' (z.2 - z.1)

/-- The ordered product of powers over `Ws`, using `Winv` for negative powers and zero
for missing exponents. -/
def matE (D : ℕ) (Ws Winv : List Mc) (e : List Zc) : Mc :=
  ((List.range Ws.length).map fun k => zp D (Ws.getD k []) (Winv.getD k []) (e.getD k (0, 0))).foldr
    (mmul D) (mone D)

/-- The exponential series truncated at `N`. -/
def expM (D N : ℕ) (A : Mc) : Mc :=
  ((List.range N).map fun i => msmul D ((1, 0), i.factorial - 1) (mpow D A i)).foldr (madd D)
    (mzero D)

/-- The entrywise pairing of two matrix codes. -/
def pairM (D : ℕ) (A B : Mc) : Qc :=
  qsum ((List.range D).map fun i => qsum ((List.range D).map fun j => qmul (ent A i j) (ent B i j)))

/-- Negation of an integer vector code. -/
def negV (e : List Zc) : List Zc := e.map zneg

/-- Powers of a rational code. -/
def qpowc (x : Qc) : ℕ → Qc
  | 0 => qone
  | m + 1 => qmul (qpowc x m) x

/-- The product of a list of rational codes. -/
def qprod (l : List Qc) : Qc := l.foldr qmul qone

/-- An integer combination of integer vector codes, as a vector of length `n`. -/
def combo (n : ℕ) (ys : List (List Zc)) (c : List Zc) : List Zc :=
  (List.range n).map fun t => ((List.range ys.length).map fun l =>
    zmul (c.getD l (0, 0)) ((ys.getD l []).getD t (0, 0))).foldr zadd (0, 0)

/-- All integer vector codes of length `q` with entries in `[-T, T]`, the entry `a - T` being
coded by `(a, T)`. -/
def box (T : ℕ) : ℕ → List (List Zc)
  | 0 => [[]]
  | q + 1 => (box T q).flatMap fun v => (List.range (2 * T + 1)).map fun a => (a, T) :: v

/-- A coded power of a rational code has the corresponding power as its value. -/
theorem qval_qpowc (x : Qc) (m : ℕ) : qval (qpowc x m) = qval x ^ m := by
  induction m with
  | zero => simp [qpowc]
  | succ m ih => rw [qpowc, qval_qmul, ih, pow_succ]

/-- A coded product of rational codes has the product of their values as its value. -/
theorem qval_qprod (l : List Qc) : qval (qprod l) = (l.map qval).prod := by
  induction l with
  | nil => simp [qprod]
  | cons a l ih => simp only [qprod, List.foldr_cons] at ih ⊢; rw [qval_qmul, ih]; simp [mul_comm]

/-- The coded pairing of two matrix codes is the sum of the products of their entries. -/
theorem qval_pairM (D : ℕ) (A B : Mc) :
    qval (pairM D A B) = ∑ i : Fin D, ∑ j : Fin D, mval D A i j * mval D B i j := by
  rw [pairM, qval_qsum, List.map_map, sum_range_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, qval_qsum, List.map_map]
  rw [sum_range_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [qval_qmul, mval]

/-- For a function into an additive commutative monoid, summing over the list `List.range N`
is summing over `Finset.range N`. -/
theorem list_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

private theorem mval_foldr_madd (D : ℕ) (l : List Mc) :
    mval D (l.foldr (madd D) (mzero D)) = (l.map (mval D)).sum := by
  induction l with
  | nil => simp [mval_mzero]
  | cons a l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons]; rw [mval_madd, ih]

private theorem mval_foldr_mmul (D : ℕ) (l : List Mc) :
    mval D (l.foldr (mmul D) (mone D)) = (l.map (mval D)).prod := by
  induction l with
  | nil => simp [mval_mone]
  | cons a l ih => simp only [List.foldr_cons, List.map_cons, List.prod_cons]; rw [mval_mmul, ih]

/-- The coded truncated exponential has the truncated exponential series as its value. -/
theorem mval_expM (D N : ℕ) (A : Mc) :
    mval D (expM D N A) = ∑ i ∈ Finset.range N, ((i.factorial : ℚ)⁻¹) • mval D A ^ i := by
  rw [expM, mval_foldr_madd, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, mval_msmul, mval_mpow]
  congr 1
  simp only [qval, zval]
  have : ((i.factorial - 1 : ℕ) : ℚ) + 1 = i.factorial := by
    have := i.factorial_pos
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]; simp

/-- `v ∈ box T q` iff `v` has length `q` and every pair in it is `(a, T)` with `a ≤ 2 * T`. -/
theorem mem_box (T q : ℕ) (v : List Zc) :
    v ∈ box T q ↔ v.length = q ∧ ∀ x ∈ v, x.2 = T ∧ x.1 ≤ 2 * T := by
  induction q generalizing v with
  | zero =>
    simp only [box, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | succ q ih =>
    simp only [box, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨w, hw, a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := (ih w).mp hw
      refine ⟨by simp [h1], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨rfl, by omega⟩
      · exact h2 x hx
    · rintro ⟨hl, hx⟩
      cases v with
      | nil => simp at hl
      | cons x w =>
        obtain ⟨h1, h2⟩ := hx x List.mem_cons_self
        refine ⟨w, (ih w).mpr ⟨by simpa using hl, fun y hy => hx y (List.mem_cons_of_mem _ hy)⟩,
          x.1, by omega, ?_⟩
        rw [← h1]

private theorem mval_zp (D : ℕ) (W W' : Mc) (U : (Matrix (Fin D) (Fin D) ℚ)ˣ) (hW : mval D W = U)
    (hW' : mval D W' = (U⁻¹ : (Matrix (Fin D) (Fin D) ℚ)ˣ)) (z : Zc) :
    mval D (zp D W W' z) = ((U ^ zval z : (Matrix (Fin D) (Fin D) ℚ)ˣ) : Matrix (Fin D) (Fin D)
        ℚ) := by
  unfold zp
  split_ifs with h
  · have hz : zval z = ((z.1 - z.2 : ℕ) : ℤ) := by simp [zval, Nat.cast_sub h]
    rw [hz, zpow_natCast, Units.val_pow_eq_pow_val, mval_mpow, hW]
  · have h' : z.1 ≤ z.2 := by omega
    have hz : zval z = -((z.2 - z.1 : ℕ) : ℤ) := by simp [zval, Nat.cast_sub h']
    rw [hz, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, mval_mpow, hW']

/-- If `Ws` and `Winv` code the units `U k` and their inverses for `k < Ws.length`, `matE`
codes the ordered product of their integer powers, with missing exponents read as zero. -/
theorem mval_matE (D : ℕ) (Ws Winv : List Mc) (e : List Zc)
    (U : ℕ → (Matrix (Fin D) (Fin D) ℚ)ˣ)
    (hU : ∀ k < Ws.length, mval D (Ws.getD k []) = U k ∧
      mval D (Winv.getD k []) = ((U k)⁻¹ : (Matrix (Fin D) (Fin D) ℚ)ˣ)) :
    mval D (matE D Ws Winv e) = ((List.range Ws.length).map fun k =>
      ((U k ^ zval (e.getD k (0, 0)) : (Matrix (Fin D) (Fin D) ℚ)ˣ) :
        Matrix (Fin D) (Fin D) ℚ)).prod := by
  rw [matE, mval_foldr_mmul, List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  exact mval_zp D _ _ (U k) (hU k hk').1 (hU k hk').2 _

private theorem zval_foldr_zadd (l : List Zc) : zval (l.foldr zadd (0, 0)) = (l.map zval).sum := by
  induction l with
  | nil => simp [zval]
  | cons a l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons]; rw [zval_zadd, ih]

/-- For each index below `n`, the coded combination has the matching integer combination
of entries, with absent coefficients and entries read as zero. -/
theorem zval_combo (n : ℕ) (ys : List (List Zc)) (c : List Zc) (t : ℕ) (ht : t < n) :
    zval ((combo n ys c).getD t (0, 0)) = ∑ l ∈ Finset.range ys.length,
      zval (c.getD l (0, 0)) * zval ((ys.getD l []).getD t (0, 0)) := by
  rw [combo, List.getD_eq_getElem _ _ (by simpa using ht)]
  simp only [List.getElem_map, List.getElem_range]
  rw [zval_foldr_zadd, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [zval_zmul]

/-- Each entry of a negated integer vector code is the negated entry. -/
theorem zval_negV (e : List Zc) (k : ℕ) : zval ((negV e).getD k (0, 0)) = -zval (e.getD k (0,
    0)) := by
  rw [negV]
  by_cases h : k < e.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
      List.getElem_map, zval_zneg]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]
    simp [zval]

/-- Linearly independent rational matrices have dual matrices for the entrywise pairing. -/
theorem exists_dual {D r : ℕ} (L : Fin r → Matrix (Fin D) (Fin D) ℚ)
    (hL : LinearIndependent ℚ L) :
    ∃ φ : Fin r → Matrix (Fin D) (Fin D) ℚ,
      ∀ a b, ∑ i, ∑ j, φ a i j * L b i j = if a = b then 1 else 0 := by
  classical
  let f : Submodule.span ℚ (Set.range L) →ₗ[ℚ] (Fin r → ℚ) :=
    (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin r)).toLinearMap.comp hL.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨fun a i j => g (Matrix.single i j 1) a, fun a b => ?_⟩
  have h1 : g (L b) = f ⟨L b, Submodule.subset_span ⟨b, rfl⟩⟩ := by
    rw [← hg]; rfl
  have h2 : f ⟨L b, Submodule.subset_span ⟨b, rfl⟩⟩ = Pi.single b (1 : ℚ) := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hL.repr_eq_single b _ rfl, Finsupp.linearEquivFunOnFinite_single]
  have h3 : g (L b) = ∑ i, ∑ j, L b i j • g (Matrix.single i j 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (L b)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have h4 := congrFun (h3.symm.trans (h1.trans h2)) a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h4
  rw [Pi.single_apply] at h4
  rw [show (∑ i, ∑ j, g (Matrix.single i j 1) a * L b i j) =
      ∑ i, ∑ j, L b i j * g (Matrix.single i j 1) a by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _]
  rw [h4]

section Primrec

open Primrec

private theorem primrec_zp : Primrec fun x : (ℕ × Mc × Mc)
    × Zc => zp x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  unfold zp
  have h1 : Primrec fun x : (ℕ × Mc × Mc) × Zc => mpow x.1.1 x.1.2.1 (x.2.1 - x.2.2) :=
    (primrec_mpow.comp (((fst.comp fst).pair (fst.comp (snd.comp fst))).pair
      (nat_sub.comp (fst.comp snd) (snd.comp snd)))).of_eq fun _ => rfl
  have h2 : Primrec fun x : (ℕ × Mc × Mc) × Zc => mpow x.1.1 x.1.2.2 (x.2.2 - x.2.1) :=
    (primrec_mpow.comp (((fst.comp fst).pair (snd.comp (snd.comp fst))).pair
      (nat_sub.comp (snd.comp snd) (fst.comp snd)))).of_eq fun _ => rfl
  exact Primrec.ite (nat_le.comp (snd.comp snd) (fst.comp snd)) h1 h2

/-- Coded products of integer powers of matrix codes are primitive recursive. -/
theorem primrec_matE : Primrec fun x : ℕ × List Mc × List Mc × List Zc =>
    matE x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold matE
  have hin : Primrec₂ fun (x : ℕ × List Mc × List Mc × List Zc) (k : ℕ) =>
      zp x.1 (x.2.1.getD k []) (x.2.2.1.getD k []) (x.2.2.2.getD k (0, 0)) :=
    (primrec_zp.comp (((fst.comp fst).pair (((list_getD []).comp (fst.comp (snd.comp fst)) snd).pair
      ((list_getD []).comp (fst.comp (snd.comp (snd.comp fst))) snd))).pair
      ((list_getD (0, 0)).comp (snd.comp (snd.comp (snd.comp fst))) snd))).of_eq fun _ => rfl
  have hl := list_map (f := fun x : ℕ × List Mc × List Mc × List Zc => List.range x.2.1.length)
    (list_range.comp (list_length.comp (fst.comp snd))) hin
  have hstep : Primrec₂ fun (x : ℕ × List Mc × List Mc × List Zc) (p : Mc × Mc) =>
      mmul x.1 p.1 p.2 :=
    (primrec_mmul.comp ((fst.comp fst).pair ((fst.comp snd).pair (snd.comp snd)))).of_eq
      fun _ => rfl
  exact list_foldr hl (primrec_mone.comp fst) hstep

/-- Coded truncated exponentials are primitive recursive. -/
theorem primrec_expM : Primrec fun x : (ℕ × ℕ) × Mc => expM x.1.1 x.1.2 x.2 := by
  unfold expM
  have hin : Primrec₂ fun (x : (ℕ × ℕ) × Mc) (i : ℕ) =>
      msmul x.1.1 ((1, 0), i.factorial - 1) (mpow x.1.1 x.2 i) := by
    have hf : Primrec Nat.factorial := by
      have h1 := nat_rec₁ (α := ℕ) 1 (show Primrec₂ fun (n IH : ℕ) => (n + 1) * IH from
        nat_mul.comp (succ.comp fst) snd)
      refine h1.of_eq fun n => ?_
      induction n with
      | zero => rfl
      | succ n ih => simp only [Nat.factorial_succ] at ih ⊢; rw [← ih]
    exact (primrec_msmul.comp ((fst.comp (fst.comp fst)).pair
      ((((const 1).pair (const 0)).pair (nat_sub.comp (hf.comp snd) (const 1))).pair
      (primrec_mpow.comp (((fst.comp (fst.comp fst)).pair (snd.comp fst)).pair snd))))).of_eq
        fun _ => rfl
  have hl := list_map (f := fun x : (ℕ × ℕ) × Mc => List.range x.1.2)
    (list_range.comp (snd.comp fst)) hin
  have hstep : Primrec₂ fun (x : (ℕ × ℕ) × Mc) (p : Mc × Mc) => madd x.1.1 p.1 p.2 :=
    (primrec_madd.comp ((fst.comp (fst.comp fst)).pair ((fst.comp snd).pair (snd.comp snd)))).of_eq
      fun _ => rfl
  exact list_foldr hl (primrec_mzero.comp (fst.comp fst)) hstep

/-- The coded entrywise pairing of matrix codes is primitive recursive. -/
theorem primrec_pairM : Primrec fun x : ℕ × Mc × Mc => pairM x.1 x.2.1 x.2.2 := by
  unfold pairM
  have hin : Primrec₂ fun (q : (ℕ × Mc × Mc) × ℕ) (j : ℕ) =>
      qmul (ent q.1.2.1 q.2 j) (ent q.1.2.2 q.2 j) :=
    primrec_qmul.comp (primrec_ent' (fst.comp (snd.comp (fst.comp fst))) (snd.comp fst) snd)
      (primrec_ent' (snd.comp (snd.comp (fst.comp fst))) (snd.comp fst) snd)
  have hrow : Primrec₂ fun (x : ℕ × Mc × Mc) (i : ℕ) =>
      qsum ((List.range x.1).map fun j => qmul (ent x.2.1 i j) (ent x.2.2 i j)) :=
    primrec_qsum (list_map (f := fun q : (ℕ × Mc × Mc) × ℕ => List.range q.1.1)
      (list_range.comp (fst.comp fst)) hin)
  exact primrec_qsum (list_map (f := fun x : ℕ × Mc × Mc => List.range x.1)
    (list_range.comp fst) hrow)

/-- Negation of integer vector codes is primitive recursive. -/
theorem primrec_negV : Primrec negV := by
  unfold negV
  exact list_map Primrec.id (primrec_zneg.comp snd).to₂

/-- Powers of rational codes are primitive recursive. -/
theorem primrec_qpowc : Primrec₂ qpowc := by
  have h : ∀ (x : Qc) (m : ℕ), qpowc x m = (fun P => qmul P x)^[m] qone := by
    intro x m
    induction m with
    | zero => rfl
    | succ m ih => rw [qpowc, ih, Function.iterate_succ_apply']
  have hstep : Primrec₂ fun (x : Qc × ℕ) (P : Qc) => qmul P x.1 :=
    (primrec_qmul.comp snd (fst.comp fst)).of_eq fun _ => rfl
  have := nat_iterate (f := fun x : Qc × ℕ => x.2) snd (const qone) hstep
  exact this.of_eq fun x => (h _ _).symm

/-- Products of lists of rational codes are primitive recursive. -/
theorem primrec_qprod : Primrec qprod := by
  unfold qprod
  exact list_foldr Primrec.id (const qone) (primrec_qmul.comp (fst.comp snd) (snd.comp snd)).to₂

/-- Coded integer combinations of integer vector codes are primitive recursive. -/
theorem primrec_combo : Primrec fun x : ℕ × List (List Zc) × List Zc => combo x.1 x.2.1 x.2.2 := by
  unfold combo
  have hin : Primrec₂ fun (q : (ℕ × List (List Zc) × List Zc) × ℕ) (l : ℕ) =>
      zmul (q.1.2.2.getD l (0, 0)) ((q.1.2.1.getD l []).getD q.2 (0, 0)) :=
    primrec_zmul.comp ((list_getD (0, 0)).comp (snd.comp (snd.comp (fst.comp fst))) snd)
      ((list_getD (0, 0)).comp ((list_getD []).comp (fst.comp (snd.comp (fst.comp fst))) snd)
        (snd.comp fst))
  have hrow : Primrec₂ fun (x : ℕ × List (List Zc) × List Zc) (t : ℕ) =>
      ((List.range x.2.1.length).map fun l =>
        zmul (x.2.2.getD l (0, 0)) ((x.2.1.getD l []).getD t (0, 0))).foldr zadd (0, 0) :=
    list_foldr (list_map (f := fun q : (ℕ × List (List Zc) × List Zc) × ℕ =>
      List.range q.1.2.1.length) (list_range.comp (list_length.comp (fst.comp (snd.comp fst)))) hin)
      (const (0, 0)) (primrec_zadd.comp (fst.comp snd) (snd.comp snd)).to₂
  exact list_map (f := fun x : ℕ × List (List Zc) × List Zc => List.range x.1)
    (list_range.comp fst) hrow

/-- The list of all integer vector codes in a box is primitive recursive. -/
theorem primrec_box : Primrec₂ box := by
  have h : ∀ T q, box T q = (fun B => B.flatMap fun v =>
      (List.range (2 * T + 1)).map fun a => ((a, T) : Zc) :: v)^[q] [[]] := by
    intro T q
    induction q with
    | zero => rfl
    | succ q ih => rw [box, ih, Function.iterate_succ_apply']
  have hstep : Primrec₂ fun (x : ℕ × ℕ) (B : List (List Zc)) =>
      B.flatMap fun v => (List.range (2 * x.1 + 1)).map fun a => ((a, x.1) : Zc) :: v := by
    have hin : Primrec₂ fun (p : (ℕ × ℕ) × List (List Zc)) (v : List Zc) =>
        (List.range (2 * p.1.1 + 1)).map fun a => ((a, p.1.1) : Zc) :: v :=
      list_map (f := fun q : ((ℕ × ℕ) × List (List Zc)) × List Zc => List.range (2 * q.1.1.1 + 1))
        (list_range.comp (succ.comp (nat_mul.comp (const 2) (fst.comp (fst.comp fst)))))
        (list_cons.comp (snd.pair (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst)).to₂
    exact list_flatMap snd hin
  have := nat_iterate (f := fun x : ℕ × ℕ => x.2) snd (const [[]]) hstep
  exact this.of_eq fun x => (h _ _).symm

end Primrec

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal.RatCode
