/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianConjugacy.RatCode
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul

/-!
# Codes for rational matrices

Square rational matrices coded by lists of rows, with primitive recursive products, sums,
powers, traces, entry sums and entrywise equality.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal.RatCode

open Matrix

/-- A code for a square rational matrix: a list of rows. -/
abbrev Mc := List (List Qc)

/-- An entry of a matrix code, zero outside the list. -/
def ent (M : Mc) (i j : ℕ) : Qc := (M.getD i []).getD j qzero

/-- The matrix of size `D` coded by a list of rows. -/
def mval (D : ℕ) (M : Mc) : Matrix (Fin D) (Fin D) ℚ := fun i j => qval (ent M i j)

/-- The sum of a list of rational codes. -/
def qsum (l : List Qc) : Qc := l.foldr qadd qzero

/-- A coded sum of rational codes has the sum of their values as its value. -/
theorem qval_qsum (l : List Qc) : qval (qsum l) = (l.map qval).sum := by
  induction l with
  | nil => simp [qsum]
  | cons a l ih => simp [qsum, List.foldr_cons, qval_qadd, ← ih]

/-- A matrix code given entrywise. -/
def mk (D : ℕ) (f : ℕ → ℕ → Qc)
    : Mc := (List.range D).map fun i => (List.range D).map fun j => f i j

private theorem ent_mk {D : ℕ} (f : ℕ → ℕ → Qc) {i j : ℕ} (hi : i < D) (hj : j < D) :
    ent (mk D f) i j = f i j := by
  simp [ent, mk, List.getD_eq_getElem?_getD, hi, hj]

/-- An entry of a matrix code given entrywise has the value of the given code. -/
theorem mval_mk {D : ℕ} (f : ℕ → ℕ → Qc) (i j : Fin D) :
    mval D (mk D f) i j = qval (f i j) := by
  simp [mval, ent_mk f i.2 j.2]

/-- Product of matrix codes. -/
def mmul (D : ℕ) (A B : Mc) : Mc :=
  mk D fun i j => qsum ((List.range D).map fun k => qmul (ent A i k) (ent B k j))

/-- Sum of matrix codes. -/
def madd (D : ℕ) (A B : Mc) : Mc := mk D fun i j => qadd (ent A i j) (ent B i j)

/-- Negation of a matrix code. -/
def mneg (D : ℕ) (A : Mc) : Mc := mk D fun i j => qneg (ent A i j)

/-- Scalar multiple of a matrix code. -/
def msmul (D : ℕ) (c : Qc) (A : Mc) : Mc := mk D fun i j => qmul c (ent A i j)

/-- The identity matrix code. -/
def mone (D : ℕ) : Mc := mk D fun i j => if i = j then qone else qzero

/-- The zero matrix code. -/
def mzero (D : ℕ) : Mc := mk D fun _ _ => qzero

/-- Powers of a matrix code. -/
def mpow (D : ℕ) (A : Mc) : ℕ → Mc
  | 0 => mone D
  | n + 1 => mmul D (mpow D A n) A

/-- The trace of a matrix code. -/
def mtrace (D : ℕ) (A : Mc) : Qc := qsum ((List.range D).map fun i => ent A i i)

/-- The sum of the absolute values of the entries of a matrix code. -/
def mentry (D : ℕ) (A : Mc) : Qc :=
  qsum ((List.range D).map fun i => qsum ((List.range D).map fun j => qabs (ent A i j)))

/-- For `f : ℕ → ℚ`, the sum over the list `List.range D` equals the sum over `Fin D`. -/
theorem sum_range_fin (D : ℕ) (f : ℕ → ℚ) :
    ((List.range D).map f).sum = ∑ i : Fin D, f i := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

/-- The coded product of matrix codes has the matrix product as its value. -/
theorem mval_mmul (D : ℕ) (A B : Mc) : mval D (mmul D A B) = mval D A * mval D B := by
  funext i j
  rw [mmul, mval_mk]
  simp only [qval_qsum, List.map_map, Function.comp_def, qval_qmul, Matrix.mul_apply]
  rw [sum_range_fin]
  rfl

/-- The coded sum of matrix codes has the matrix sum as its value. -/
theorem mval_madd (D : ℕ) (A B : Mc) : mval D (madd D A B) = mval D A + mval D B := by
  funext i j; rw [madd, mval_mk]; simp [qval_qadd, mval]

/-- The coded negation of a matrix code has the negated matrix as its value. -/
theorem mval_mneg (D : ℕ) (A : Mc) : mval D (mneg D A) = -mval D A := by
  funext i j; rw [mneg, mval_mk]; simp [qval_qneg, mval]

/-- The coded scalar multiple of a matrix code has the scalar multiple as its value. -/
theorem mval_msmul (D : ℕ) (c : Qc) (A : Mc) : mval D (msmul D c A) = qval c • mval D A := by
  funext i j; rw [msmul, mval_mk]; simp [qval_qmul, mval]

/-- The identity matrix code has the identity matrix as its value. -/
theorem mval_mone (D : ℕ) : mval D (mone D) = 1 := by
  funext i j; rw [mone, mval_mk]
  by_cases h : i = j
  · subst h; simp
  · have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    simp [this, Matrix.one_apply_ne h]

/-- The zero matrix code has the zero matrix as its value. -/
theorem mval_mzero (D : ℕ) : mval D (mzero D) = 0 := by
  funext i j; rw [mzero, mval_mk]; simp

/-- A coded power of a matrix code has the matrix power as its value. -/
theorem mval_mpow (D : ℕ) (A : Mc) (n : ℕ) : mval D (mpow D A n) = mval D A ^ n := by
  induction n with
  | zero => simp [mpow, mval_mone]
  | succ n ih => rw [mpow, mval_mmul, ih, pow_succ]

/-- The coded trace of a matrix code has the trace of its value as its value. -/
theorem qval_mtrace (D : ℕ) (A : Mc) : qval (mtrace D A) = Matrix.trace (mval D A) := by
  rw [mtrace, qval_qsum, List.map_map]
  rw [sum_range_fin]
  rfl

/-- The coded entry sum of a matrix code is the sum of the absolute values of the entries. -/
theorem qval_mentry (D : ℕ) (A : Mc) :
    qval (mentry D A) = ∑ i : Fin D, ∑ j : Fin D, |mval D A i j| := by
  rw [mentry, qval_qsum, List.map_map, sum_range_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, qval_qsum, List.map_map]
  rw [sum_range_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [qval_qabs, mval]

/-- Entrywise equality of the coded matrices. -/
def meq (D : ℕ) (A B : Mc) : Prop := ∀ i < D, ∀ j < D, qeq (ent A i j) (ent B i j)

/-- Entrywise equality of matrix codes is equality of the matrices they code. -/
theorem meq_iff (D : ℕ) (A B : Mc) : meq D A B ↔ mval D A = mval D B := by
  constructor
  · intro h
    funext i j
    exact (qeq_iff _ _).mp (h i i.2 j j.2)
  · intro h i hi j hj
    exact (qeq_iff _ _).mpr (congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩)

/-- Entrywise equality of matrix codes is decidable. -/
private instance (D : ℕ) : DecidableRel (meq D) := fun A B => by unfold meq; infer_instance

section Primrec

open Primrec

variable {α : Type*} [Primcodable α]

private theorem primrec_ent : Primrec fun x : Mc × ℕ × ℕ => ent x.1 x.2.1 x.2.2 :=
  (list_getD qzero).comp ((list_getD []).comp fst (fst.comp snd)) (snd.comp snd)

/-- Given primitive recursive functions for a matrix code and two indices, the corresponding
entry is primitive recursive. -/
theorem primrec_ent' {A : α → Mc} {i j : α → ℕ} (hA : Primrec A) (hi : Primrec i)
    (hj : Primrec j) : Primrec fun a => ent (A a) (i a) (j a) :=
  primrec_ent.comp (hA.pair (hi.pair hj))

/-- On a primitively codable type, a primitive recursive list of rational codes has a
primitive recursive coded sum. -/
theorem primrec_qsum {l : α → List Qc} (hl : Primrec l) : Primrec fun a => qsum (l a) := by
  unfold qsum
  exact list_foldr (f := l) (g := fun _ => qzero) (h := fun _ p => qadd p.1 p.2) hl (const qzero)
    (show Primrec₂ (fun (_ : α) (p : Qc × Qc) => qadd p.1 p.2) from
      primrec_qadd.comp (fst.comp snd) (snd.comp snd))

private theorem primrec_mk {D : α → ℕ} {g : α → ℕ × ℕ → Qc} (hD : Primrec D) (hg : Primrec₂ g) :
    Primrec fun a => mk (D a) (fun i j => g a (i, j)) := by
  have hrow : Primrec₂ fun (a : α) (i : ℕ) => (List.range (D a)).map fun j => g a (i, j) := by
    have : Primrec fun p : α × ℕ => (List.range (D p.1)).map fun j => g p.1 (p.2, j) :=
      list_map (f := fun p : α × ℕ => List.range (D p.1)) (g := fun p j => g p.1 (p.2, j))
        (list_range.comp (hD.comp fst))
        (show Primrec₂ (fun (p : α × ℕ) (j : ℕ) => g p.1 (p.2, j)) from
          hg.comp (fst.comp fst) ((snd.comp fst).pair snd))
    exact this
  exact list_map (f := fun a => List.range (D a)) (list_range.comp hD) hrow

/-- Products of matrix codes are primitive recursive. -/
theorem primrec_mmul : Primrec fun x : ℕ × Mc × Mc => mmul x.1 x.2.1 x.2.2 := by
  unfold mmul
  have hg : Primrec₂ fun (x : ℕ × Mc × Mc) (p : ℕ × ℕ) => qsum ((List.range x.1).map fun k =>
      qmul (ent x.2.1 p.1 k) (ent x.2.2 k p.2)) := by
    have hin : Primrec₂ fun (q : (ℕ × Mc × Mc) × ℕ × ℕ) (k : ℕ) =>
        qmul (ent q.1.2.1 q.2.1 k) (ent q.1.2.2 k q.2.2) :=
      primrec_qmul.comp
        (primrec_ent' (fst.comp (snd.comp (fst.comp fst))) (fst.comp (snd.comp fst)) snd)
        (primrec_ent' (snd.comp (snd.comp (fst.comp fst))) snd (snd.comp (snd.comp fst)))
    exact primrec_qsum (list_map (f := fun q : (ℕ × Mc × Mc) × ℕ × ℕ => List.range q.1.1)
      (list_range.comp (fst.comp fst)) hin)
  exact primrec_mk (D := fun x : ℕ × Mc × Mc => x.1) fst hg

/-- Sums of matrix codes are primitive recursive. -/
theorem primrec_madd : Primrec fun x : ℕ × Mc × Mc => madd x.1 x.2.1 x.2.2 := by
  unfold madd
  have hg : Primrec₂ fun (x : ℕ × Mc × Mc) (p : ℕ × ℕ) =>
      qadd (ent x.2.1 p.1 p.2) (ent x.2.2 p.1 p.2) :=
    primrec_qadd.comp (primrec_ent' (fst.comp (snd.comp fst)) (fst.comp snd) (snd.comp snd))
      (primrec_ent' (snd.comp (snd.comp fst)) (fst.comp snd) (snd.comp snd))
  exact primrec_mk (D := fun x : ℕ × Mc × Mc => x.1) fst hg

/-- Negation of matrix codes is primitive recursive. -/
theorem primrec_mneg : Primrec fun x : ℕ × Mc => mneg x.1 x.2 := by
  unfold mneg
  have hg : Primrec₂ fun (x : ℕ × Mc) (p : ℕ × ℕ) => qneg (ent x.2 p.1 p.2) :=
    primrec_qneg.comp (primrec_ent' (snd.comp fst) (fst.comp snd) (snd.comp snd))
  exact primrec_mk (D := fun x : ℕ × Mc => x.1) fst hg

/-- Scalar multiples of matrix codes are primitive recursive. -/
theorem primrec_msmul : Primrec fun x : ℕ × Qc × Mc => msmul x.1 x.2.1 x.2.2 := by
  unfold msmul
  have hg : Primrec₂ fun (x : ℕ × Qc × Mc) (p : ℕ × ℕ) => qmul x.2.1 (ent x.2.2 p.1 p.2) :=
    primrec_qmul.comp (fst.comp (snd.comp fst))
      (primrec_ent' (snd.comp (snd.comp fst)) (fst.comp snd) (snd.comp snd))
  exact primrec_mk (D := fun x : ℕ × Qc × Mc => x.1) fst hg

/-- The identity matrix code of a given size is primitive recursive. -/
theorem primrec_mone : Primrec mone := by
  unfold mone
  have hg : Primrec₂ fun (_ : ℕ) (p : ℕ × ℕ) => if p.1 = p.2 then qone else qzero :=
    Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp snd)) (const qone) (const qzero)
  exact primrec_mk (D := fun x : ℕ => x) Primrec.id hg

/-- The zero matrix code of a given size is primitive recursive. -/
theorem primrec_mzero : Primrec mzero := by
  unfold mzero
  have hg : Primrec₂ fun (_ : ℕ) (_ : ℕ × ℕ) => qzero := const qzero
  exact primrec_mk (D := fun x : ℕ => x) Primrec.id hg

private theorem mpow_eq_iterate (D : ℕ) (A : Mc) (n : ℕ) :
    mpow D A n = (fun P => mmul D P A)^[n] (mone D) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mpow, ih, Function.iterate_succ_apply']

/-- Powers of matrix codes are primitive recursive. -/
theorem primrec_mpow : Primrec fun x : (ℕ × Mc) × ℕ => mpow x.1.1 x.1.2 x.2 := by
  have hg : Primrec fun q : ((ℕ × Mc) × ℕ) × Mc => ((q.1.1.1, q.2, q.1.1.2) : ℕ × Mc × Mc) :=
    (fst.comp (fst.comp fst)).pair (snd.pair (snd.comp (fst.comp fst)))
  have hstep : Primrec₂ fun (x : (ℕ × Mc) × ℕ) (P : Mc) => mmul x.1.1 P x.1.2 :=
    (primrec_mmul.comp hg).of_eq fun q => rfl
  have h1 : Primrec fun x : (ℕ × Mc) × ℕ => mone x.1.1 := primrec_mone.comp (fst.comp fst)
  have := nat_iterate (f := fun x : (ℕ × Mc) × ℕ => x.2) snd h1 hstep
  exact this.of_eq fun x => (mpow_eq_iterate _ _ _).symm

/-- Traces of matrix codes are primitive recursive. -/
theorem primrec_mtrace : Primrec fun x : ℕ × Mc => mtrace x.1 x.2 := by
  unfold mtrace
  have hin : Primrec₂ fun (x : ℕ × Mc) (i : ℕ) => ent x.2 i i :=
    primrec_ent' (snd.comp fst) snd snd
  exact primrec_qsum (list_map (f := fun x : ℕ × Mc => List.range x.1)
    (list_range.comp fst) hin)

/-- Entry sums of matrix codes are primitive recursive. -/
theorem primrec_mentry : Primrec fun x : ℕ × Mc => mentry x.1 x.2 := by
  unfold mentry
  have hin : Primrec₂ fun (q : (ℕ × Mc) × ℕ) (j : ℕ) => qabs (ent q.1.2 q.2 j) :=
    primrec_qabs.comp (primrec_ent' (snd.comp (fst.comp fst)) (snd.comp fst) snd)
  have hrow : Primrec₂ fun (x : ℕ × Mc) (i : ℕ) =>
      qsum ((List.range x.1).map fun j => qabs (ent x.2 i j)) :=
    primrec_qsum (list_map (f := fun q : (ℕ × Mc) × ℕ => List.range q.1.1)
      (list_range.comp (fst.comp fst)) hin)
  exact primrec_qsum (list_map (f := fun x : ℕ × Mc => List.range x.1) (list_range.comp fst) hrow)

private theorem meq_decide (D : ℕ) (A B : Mc) : decide (meq D A B) =
    (List.range D).all fun i => (List.range D).all fun j => decide (qeq (ent A i j)
        (ent B i j)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  simp only [List.mem_range, List.all_eq_true, decide_eq_true_eq]
  rfl

/-- Entrywise equality of matrix codes is a primitive recursive relation. -/
theorem primrec_meq : PrimrecRel fun (x : ℕ × Mc) (B : Mc) => meq x.1 x.2 B := by
  have hin : Primrec₂ fun (q : ((ℕ × Mc) × Mc) × ℕ) (j : ℕ) =>
      decide (qeq (ent q.1.1.2 q.2 j) (ent q.1.2 q.2 j)) :=
    (PrimrecPred.decide (primrec_qeq.comp
      (primrec_ent' (snd.comp (fst.comp (fst.comp fst))) (snd.comp fst) snd)
      (primrec_ent' (snd.comp (fst.comp fst)) (snd.comp fst) snd))).of_eq fun _ => rfl
  have hrow : Primrec₂ fun (p : (ℕ × Mc) × Mc) (i : ℕ) =>
      (List.range p.1.1).all fun j => decide (qeq (ent p.1.2 i j) (ent p.2 i j)) :=
    list_all (f := fun q : ((ℕ × Mc) × Mc) × ℕ => List.range q.1.1.1)
      (list_range.comp (fst.comp (fst.comp fst))) hin
  have := list_all (f := fun p : (ℕ × Mc) × Mc => List.range p.1.1)
    (list_range.comp (fst.comp fst)) hrow
  exact primrecRel_iff_primrec_decide.mpr (this.of_eq fun p => (meq_decide _ _ _).symm)

end Primrec

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal.RatCode
