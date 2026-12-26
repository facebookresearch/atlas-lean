/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Eight power resultants of Lehmer’s polynomial via a reciprocal quintic -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768

private def fc : Fin 11 → ℚ :=
  ![1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]

private def hc : Fin 6 → ℚ :=
  ![3, 4, -5, -5, 1, 1]

private def pr : Fin 8 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19]

private def gc : Fin 8 → Fin 5 → ℚ :=
  ![![-2, 1, 4, 0, -1], ![-4, 0, 5, 0, -1], ![0, -4, 4, 1, -1], ![0, -2, 1, 2, -1],
    ![0, 0, -2, 3, -1], ![0, 0, -2, 3, -1], ![-12, 0, 7, 0, -1], ![0, -2, -5, -4, -1]]

private def signed : Fin 8 → ℤ :=
  ![-1, -1, 3, 3, -9, -9, 3, 3]

private def comp : Matrix (Fin 10) (Fin 10) ℚ := fun i j ↦
  if j.val = 9 then -fc (Fin.ofNat 11 i.val) else if i.val = j.val + 1 then 1 else 0

private noncomputable def recip (n : ℕ) (c : Fin n → ℚ) : Polynomial ℚ :=
  ∑ j : Fin n,
    Polynomial.C (c j) * Polynomial.X ^ (5 - j.val) * (Polynomial.X ^ 2 + 1) ^ j.val

private abbrev Sq (n : ℕ) :=
  Matrix (Fin n) (Fin n) ℚ

private def fac {n : ℕ} (A : Sq (n + 1)) (i : Fin (n + 1)) : ℚ :=
  if i = 0 then 0 else -A i 0 / A 0 0

private def gaussL {n : ℕ} (A : Sq (n + 1)) : Sq (n + 1) := fun i j ↦
  (if i = j then 1 else 0) + (if j = 0 then fac A i else 0)

private theorem lowerDet {n : ℕ} (A : Sq (n + 1)) : (gaussL A).det = 1 := by
  have lower : (gaussL A).IsLowerTriangular := by
    intro i j hj; change i < j at hj;
    have j0 : j ≠ 0 := by intro e; subst j; exact (not_lt_of_ge (Fin.zero_le i)) hj
    simp [gaussL, ne_of_lt hj, j0]
  rw [Matrix.det_of_isLowerTriangular (M := gaussL A) lower];
  have e (i : Fin (n + 1)) : gaussL A i i = 1 := by
    by_cases h : i = 0 <;> simp [gaussL, fac, h]
  simp [e]

private theorem elimEntry {n : ℕ} (A : Sq (n + 1)) (i j : Fin (n + 1)) :
    (gaussL A * A) i j = A i j + fac A i * A 0 j := by
  simp [Matrix.mul_apply, gaussL, add_mul, Finset.sum_add_distrib, ite_mul]

private def chop {n : ℕ} (A : Sq (n + 1)) : Sq n := fun i j ↦
  A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ

private theorem detStep {n : ℕ} (A : Sq (n + 1)) (h : A 0 0 ≠ 0) :
    A.det = A 0 0 * (chop A).det := by
  have eq : (gaussL A * A).det = A.det := by rw [Matrix.det_mul, lowerDet, one_mul]
  have c (i : Fin n) : (gaussL A * A) i.succ 0 = 0 := by
    rw [elimEntry]
    simp [fac, Fin.succ_ne_zero, h]
  have s : (gaussL A * A).submatrix (Fin.succAbove 0) Fin.succ = chop A := by
    ext i j
    simp [Matrix.submatrix_apply, elimEntry, chop, fac, sub_eq_add_neg, neg_div, neg_mul]
  rw [← eq, Matrix.det_succ_column_zero, Fin.sum_univ_succ, s]; simp [c, elimEntry, fac]

private def store {n : ℕ} (A : Sq n) :=
  Array.ofFn (fun i ↦ Array.ofFn (A i))

private def loadM (n : ℕ) (a : Array (Array ℚ)) : Sq n := fun i j ↦ (a[i.val]!)[j.val]!

private theorem round {n : ℕ} (A : Sq n) : loadM n (store A) = A := by
  ext i j
  simp [loadM, store]

private def computeDet : ℕ → Array (Array ℚ) → Option ℚ
  | 0, _ => some 1
  | n + 1, a =>
    let A := loadM (n + 1) a;
    let pivot := A 0 0;
    if pivot = 0 then none else (computeDet n (store (chop A))).map (pivot * ·)

private theorem certified (n : ℕ) (a : Array (Array ℚ)) (v : ℚ)
    (h : computeDet n a = some v) : (loadM n a).det = v := by
  induction n generalizing a v with
  | zero => rw [Matrix.det_fin_zero]; exact Option.some.inj h
  | succ n ih =>
    rw [computeDet] at h
    dsimp only at h
    split_ifs at h with z
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨d, he, eq⟩ := h; have l := ih _ _ he; rw [round] at l; rw [detStep _ z, l];
    exact eq

private def upper (n t : ℕ) : Sq n := fun i j ↦
  if i ≤ j then ((j.val.choose i.val : ℕ) : ℚ) * (t : ℚ) ^ (j.val - i.val) else 0

private theorem upperDet (n t : ℕ) : (upper n t).det = 1 := by
  have u : (upper n t).IsUpperTriangular := by
    intro i j h; change j < i at h
    simp [upper, not_le.mpr h]
  rw [Matrix.det_of_isUpperTriangular (M := upper n t) u]; simp [upper]

private def alg {n : ℕ} (A : Sq n) (t : ℕ) :=
  computeDet n (store (upper n t * A))

private theorem algOK {n : ℕ} (A : Sq n) (t : ℕ) (v : ℚ) (h : alg A t = some v) : A.det = v :=
  by have z := certified n _ _ h; simpa [round, Matrix.det_mul, upperDet] using z

open Polynomial
private def co {n : ℕ} (c : Fin n → ℚ) (k : ℕ) : ℚ :=
  if h : k < n then c ⟨k, h⟩ else 0

private theorem ofFn_eq_sum (n : ℕ) (c : Fin n → ℚ) :
    Polynomial.ofFn n c = ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.val := by
  rw [Polynomial.ofFn_eq_sum_monomial]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

private theorem denseCo {n : ℕ} (c : Fin n → ℚ) (k : ℕ) :
    (Polynomial.ofFn n c).coeff k = co c k := by
  unfold co
  split_ifs with h
  · exact Polynomial.ofFn_coeff_eq_val_of_lt c h
  · exact Polynomial.ofFn_coeff_eq_zero_of_ge c (by omega)

private def ev {n : ℕ} (c : Fin n → ℚ) (t : ℚ) :=
  ∑ i : Fin n, c i * t ^ i.val

private theorem denseEv {n : ℕ} (c : Fin n → ℚ) (t : ℚ) :
    (Polynomial.ofFn n c).eval t = ev c t := by
  simp [ofFn_eq_sum, ev, Polynomial.eval_finsetSum]

private theorem degBound (n : ℕ) (c : Fin (n + 1) → ℚ) :
    (Polynomial.ofFn (n + 1) c).natDegree ≤ n :=
  Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (by omega) c)

private theorem degOK (n : ℕ) (c : Fin (n + 1) → ℚ) (hc : c (Fin.last n) ≠ 0) :
    (Polynomial.ofFn (n + 1) c).natDegree = n := by
  apply le_antisymm (degBound n c)
  apply Polynomial.le_natDegree_of_ne_zero; rw [denseCo]; unfold co;
  simp only [show n < n + 1 by omega, ↓reduceDIte];
  rw [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n by apply Fin.ext; rfl]; exact hc

private def numSyl (m n : ℕ) (f : Fin (m + 1) → ℚ) (g : Fin (n + 1) → ℚ) : Sq (m + n) :=
  fun i j ↦
  j.addCases (fun j ↦ if j.val ≤ i.val ∧ i.val ≤ j.val + n then co g (i.val - j.val) else 0)
    (fun j ↦ if j.val ≤ i.val ∧ i.val ≤ j.val + m then co f (i.val - j.val) else 0)

private theorem sylEq (m n : ℕ) (f : Fin (m + 1) → ℚ) (g : Fin (n + 1) → ℚ) :
    Polynomial.sylvester (Polynomial.ofFn _ f) (Polynomial.ofFn _ g) m n = numSyl m n f g := by
  ext i j
  unfold Polynomial.sylvester numSyl; simp_rw [denseCo]; rfl

private def pre {n : ℕ} (A : Sq n) (t : ℕ) :=
  if t = 0 then computeDet n (store A) else alg A t

private theorem preOK {n : ℕ} (A : Sq n) (t : ℕ) (v : ℚ) (e : pre A t = some v) : A.det = v := by
  unfold pre at e; split_ifs at e with h
  · exact round A ▸ certified n _ _ e
  · exact algOK A t _ e

private def a0 : Sq 10 := fun i j ↦
  (((((#[1, 2, 4, 8, 16, 32, 64, 128, 256, 512] : Array ℕ)[i.val]! >>> (1 * j.val)) % 2 : ℕ) :
        ℤ) +
      (0) :
    ℤ)

private def a1 : Sq 10 := fun i j ↦
  (((((#[87381, 87382, 349529, 611685, 611733, 611925, 612693, 615765, 365909, 152917] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a2 : Sq 10 := fun i j ↦
  (((((#[546133, 283989, 87382, 152921, 415077, 415125, 415317, 416085, 615765, 562517] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a3 : Sq 10 := fun i j ↦
  (((((#[136533, 333141, 283989, 300374, 365913, 628069, 628117, 628309, 416085, 402773] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a4 : Sq 10 := fun i j ↦
  (((((#[296277, 83285, 333141, 337237, 353622, 419161, 681317, 681365, 628309, 362837] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a5 : Sq 10 := fun i j ↦
  (((((#[336213, 282965, 83285, 346453, 350549, 366934, 432473, 694629, 681365, 614997] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a6 : Sq 10 := fun i j ↦
  (((((#[84053, 70741, 282965, 348757, 611925, 616021, 632406, 697945, 694629, 415893] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a7 : Sq 10 := fun i j ↦
  (((((#[283157, 17685, 70741, 349333, 415125, 678293, 682389, 698774, 697945, 628261] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a8 : Sq 10 := fun i j ↦
  (((((#[70789, 4421, 17685, 349477, 628069, 693861, 957029, 961125, 698774, 419209] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a9 : Sq 10 := fun i j ↦
  (((((#[279841, 1105, 4421, 87369, 419161, 697753, 763545, 1026713, 961125, 629090] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a10 : Sq 10 := fun i j ↦
  (((((#[69960, 276, 1105, 283986, 366934, 698726, 977318, 1043110, 1026713, 681560] :
                  Array ℕ)[i.val]! >>>
              (2 * j.val)) %
            4 :
          ℕ) :
        ℤ) +
      (-1) :
    ℤ)

private def a11 : Sq 10 := fun i j ↦
  (((((#[155522187, 19174482, 153395857, 304686225, 441267346, 460174490, 611431642,
                    747747034, 613267155, 459908755] :
                  Array ℕ)[i.val]! >>>
              (3 * j.val)) %
            8 :
          ℕ) :
        ℤ) +
      (-2) :
    ℤ)

private def a12 : Sq 10 := fun i j ↦
  (((((#[153658001, 2396810, 19174482, 306521234, 457811602, 594392723, 613299867, 764557019,
                    747747034, 460141778] :
                  Array ℕ)[i.val]! >>>
              (3 * j.val)) %
            8 :
          ℕ) :
        ℤ) +
      (-2) :
    ℤ)

private def a13 : Sq 10 := fun i j ↦
  (((((#[153424978, 299601, 2396810, 172532882, 459879634, 611170002, 747751123, 766658267,
                    764557019, 594388634] :
                  Array ℕ)[i.val]! >>>
              (3 * j.val)) %
            8 :
          ℕ) :
        ℤ) +
      (-2) :
    ℤ)

private def a14 : Sq 10 := fun i j ↦
  (((((#[77882139427, 4582416931, 73318670898, 215607292723, 293201986371, 435205456963,
                    508237730883, 577242485828, 439786751044, 297498063924] :
                  Array ℕ)[i.val]! >>>
              (4 * j.val)) %
            16 :
          ℕ) :
        ℤ) +
      (-3) :
    ℤ)

private def a15 : Sq 10 := fun i j ↦
  (((((#[142306587186, 286401058, 4582416931, 150914409267, 293203031092, 370797724740,
                    512801195332, 585833469252, 577242485828, 362191012675] :
                  Array ℕ)[i.val]! >>>
              (4 * j.val)) %
            16 :
          ℕ) :
        ℤ) +
      (-3) :
    ℤ)

private def a16 : Sq 10 := fun i j ↦
  (((((#[77613638435, 17900066, 286401058, 146871104051, 293203096387, 435491718212,
                    513086411860, 655089882452, 585833469252, 434953798708] :
                  Array ℕ)[i.val]! >>>
              (4 * j.val)) %
            16 :
          ℕ) :
        ℤ) +
      (-3) :
    ℤ)

private def a17 : Sq 10 := fun i j ↦
  (((((#[151452402772, 9163715652, 146619450436, 361939424581, 508524127574, 654856119910,
                    797144741735, 874739435383, 801691432822, 517383546469] :
                  Array ℕ)[i.val]! >>>
              (4 * j.val)) %
            16 :
          ℕ) :
        ℤ) +
      (-5) :
    ℤ)

private def a18 : Sq 10 := fun i j ↦
  (((((#[215624205381, 572732228, 9163715652, 297499120980, 512819095125, 659403798118,
                    805735790454, 948024412279, 874739435383, 650811762278] :
                  Array ℕ)[i.val]! >>>
              (4 * j.val)) %
            16 :
          ℕ) :
        ℤ) +
      (-5) :
    ℤ)

private def a19 : Sq 10 := fun i j ↦
  (((((#[74874337006757, 1137196535941, 36390289150117, 181631119956166, 325738078379238,
                    433561120547047, 506198749389064, 578803058648360, 507299367265544,
                    327939282705639] :
                  Array ℕ)[i.val]! >>>
              (5 * j.val)) %
            32 :
          ℕ) :
        ℤ) +
      (-6) :
    ℤ)

private def powers : Fin 20 → Sq 10 :=
  ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]

private theorem powersOK (i : Fin 20) : comp ^ i.val = powers i := by
  have step : ∀ j : Fin 19, powers j.castSucc * comp = powers j.succ := by decide +kernel
  refine Fin.induction ?_ ?_ i
  · change comp ^ 0 = _; rw [pow_zero]; decide +kernel
  · intro j ih; change comp ^ (j.val + 1) = _; rw [pow_succ]; change comp ^ j.val = _ at ih;
    rw [ih, step]

private def exps : Fin 9 → Fin 20 :=
  ![1, 2, 3, 5, 7, 11, 13, 17, 19]

private def coeffs : Fin 9 → Fin 11 → ℚ :=
  ![![1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1], ![1, -1, 0, -1, 1, -1, 1, -1, 0, -1, 1],
    ![1, -2, 0, 2, -1, -1, -1, 2, 0, -2, 1], ![1, -4, 5, -1, -6, 9, -6, -1, 5, -4, 1],
    ![1, -6, 14, -22, 27, -29, 27, -22, 14, -6, 1],
    ![1, -10, 33, -67, 98, -111, 98, -67, 33, -10, 1],
    ![1, -12, 39, -79, 116, -131, 116, -79, 39, -12, 1],
    ![1, -16, 0, 50, -1, -69, -1, 50, 0, -16, 1],
    ![1, -18, -76, -172, -267, -305, -267, -172, -76, -18, 1]]

private def choice : Fin 9 → Fin 11 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def testCP (k : Fin 9) (j : Fin 11) : Prop :=
  let t : ℚ := j.val + 20;
  pre (Matrix.scalar (Fin 10) t - powers (exps k)) (choice k j) = some (ev (coeffs k) t)

private theorem cp0 : ∀ j : Fin 11, testCP 0 j := by unfold testCP; decide +kernel

private theorem cp1 : ∀ j : Fin 11, testCP 1 j := by unfold testCP; decide +kernel

private theorem cp2 : ∀ j : Fin 11, testCP 2 j := by unfold testCP; decide +kernel

private theorem cp3 : ∀ j : Fin 11, testCP 3 j := by unfold testCP; decide +kernel

private theorem cp4 : ∀ j : Fin 11, testCP 4 j := by unfold testCP; decide +kernel

private theorem cp5 : ∀ j : Fin 11, testCP 5 j := by unfold testCP; decide +kernel

private theorem cp6 : ∀ j : Fin 11, testCP 6 j := by unfold testCP; decide +kernel

private theorem cp7 : ∀ j : Fin 11, testCP 7 j := by unfold testCP; decide +kernel

private theorem cp8 : ∀ j : Fin 11, testCP 8 j := by unfold testCP; decide +kernel

private theorem allCP (k : Fin 9) : (powers (exps k)).charpoly = Polynomial.ofFn 11 (coeffs k) := by
  have c : ∀ j : Fin 11, testCP k j := by
    fin_cases k
    · exact cp0
    · exact cp1
    · exact cp2
    · exact cp3
    · exact cp4
    · exact cp5
    · exact cp6
    · exact cp7
    · exact cp8
  apply
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun j : Fin 11 ↦ (j.val : ℚ) + 20)
  · intro a b e; apply Fin.ext; exact_mod_cast add_right_cancel e
  · intro j; rw [Matrix.eval_charpoly, denseEv]; exact preOK _ _ _ (c j)
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Fintype.card_fin];
    have h : (Polynomial.ofFn 11 (coeffs k)).natDegree ≤ 10 := degBound 10 (coeffs k); omega

private theorem cpId : comp.charpoly = Polynomial.ofFn 11 fc := by
  have e : comp = powers (exps 0) := by decide +kernel
  exact (congrArg Matrix.charpoly e).trans (allCP 0)

private theorem cpP (k : Fin 8) : (comp ^ pr k).charpoly = Polynomial.ofFn 11 (coeffs k.succ) := by
  have h : (exps k.succ).val = pr k :=
    (by
  decide +kernel : ∀ i : Fin 8, (exps i.succ).val = pr i) k
  rw [← h, powersOK, allCP]

private def sChoice : Fin 8 → ℕ :=
  ![0, 3, 3, 3, 3, 3, 0, 1]

private def bChoice : Fin 8 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0]

private def testS (i : Fin 8) : Prop :=
  pre (numSyl 5 4 hc (gc i)) (sChoice i) = some (signed i : ℚ)

private def testB (i : Fin 8) : Prop :=
  pre (numSyl 10 10 fc (coeffs i.succ)) (bChoice i) =
    some ((pr i : ℚ) ^ 10 * (signed i : ℚ) ^ 2)

private theorem s0 : testS 0 := by unfold testS; decide +kernel

private theorem b0 : testB 0 := by unfold testB; decide +kernel

private theorem s1 : testS 1 := by unfold testS; decide +kernel

private theorem b1 : testB 1 := by unfold testB; decide +kernel

private theorem s2 : testS 2 := by unfold testS; decide +kernel

private theorem b2 : testB 2 := by unfold testB; decide +kernel

private theorem s3 : testS 3 := by unfold testS; decide +kernel

private theorem b3 : testB 3 := by unfold testB; decide +kernel

private theorem s4 : testS 4 := by unfold testS; decide +kernel

private theorem b4 : testB 4 := by unfold testB; decide +kernel

private theorem s5 : testS 5 := by unfold testS; decide +kernel

private theorem b5 : testB 5 := by unfold testB; decide +kernel

private theorem s6 : testS 6 := by unfold testS; decide +kernel

private theorem b6 : testB 6 := by unfold testB; decide +kernel

private theorem s7 : testS 7 := by unfold testS; decide +kernel

private theorem b7 : testB 7 := by unfold testB; decide +kernel

private theorem resultS (i : Fin 8) :
    (Polynomial.ofFn 6 hc).resultant (Polynomial.ofFn 5 (gc i)) = (signed i : ℚ) := by
  have test : testS i := by
    fin_cases i
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
    · exact s6
    · exact s7
  rw [degOK 5 hc (by decide),
    degOK 4 (gc i) ((by decide +kernel : ∀ i : Fin 8, gc i (Fin.last 4) ≠ 0) i),
    Polynomial.resultant, sylEq];
  exact preOK _ _ _ test

private theorem resultB (i : Fin 8) :
    (Polynomial.ofFn 11 fc).resultant (comp ^ pr i).charpoly =
      (pr i : ℚ) ^ 10 * (signed i : ℚ) ^ 2 := by
  have test : testB i := by
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
    · exact b7
  rw [cpP, degOK 10 fc (by decide),
    degOK 10 (coeffs i.succ)
      ((by decide +kernel : ∀ i : Fin 8, coeffs i.succ (Fin.last 10) ≠ 0) i),
    Polynomial.resultant, sylEq];
  exact preOK _ _ _ test

private theorem reciprocal : Polynomial.ofFn 11 fc = recip 6 hc := by
  simp [ofFn_eq_sum, recip, fc, hc, Fin.sum_univ_succ, Polynomial.C_ofNat]; ring

private theorem diff (i : Fin 8) :
    (comp ^ pr i).charpoly - Polynomial.ofFn 11 fc = Polynomial.C (pr i : ℚ) * recip 5 (gc i) := by
  rw [cpP];
  fin_cases i <;>
      simp [ofFn_eq_sum, recip, fc, coeffs, pr, gc, Fin.sum_univ_succ, Polynomial.C_ofNat] <;>
    ring

/-- **Eight power resultants of Lehmer’s polynomial via a reciprocal quintic**

Let $f=X^{10}+X^9-X^7-X^6-X^5-X^4-X^3+X+1$, and let $f_p$ be the characteristic polynomial
of the $p$-th power of its companion matrix. Its roots are the $p$-th powers of the roots of $f$.
Set $T=X+X^{-1}$ and $h=T^5+T^4-5T^3-5T^2+4T+3$, so $f=X^5h(T)$. For the eight primes
$2,3,5,7,11,13,17,19$, write $f_p-f=pX^5g_p(T)$. In that order the quartics $g_p$ are
$-T^4+4T^2+T-2$, $-T^4+5T^2-4$, $-T^4+T^3+4T^2-4T$, $-T^4+2T^3+T^2-2T$,
$-T^4+3T^3-2T^2$, $-T^4+3T^3-2T^2$, $-T^4+7T^2-12$, and $-T^4-4T^3-5T^2-2T$.
The signed resultants $\mathrm{Res}(h,g_p)$ are $-1,-1,3,3,-9,-9,3,3$.
One has $\mathrm{Res}(f,f_p)=p^{10}\mathrm{Res}(h,g_p)^2$ and each valuation at $p$ is ten.

Source: Kannan Soundararajan, [Transcendental Number Theory, notes by Ian Petrow](https://math.stanford.edu/~ksound/TransNotes.pdf#page=77),
Stanford Math 249A, Fall 2010, notes dated 19 September 2011, §§19–20, pp. 72–73 and the proof
of Lemma 7 on p. 77. The normalized
quartics and the eight exact resultants are derived here. -/
public theorem eight_power_resultants_of_lehmers_polynomial_via_a_reciprocal_quintic :
    let fc : Fin 11 → ℚ := ![1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    let hc : Fin 6 → ℚ := ![3, 4, -5, -5, 1, 1]
    let pr : Fin 8 → ℕ := ![2, 3, 5, 7, 11, 13, 17, 19]
    let gc : Fin 8 → Fin 5 → ℚ :=
      ![![-2, 1, 4, 0, -1], ![-4, 0, 5, 0, -1], ![0, -4, 4, 1, -1], ![0, -2, 1, 2, -1],
        ![0, 0, -2, 3, -1], ![0, 0, -2, 3, -1], ![-12, 0, 7, 0, -1], ![0, -2, -5, -4, -1]]
    let signed : Fin 8 → ℤ := ![-1, -1, 3, 3, -9, -9, 3, 3]
    let comp : Matrix (Fin 10) (Fin 10) ℚ := fun i j ↦
      if j.val = 9 then -fc (Fin.ofNat 11 i.val) else if i.val = j.val + 1 then 1 else 0
    let recip (n : ℕ) (c : Fin n → ℚ) : Polynomial ℚ :=
      ∑ j : Fin n,
        Polynomial.C (c j) * Polynomial.X ^ (5 - j.val) * (Polynomial.X ^ 2 + 1) ^ j.val
    comp.charpoly = Polynomial.ofFn 11 fc ∧
      Polynomial.ofFn 11 fc = recip 6 hc ∧
        (∀ i : Fin 8,
            (comp ^ pr i).charpoly - Polynomial.ofFn 11 fc =
                Polynomial.C (pr i : ℚ) * recip 5 (gc i) ∧
              (Polynomial.ofFn 6 hc).resultant (Polynomial.ofFn 5 (gc i)) = (signed i : ℚ) ∧
                (Polynomial.ofFn 11 fc).resultant (comp ^ pr i).charpoly =
                    (pr i : ℚ) ^ 10 * (signed i : ℚ) ^ 2 ∧
                  ¬(pr i : ℤ) ∣ (signed i) ^ 2) ∧
          gc 4 = gc 5 := by
  intro fc hc pr gc signed comp recip
  refine ⟨cpId, reciprocal, ?_, by decide +kernel⟩; intro i;
  exact
    ⟨diff i, resultS i, resultB i,
      (by decide +kernel :
          ∀ i : Fin 8, ¬(MetaMathlibExt.pr i : ℤ) ∣ (MetaMathlibExt.signed i) ^ 2)
        i⟩

end MetaMathlibExt
