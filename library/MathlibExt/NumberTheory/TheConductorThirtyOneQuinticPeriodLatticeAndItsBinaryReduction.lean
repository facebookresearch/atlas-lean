/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # The conductor-thirty-one quintic period lattice and its reduction modulo two -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def cosets : Fin 5 → Finset (Fin 31) :=
  ![{ 1, 5, 6, 25, 26, 30 }, { 2, 10, 12, 19, 21, 29 }, { 4, 7, 11, 20, 24, 27 },
    { 8, 9, 14, 17, 22, 23 }, { 3, 13, 15, 16, 18, 28 }]

private def eta {R : Type} [_inst : CommRing R] (z : R) (j : Fin 5) : R :=
  ∑ k ∈ cosets j, z ^ k.val

private def m : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-4, 1, 2, 0, 0; -5, 0, 2, 1, 2; -4, 2, 0, 1, 1; -6, 1, 1, 2, 2; -6, 2, 1, 2, 1]

private def pwr : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 1, -4, 3, -30;
    -1, 0, -5, -6, -52;
    -1, 0, -4, -6, -41;
    -1, 0, -6, -9, -64;
    -1, 0, -6, -8, -62]

private noncomputable def Z : AdjoinRoot (Polynomial.cyclotomic 31 ℤ) :=
  AdjoinRoot.root _

private def f {R : Type} [_inst : CommRing R] (x : R) : R :=
  x ^ 5 + x ^ 4 - 12 * x ^ 3 - 21 * x ^ 2 + x + 5

private noncomputable def fb : Polynomial (ZMod 2) :=
  Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1

private theorem powWrap {R : Type} [CommRing R] (z : R) {q : ℕ} [NeZero q] (hz : z ^ q = 1)
    (a b : Fin q) : z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [Fin.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) q, pow_add, pow_mul, hz, one_pow, mul_one]

private theorem cycleMul {R : Type} [CommRing R] {q : ℕ} [NeZero q] (z : R) (hz : z ^ q = 1)
    (a b : Fin q → R) :
    (∑ i : Fin q, a i * z ^ i.val) * (∑ i : Fin q, b i * z ^ i.val) =
      ∑ k : Fin q, (∑ i : Fin q, a i * b (k - i)) * z ^ k.val := by
  rw [Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k i ↦ a i * b (k - i) * z ^ k.val)]; apply sum_congr rfl;
  intro i _; apply Fintype.sum_equiv (Equiv.addLeft i); intro j;
  change a i * z ^ i.val * (b j * z ^ j.val) = a i * b (i + j - i) * z ^ (i + j).val;
  rw [add_sub_cancel_left, powWrap z hz]; ring

private abbrev A :=
  AdjoinRoot (Polynomial.cyclotomic 31 ℤ)

private instance p31 : Fact (Nat.Prime 31) :=
  ⟨by decide⟩

private def ind (j : Fin 5) (k : Fin 31) : ℤ :=
  if k ∈ cosets j then 1 else 0

private theorem actualCosets :
    cosets 0 = ((univ.erase (0 : Fin 31)).image (fun i ↦ i ^ 5)) ∧
      ∀ j : Fin 5, cosets j = (cosets 0).image (fun i ↦ 2 ^ j.val * i) :=
  by decide +kernel

private theorem zeval : Z ^ 31 = 1 ∧ (∑ k : Fin 31, Z ^ k.val) = 0 := by
  let f := Polynomial.cyclotomic 31 ℤ; have hz := AdjoinRoot.mk_self (f := f);
  change AdjoinRoot.mk f (Polynomial.cyclotomic 31 ℤ) = 0 at hz;
  rw [Polynomial.cyclotomic_prime, map_sum] at hz; simp only [map_pow, AdjoinRoot.mk_X] at hz
  have eq : (∑ i : Fin 31, Z ^ i.val) = ∑ i ∈ range 31, Z ^ i :=
    Fin.sum_univ_eq_sum_range (fun n ↦ Z ^ n) 31
  change (∑ i ∈ range 31, Z ^ i) = 0 at hz; have r := geom_sum_mul Z 31;
  rw [hz, zero_mul] at r; exact ⟨by linear_combination -r, eq.trans hz⟩

private noncomputable def vecEval (z : A) (v : Fin 31 → ℤ) : A :=
  ∑ k : Fin 31, (v k : A) * z ^ k.val

private theorem indEval (z : A) (j : Fin 5) : vecEval z (ind j) = eta z j := by
  classical unfold vecEval ind eta; simp [ite_mul, Finset.sum_ite_mem]

private def multC (u v : Fin 31 → ℤ) (k : Fin 31) :=
  ∑ i : Fin 31, u i * v (k - i)

private theorem pushMul (u v : Fin 31 → ℤ) :
    vecEval Z u * vecEval Z v = vecEval Z (multC u v) := by
  unfold vecEval multC
  rw [cycleMul Z zeval.1]; push_cast; rfl

private theorem normVec (u v : Fin 31 → ℤ) (h : ∀ k, u k = v k + (u 0 - v 0)) :
    vecEval Z u = vecEval Z v := by
  unfold vecEval;
  have t : ∀ k : Fin 31, (u k : A) = (v k : A) + ((u 0 - v 0 : ℤ) : A) := fun k ↦ by
    rw [← Int.cast_add]; exact congrArg (fun t : ℤ ↦ (t : A)) (h k)
  simp_rw [t, add_mul];
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, zeval.2, mul_zero, add_zero]

private def coeffs : Fin 5 → Fin 5 → Fin 5 → ℤ :=
  ![![![-4, -5, -4, -6, -6], ![1, 0, 2, 1, 2], ![2, 2, 0, 1, 1], ![0, 1, 1, 2, 2],
      ![0, 2, 1, 2, 1]],
    ![![1, 0, 2, 1, 2], ![-6, -4, -5, -4, -6], ![2, 1, 0, 2, 1], ![1, 2, 2, 0, 1],
      ![2, 0, 1, 1, 2]],
    ![![2, 2, 0, 1, 1], ![2, 1, 0, 2, 1], ![-6, -6, -4, -5, -4], ![1, 2, 1, 0, 2],
      ![1, 1, 2, 2, 0]],
    ![![0, 1, 1, 2, 2], ![1, 2, 2, 0, 1], ![1, 2, 1, 0, 2], ![-4, -6, -6, -4, -5],
      ![2, 1, 2, 1, 0]],
    ![![0, 2, 1, 2, 1], ![2, 0, 1, 1, 2], ![1, 1, 2, 2, 0], ![2, 1, 2, 1, 0],
      ![-5, -4, -6, -6, -4]]]

private def flat (a : Fin 5 → ℤ) (k : Fin 31) :=
  ∑ i : Fin 5, a i * ind i k

private noncomputable def liftV (a : Fin 5 → ℤ) : A :=
  ∑ i : Fin 5, (a i : A) * eta Z i

private theorem liftEq (a : Fin 5 → ℤ) : vecEval Z (flat a) = liftV a := by
  unfold vecEval flat liftV; simp only [Int.cast_sum, Int.cast_mul]; simp_rw [Finset.sum_mul];
  rw [Finset.sum_comm]; apply sum_congr rfl; intro i _;
  rw [← indEval, vecEval, Finset.mul_sum]; apply sum_congr rfl; intro k _; ring

private theorem factors (i j : Fin 5) : eta Z i * eta Z j = liftV (coeffs i j) := by
  rw [← indEval, ← indEval, pushMul, ← liftEq]; apply normVec;
  exact
    (by decide +kernel :
        ∀ i j k,
          multC (ind i) (ind j) k =
            flat (coeffs i j) k + (multC (ind i) (ind j) 0 - flat (coeffs i j) 0))
      i j

private theorem oneV : liftV (fun _ ↦ -1) = 1 := by
  rw [← liftEq]
  let e : Fin 31 → ℤ := fun k ↦ if k = 0 then 1 else 0;
  have eq : vecEval Z (flat (fun _ ↦ -1)) = vecEval Z e := normVec _ _ (by
  decide +kernel)
  rw [eq]; simp [vecEval, e, ite_mul]

private def times (a b : Fin 5 → ℤ) (k : Fin 5) : ℤ :=
  ∑ i : Fin 5, ∑ j : Fin 5, a i * b j * coeffs i j k

private theorem timesEval (a b : Fin 5 → ℤ) : liftV a * liftV b = liftV (times a b) := by
  unfold liftV; rw [Finset.sum_mul_sum];
  calc
    _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ((a i : A) * b j * coeffs i j k) * eta Z k := by
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      rw [show
          (a i : A) * eta Z i * ((b j : A) * eta Z j) =
            ((a i : A) * b j) * (eta Z i * eta Z j)
          by ring,
        factors, liftV, Finset.mul_sum];
      apply sum_congr rfl; intro k _; ring
    _ = _ := by
      unfold times; simp only [Int.cast_sum, Int.cast_mul]
      simp_rw [Finset.sum_mul];
      simp_rw [Finset.sum_comm (f := fun j k ↦ _ * (coeffs _ j k : A) * eta Z k)];
      rw [Finset.sum_comm]

private def e0 (j : Fin 5) (k : Fin 5) : ℤ :=
  if k = j then 1 else 0

private theorem eEta (j : Fin 5) : liftV (e0 j) = eta Z j := by simp [liftV, e0, ite_mul]

private theorem col (j : Fin 5) : eta Z 0 * eta Z j = ∑ i : Fin 5, (m i j : A) * eta Z i := by
  rw [factors]; change liftV (coeffs 0 j) = liftV (fun i ↦ m i j); congr 1;
  exact (by decide +kernel : ∀ k : Fin 5, coeffs 0 k = fun i ↦ m i k) j

private def powers (n : ℕ) :=
  Nat.rec (motive := fun _ ↦ Fin 5 → ℤ) (fun _ ↦ -1) (fun _ v ↦ times v (e0 0)) n

private theorem powE (n : ℕ) : liftV (powers n) = (eta Z 0) ^ n := by
  induction n with
  | zero => exact oneV.trans (pow_zero _).symm
  | succ n ih =>
    change liftV (times (powers n) (e0 0)) = _
    rw [← timesEval, ih, eEta, pow_succ]

private theorem powerCols (j : Fin 5) :
    (eta Z 0) ^ j.val = ∑ i : Fin 5, (pwr i j : A) * eta Z i := by
  rw [← powE]
  change liftV (powers j.val) = liftV (fun i ↦ pwr i j); congr 1;
  exact (by decide +kernel : ∀ k : Fin 5, powers k.val = fun i ↦ pwr i k) j

private theorem smith :
    ∃ L R : Matrix (Fin 5) (Fin 5) ℤ,
      IsUnit L ∧ IsUnit R ∧ L * pwr * R = Matrix.diagonal ![1, 1, 1, 1, 5] := by
  let L : Matrix (Fin 5) (Fin 5) ℤ :=
    !![-1, 0, 0, 0, 0; 1, -1, 0, 0, 0; 0, -1, 1, 0, 0; 0, 0, 0, -1, 1; 0, -2, 1, -2, 3]
  let R : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, 1, -5, -6, 15; 0, 1, -1, -9, 7; 0, 0, 1, 0, -11; 0, 0, 0, 1, -2; 0, 0, 0, 0, 1]
  refine
    ⟨L, R, L.isUnit_iff_isUnit_det.mpr ?_, R.isUnit_iff_isUnit_det.mpr ?_, by decide +kernel⟩
  · rw [show L.det = -1 by decide +kernel]; exact isUnit_one.neg
  · rw [show R.det = 1 by decide +kernel]; exact isUnit_one

private noncomputable def pp (c : Fin 30 → ℤ) : Polynomial ℤ :=
  ∑ i : Fin 30, Polynomial.C (c i) * Polynomial.X ^ i.val

private theorem short (c : Fin 30 → ℤ)
    (h : AdjoinRoot.mk (Polynomial.cyclotomic 31 ℤ) (pp c) = 0) : c = 0 := by
  have d : (pp c).degree < (Polynomial.cyclotomic 31 ℤ).degree := by
    rw [Polynomial.degree_cyclotomic]; change _ < (30 : WithBot ℕ);
    exact Polynomial.degree_sum_fin_lt c
  have z : pp c = 0 := by
    by_contra hne
    exact AdjoinRoot.mk_ne_zero_of_degree_lt (Polynomial.cyclotomic.monic _ _) hne d h
  funext i; have eq := congrArg (fun f : Polynomial ℤ ↦ f.coeff i.val) z;
  change c i = 0
  simpa [pp, Fin.val_eq_val] using eq

private theorem flatZero (a : Fin 5 → ℤ) (h : liftV a = 0) : a = 0 := by
  let u := flat a; let v : Fin 31 → ℤ := fun k ↦ u k - u 30
  have eq : vecEval Z u = vecEval Z v := normVec _ _ (fun k ↦ by unfold v; ring)
  have e :
    vecEval Z v = AdjoinRoot.mk (Polynomial.cyclotomic 31 ℤ) (pp (fun i ↦ v i.castSucc)) := by
    unfold vecEval; rw [Fin.sum_univ_castSucc];
    simp only [pp, map_sum, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C];
    have z : v (Fin.last 30) = 0 := by change u 30 - u 30 = 0; ring
    rw [z, Int.cast_zero, zero_mul, add_zero]; apply sum_congr rfl; intro k _;
    change (v k.castSucc : A) * _ = AdjoinRoot.of _ (v k.castSucc) * _;
    have m : AdjoinRoot.of (Polynomial.cyclotomic 31 ℤ) (v k.castSucc) = (v k.castSucc : A) := by
      simpa only [Int.cast_id] using
        (map_intCast (AdjoinRoot.of (Polynomial.cyclotomic 31 ℤ)) (v k.castSucc))
    rw [m]; rfl
  have cert :=
    short (fun i ↦ v i.castSucc) (e.symm.trans (eq.symm.trans ((liftEq a).trans h)))
  have z (i : Fin 30) : flat a i.castSucc - flat a 30 = 0 := congrFun cert i
  have a0 := z 0; have a1 := z 2; have a2 := z 4; have a3 := z 8; have a4 := z 3
  simp [flat, ind, cosets, Fin.sum_univ_succ] at a0 a1 a2 a3 a4; funext i;
  fin_cases i <;> simp_all

private theorem indep : LinearIndependent ℤ (eta Z) := by
  rw [Fintype.linearIndependent_iff]; intro a h i;
  have z : liftV a = 0 := by simpa [liftV, zsmul_eq_mul] using h
  exact congrFun (flatZero a z) i

private def zeroV : Fin 5 → ℤ := fun _ ↦ 0

private def unitV : Fin 5 → ℤ := fun _ ↦ -1

private def elementary (n k : ℕ) : Fin 5 → ℤ :=
  Nat.rec (motive := fun _ ↦ ℕ → Fin 5 → ℤ) (fun l ↦ if l = 0 then unitV else zeroV)
    (fun i prev l ↦
      (if l = 0 then zeroV else prev (l - 1)) - times (prev l) (e0 (Fin.ofNat 5 i)))
    n k

private theorem diffV (a b : Fin 5 → ℤ) : liftV (a - b) = liftV a - liftV b := by
  simp [liftV, sub_mul, Finset.sum_sub_distrib]

private theorem E (n k : ℕ) :
    liftV (elementary n k) =
      ((∏ i ∈ range n, (Polynomial.X - Polynomial.C (eta Z (Fin.ofNat 5 i)))) :
            Polynomial A).coeff
        k := by
  induction n generalizing k with
  | zero =>
    by_cases h : k = 0
    · subst k; exact oneV.trans (by simp)
    · simp [elementary, h, zeroV, liftV, Polynomial.coeff_one]
  | succ n
    ih =>
    rw [Finset.prod_range_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C];
    change
      liftV
          ((if k = 0 then zeroV else elementary n (k - 1)) -
            times (elementary n k) (e0 (Fin.ofNat 5 n))) =
        _
    rw [diffV, ← timesEval, eEta, ih];
    cases k with
    | zero => simp [zeroV, liftV]
    | succ k => simp [ih]

private theorem prodPoly :
    (∏ i : Fin 5, (Polynomial.X - Polynomial.C (eta Z i))) =
      f (Polynomial.X : Polynomial A) := by
  rw [←
    show
      (∏ i ∈ range 5, (Polynomial.X - Polynomial.C (eta Z (Fin.ofNat 5 i)))) =
        ∏ i : Fin 5, (Polynomial.X - Polynomial.C (eta Z i))
      from
      (Fin.prod_univ_eq_prod_range
          (fun k ↦ Polynomial.X - Polynomial.C (eta Z (Fin.ofNat 5 k))) 5).symm]
  ext k; rw [← E]; by_cases h : k < 6
  · interval_cases k
    · rw [show elementary 5 0 = fun _ ↦ -5 by decide +kernel]; have z := oneV;
      unfold liftV at *;
      simp [f, Fin.sum_univ_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X] at *;
      linear_combination 5 * z
    · rw [show elementary 5 1 = fun _ ↦ -1 by decide +kernel]; have z := oneV;
      unfold liftV at *;
      simp [f, Fin.sum_univ_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X] at *;
      linear_combination 1 * z
    · rw [show elementary 5 2 = fun _ ↦ 21 by decide +kernel]; have z := oneV;
      unfold liftV at *;
      simp [f, Fin.sum_univ_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X] at *;
      linear_combination -21 * z
    · rw [show elementary 5 3 = fun _ ↦ 12 by decide +kernel]; have z := oneV;
      unfold liftV at *;
      simp [f, Fin.sum_univ_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X] at *;
      linear_combination -12 * z
    · rw [show elementary 5 4 = fun _ ↦ -1 by decide +kernel]; have z := oneV;
      unfold liftV at *;
      simp [f, Fin.sum_univ_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X] at *;
      linear_combination 1 * z
    · rw [show elementary 5 5 = fun _ ↦ -1 by decide +kernel]; have z := oneV;
      unfold liftV at *;
      simp [f, Fin.sum_univ_succ, Polynomial.coeff_X_pow, Polynomial.coeff_X] at *;
      linear_combination 1 * z
  · have d :
      (∏ i ∈ range 5, (Polynomial.X - Polynomial.C (eta Z (Fin.ofNat 5 i)))).natDegree ≤ 5 :=
      le_trans (Polynomial.natDegree_prod_le _ _) (by simp [Polynomial.natDegree_X_le])
    rw [E, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt d (by omega))];
    simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_X, show k ≠ 0 by omega,
      show 1 ≠ k by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega,
      show k ≠ 5 by omega]

open Polynomial in
private theorem fbDeg : fb.natDegree = 5 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold fb; repeat' apply Polynomial.natDegree_add_le_of_degree_le <;> norm_num
  · norm_num [fb, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

private theorem irreducibleF : Irreducible fb := by
  open
    Polynomial in
    rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
        (fbDeg ▸ (by decide : 0 < 5)),
      fbDeg, Nat.card_zmod];
    have twoE : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
    constructor
    · refine
        ⟨Polynomial.X ^ 27 + Polynomial.X ^ 26 + Polynomial.X ^ 25 + Polynomial.X ^ 22 +
                                  Polynomial.X ^ 21 +
                                Polynomial.X ^ 19 +
                              Polynomial.X ^ 18 +
                            Polynomial.X ^ 17 +
                          Polynomial.X ^ 16 +
                        Polynomial.X ^ 15 +
                      Polynomial.X ^ 13 +
                    Polynomial.X ^ 9 +
                  Polynomial.X ^ 6 +
                Polynomial.X ^ 4 +
              Polynomial.X ^ 2 +
            Polynomial.X,
          ?_⟩;
      change Polynomial.X ^ 32 - Polynomial.X = _; unfold fb;
      linear_combination
        (-Polynomial.X ^ 31 - Polynomial.X ^ 30 - Polynomial.X ^ 29 - Polynomial.X ^ 28 -
                                                              2 * Polynomial.X ^ 27 -
                                                            2 * Polynomial.X ^ 26 -
                                                          Polynomial.X ^ 25 -
                                                        Polynomial.X ^ 24 -
                                                      2 * Polynomial.X ^ 23 -
                                                    2 * Polynomial.X ^ 22 -
                                                  2 * Polynomial.X ^ 21 -
                                                2 * Polynomial.X ^ 20 -
                                              2 * Polynomial.X ^ 19 -
                                            2 * Polynomial.X ^ 18 -
                                          2 * Polynomial.X ^ 17 -
                                        Polynomial.X ^ 16 -
                                      Polynomial.X ^ 15 -
                                    Polynomial.X ^ 14 -
                                  Polynomial.X ^ 13 -
                                Polynomial.X ^ 11 -
                              Polynomial.X ^ 10 -
                            Polynomial.X ^ 9 -
                          Polynomial.X ^ 8 -
                        Polynomial.X ^ 7 -
                      2 * Polynomial.X ^ 6 -
                    Polynomial.X ^ 5 -
                  Polynomial.X ^ 4 -
                Polynomial.X ^ 3 -
              Polynomial.X ^ 2 -
            Polynomial.X) *
          twoE
    · intro m hd hn;
      have eq : m = 1 := ((Nat.dvd_prime (by
      decide : Nat.Prime 5)).mp hd).resolve_right hn
      subst m; norm_num; refine ⟨1, Polynomial.X ^ 3 + 1, ?_⟩; unfold fb;
      linear_combination (Polynomial.X ^ 5 + Polynomial.X ^ 2) * twoE

private instance fbIrred : Fact (Irreducible fb) :=
  ⟨irreducibleF⟩

private abbrev E32 :=
  AdjoinRoot fb

private noncomputable def xi : E32 :=
  AdjoinRoot.root fb

private theorem rootE : xi ^ 5 + xi ^ 4 + xi ^ 2 + xi + 1 = 0 := by
  have z := AdjoinRoot.mk_self (f := fb);
  change
    (AdjoinRoot.mk fb)
        (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1) =
      0 at z;
  simpa [xi, AdjoinRoot.mk_X] using z

private theorem twoE : (2 : E32) = 0 := by
  have h := congrArg (AdjoinRoot.of fb) (by
  decide : (2 : ZMod 2) = 0)
  simpa only [map_ofNat, map_zero] using h

private theorem ord31 : xi ^ 31 = 1 := by
  linear_combination
    (xi ^ 26 + xi ^ 25 + xi ^ 24 + xi ^ 21 + xi ^ 20 + xi ^ 18 + xi ^ 17 + xi ^ 16 + xi ^ 15 +
                      xi ^ 14 +
                    xi ^ 12 +
                  xi ^ 8 +
                xi ^ 5 +
              xi ^ 3 +
            xi +
          1) *
        rootE +
      (-xi ^ 30 - xi ^ 29 - xi ^ 28 - xi ^ 27 - 2 * xi ^ 26 - 2 * xi ^ 25 - xi ^ 24 -
                                                      xi ^ 23 -
                                                    2 * xi ^ 22 -
                                                  2 * xi ^ 21 -
                                                2 * xi ^ 20 -
                                              2 * xi ^ 19 -
                                            2 * xi ^ 18 -
                                          2 * xi ^ 17 -
                                        2 * xi ^ 16 -
                                      xi ^ 15 -
                                    xi ^ 14 -
                                  xi ^ 13 -
                                xi ^ 12 -
                              xi ^ 10 -
                            xi ^ 9 -
                          xi ^ 8 -
                        xi ^ 7 -
                      xi ^ 6 -
                    2 * xi ^ 5 -
                  xi ^ 4 -
                xi ^ 3 -
              xi ^ 2 -
            xi -
          1) *
        twoE

private theorem xiNe : xi ≠ 1 := by
  intro h; have e := rootE; rw [h] at e; norm_num at e;
  have k : (5 : E32) = 1 := by linear_combination 2 * twoE
  rw [k] at e; exact one_ne_zero e

private noncomputable def red : A →+* E32 :=
  AdjoinRoot.lift (Int.castRingHom E32) xi
    (by
      rw [Polynomial.cyclotomic_prime]
      change (Polynomial.eval₂RingHom (Int.castRingHom E32) xi) _ = 0; rw [map_sum];
      simp only [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X];
      have h := geom_sum_mul xi 31; rw [ord31, sub_self] at h;
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr xiNe))

private theorem redZ : red Z = xi :=
  AdjoinRoot.lift_root _

private theorem redEta (j : Fin 5) : red (eta Z j) = eta xi j := by simp [eta, map_sum, redZ]

private def basisC : Fin 5 → Fin 5 → ZMod 2 :=
  ![![0, 0, 1, 0, 0], ![0, 0, 0, 0, 1], ![0, 1, 0, 1, 0], ![1, 0, 1, 1, 1], ![0, 1, 0, 0, 0]]

private theorem coord (j : Fin 5) :
    eta xi j = ∑ i : Fin 5, algebraMap (ZMod 2) E32 (basisC j i) * xi ^ i.val := by
  fin_cases j
  · norm_num [eta, cosets, basisC, Fin.sum_univ_succ];
    linear_combination
      (xi ^ 25 + xi ^ 24 + xi ^ 23 + xi ^ 21 + xi ^ 20 + xi ^ 19 + xi ^ 18 + xi ^ 17 +
                        xi ^ 15 +
                      xi ^ 11 +
                    xi ^ 8 +
                  xi ^ 6 +
                xi ^ 4 +
              xi ^ 3 +
            xi) *
          rootE +
        (-xi ^ 29 - xi ^ 28 - xi ^ 27 - xi ^ 26 - 2 * xi ^ 25 - 2 * xi ^ 24 - 2 * xi ^ 23 -
                                                  2 * xi ^ 22 -
                                                2 * xi ^ 21 -
                                              2 * xi ^ 20 -
                                            2 * xi ^ 19 -
                                          xi ^ 18 -
                                        xi ^ 17 -
                                      xi ^ 16 -
                                    xi ^ 15 -
                                  xi ^ 13 -
                                xi ^ 12 -
                              xi ^ 11 -
                            xi ^ 10 -
                          xi ^ 9 -
                        2 * xi ^ 8 -
                      xi ^ 7 -
                    xi ^ 6 -
                  xi ^ 5 -
                xi ^ 4 -
              xi ^ 3 -
            xi ^ 2) *
          twoE
  · norm_num [eta, cosets, basisC, Fin.sum_univ_succ];
    linear_combination
      (xi ^ 24 + xi ^ 23 + xi ^ 22 + xi ^ 19 + xi ^ 18 + xi ^ 14 + xi ^ 11 + xi ^ 9 + xi ^ 4 +
              xi ^ 3 +
            xi ^ 2) *
          rootE +
        (-xi ^ 28 - xi ^ 27 - xi ^ 26 - xi ^ 25 - 2 * xi ^ 24 - 2 * xi ^ 23 - xi ^ 22 -
                                        xi ^ 20 -
                                      xi ^ 19 -
                                    xi ^ 18 -
                                  xi ^ 16 -
                                xi ^ 15 -
                              xi ^ 14 -
                            xi ^ 13 -
                          xi ^ 11 -
                        xi ^ 9 -
                      xi ^ 8 -
                    xi ^ 7 -
                  xi ^ 6 -
                xi ^ 5 -
              2 * xi ^ 4 -
            xi ^ 3) *
          twoE
  · norm_num [eta, cosets, basisC, Fin.sum_univ_succ];
    linear_combination
      (xi ^ 22 + xi ^ 21 + xi ^ 20 + xi ^ 19 + xi ^ 18 + xi ^ 16 + xi ^ 15 + xi ^ 14 +
                          xi ^ 13 +
                        xi ^ 12 +
                      xi ^ 10 +
                    xi ^ 5 +
                  xi ^ 4 +
                xi ^ 3 +
              xi ^ 2 +
            xi) *
          rootE +
        (-xi ^ 26 - xi ^ 25 - xi ^ 24 - 2 * xi ^ 23 - 2 * xi ^ 22 - 2 * xi ^ 21 -
                                                2 * xi ^ 20 -
                                              2 * xi ^ 19 -
                                            2 * xi ^ 18 -
                                          2 * xi ^ 17 -
                                        2 * xi ^ 16 -
                                      2 * xi ^ 15 -
                                    2 * xi ^ 14 -
                                  xi ^ 13 -
                                xi ^ 12 -
                              xi ^ 10 -
                            xi ^ 9 -
                          xi ^ 8 -
                        xi ^ 7 -
                      2 * xi ^ 6 -
                    2 * xi ^ 5 -
                  xi ^ 4 -
                2 * xi ^ 3 -
              xi ^ 2 -
            xi) *
          twoE
  · norm_num [eta, cosets, basisC, Fin.sum_univ_succ];
    linear_combination
      (xi ^ 18 + xi ^ 15 + xi ^ 13 + xi ^ 12 + xi ^ 9 + xi ^ 8 + xi ^ 6 + xi ^ 5 + xi ^ 3 +
                xi ^ 2 +
              xi +
            1) *
          rootE +
        (-xi ^ 20 - xi ^ 19 - xi ^ 18 - xi ^ 17 - xi ^ 16 - xi ^ 15 - xi ^ 14 - 2 * xi ^ 13 -
                                    xi ^ 12 -
                                  xi ^ 11 -
                                2 * xi ^ 10 -
                              xi ^ 9 -
                            xi ^ 8 -
                          2 * xi ^ 7 -
                        2 * xi ^ 6 -
                      2 * xi ^ 5 -
                    2 * xi ^ 4 -
                  2 * xi ^ 3 -
                2 * xi ^ 2 -
              xi -
            1) *
          twoE
  · norm_num [eta, cosets, basisC, Fin.sum_univ_succ];
    linear_combination
      (xi ^ 23 + xi ^ 22 + xi ^ 21 + xi ^ 18 + xi ^ 17 + xi ^ 15 + xi ^ 14 + xi ^ 11 +
                    xi ^ 9 +
                  xi ^ 8 +
                xi ^ 3 +
              xi ^ 2 +
            xi) *
          rootE +
        (-xi ^ 27 - xi ^ 26 - xi ^ 25 - xi ^ 24 - 2 * xi ^ 23 - 2 * xi ^ 22 - xi ^ 21 -
                                                  xi ^ 20 -
                                                2 * xi ^ 19 -
                                              xi ^ 18 -
                                            xi ^ 17 -
                                          xi ^ 16 -
                                        xi ^ 15 -
                                      xi ^ 14 -
                                    xi ^ 13 -
                                  xi ^ 12 -
                                xi ^ 11 -
                              xi ^ 10 -
                            xi ^ 9 -
                          xi ^ 8 -
                        xi ^ 7 -
                      xi ^ 6 -
                    xi ^ 5 -
                  xi ^ 4 -
                xi ^ 3 -
              xi ^ 2 -
            xi) *
          twoE

private theorem rot (j : Fin 5) : (red (eta Z j)) ^ 2 = red (eta Z (j + 1)) := by
  simp_rw [redEta, coord]; fin_cases j
  · norm_num [basisC, Fin.sum_univ_succ]; ring
  · norm_num [basisC, Fin.sum_univ_succ];
    linear_combination
      (xi ^ 3 + xi ^ 2 + xi) * rootE +
        (-xi ^ 7 - xi ^ 6 - xi ^ 5 - xi ^ 4 - 2 * xi ^ 3 - xi ^ 2 - xi) * twoE
  · norm_num [basisC, Fin.sum_univ_succ];
    linear_combination (xi + 1) * rootE + (-xi ^ 5 - xi ^ 3 - xi ^ 2 - xi - 1) * twoE
  · norm_num [basisC, Fin.sum_univ_succ];
    linear_combination (xi ^ 3 + xi ^ 2 + 1) * rootE + (xi ^ 6 - xi) * twoE
  · norm_num [basisC, Fin.sum_univ_succ]

private theorem modIndep : LinearIndependent (ZMod 2) (fun j ↦ red (eta Z j)) := by
  rw [Fintype.linearIndependent_iff]; intro a h j;
  let b : Fin 5 → ZMod 2 := fun i ↦ ∑ k : Fin 5, a k * basisC k i
  let p : Polynomial (ZMod 2) := ∑ i : Fin 5, Polynomial.C (b i) * Polynomial.X ^ i.val
  have hz : AdjoinRoot.mk fb p = 0 := by
    rw [← h]
    simp_rw [redEta, coord, Algebra.smul_def, Finset.mul_sum]; rw [Finset.sum_comm]; unfold p;
    rw [map_sum]; apply sum_congr rfl; intro i _;
    simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X];
    change (algebraMap (ZMod 2) E32) (b i) * xi ^ i.val = _; unfold b;
    rw [map_sum, Finset.sum_mul]; apply sum_congr rfl; intro k _; rw [map_mul]; ring
  have m : fb.Monic := by
    change fb.leadingCoeff = 1
    rw [← Polynomial.coeff_natDegree, fbDeg];
    norm_num [fb, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have p0 : p = 0 := by
    by_contra ne; apply (AdjoinRoot.mk_ne_zero_of_degree_lt m ne _ hz)
    rw [Polynomial.degree_eq_natDegree m.ne_zero, fbDeg]; exact Polynomial.degree_sum_fin_lt b
  have bb : ∀ i, b i = 0 := by
    intro i
    have e := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff i.val) p0;
    simpa [p, Fin.val_eq_val] using e
  exact
    (by decide +kernel :
        ∀ a : Fin 5 → ZMod 2,
          (∀ i : Fin 5, (∑ k : Fin 5, a k * basisC k i) = 0) → ∀ j : Fin 5, a j = 0)
      a bb j

private theorem normal : ∃ b : Module.Basis (Fin 5) (ZMod 2) E32, ∀ j, b j = red (eta Z j) := by
  have dim : Module.finrank (ZMod 2) E32 = 5 :=
    (AdjoinRoot.powerBasis irreducibleF.ne_zero).finrank.trans
      ((AdjoinRoot.powerBasis_dim _).trans fbDeg)
  have span := modIndep.span_eq_top_of_card_eq_finrank (by
  rw [dim]; decide)
  exact ⟨Module.Basis.mk modIndep span.ge, fun _ ↦ by simp⟩

private theorem sizeE : Nat.card E32 = 32 := by
  obtain ⟨b, _⟩ := normal
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; decide

/-- **The conductor-thirty-one quintic period lattice and its reduction modulo two**

For a primitive complex 31st root $z$, let $H=\{1,5,6,25,26,30\}$ be the nonzero fifth powers
modulo 31, and put $\eta_j=\sum_{k\in 2^jH}z^k$ for $0\le j<5$. The five periods are linearly
independent over $\mathbb Z$ and sum to $-1$. In their ordered basis, multiplication by $\eta_0$
acts on coordinate vectors from the left by
$\begin{pmatrix}-4&1&2&0&0\\-5&0&2&1&2\\-4&2&0&1&1\\-6&1&1&2&2\\-6&2&1&2&1\end{pmatrix}$.
Their polynomial is $\prod_j(X-\eta_j)=X^5+X^4-12X^3-21X^2+X+5$. The lattice of the
first five powers $1,\eta_0,\ldots,\eta_0^4$ has Smith invariants $1,1,1,1,5$ in the
period basis and hence index five. Modulo two the polynomial becomes the irreducible
$X^5+X^4+X^2+X+1$. In the field of 32 elements it defines, the periods reduce to a
basis cyclically permuted by squaring. No maximal-order identification is needed.

Source: H. W. Lenstra Jr., [Algorithms for finite fields](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1990c/art.pdf#page=4),
§2, p. 79, the construction using power cosets. The matrix, lattice index and basis
modulo two are derived here. -/
public theorem the_conductor_thirty_one_quintic_period_lattice_and_its_reduction_modulo_two :
    let cosets : Fin 5 → Finset (Fin 31) :=
      ![{ 1, 5, 6, 25, 26, 30 }, { 2, 10, 12, 19, 21, 29 }, { 4, 7, 11, 20, 24, 27 },
        { 8, 9, 14, 17, 22, 23 }, { 3, 13, 15, 16, 18, 28 }]
    let eta {R : Type} [_inst : CommRing R] (z : R) (j : Fin 5) : R :=
      ∑ k ∈ cosets j, z ^ k.val
    let m : Matrix (Fin 5) (Fin 5) ℤ :=
      !![-4, 1, 2, 0, 0; -5, 0, 2, 1, 2; -4, 2, 0, 1, 1; -6, 1, 1, 2, 2; -6, 2, 1, 2, 1]
    let pwr : Matrix (Fin 5) (Fin 5) ℤ :=
      !![-1, 1, -4, 3, -30;
        -1, 0, -5, -6, -52;
        -1, 0, -4, -6, -41;
        -1, 0, -6, -9, -64;
        -1, 0, -6, -8, -62]
    let Z : AdjoinRoot (Polynomial.cyclotomic 31 ℤ) := AdjoinRoot.root _
    let f {R : Type} [_inst : CommRing R] (x : R) : R :=
      x ^ 5 + x ^ 4 - 12 * x ^ 3 - 21 * x ^ 2 + x + 5
    let fb : Polynomial (ZMod 2) :=
      Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1
    (cosets 0 = ((univ.erase (0 : Fin 31)).image (fun i ↦ i ^ 5)) ∧
        ∀ j : Fin 5, cosets j = (cosets 0).image (fun i ↦ 2 ^ j.val * i)) ∧
      LinearIndependent ℤ (eta Z) ∧
        (1 = -(∑ i : Fin 5, eta Z i)) ∧
          (∀ j : Fin 5,
              eta Z 0 * eta Z j =
                ∑ i : Fin 5, (m i j : AdjoinRoot (Polynomial.cyclotomic 31 ℤ)) * eta Z i) ∧
            (∀ j : Fin 5,
                (eta Z 0) ^ j.val =
                  ∑ i : Fin 5,
                    (pwr i j : AdjoinRoot (Polynomial.cyclotomic 31 ℤ)) * eta Z i) ∧
              (∃ L R : Matrix (Fin 5) (Fin 5) ℤ,
                  IsUnit L ∧ IsUnit R ∧ L * pwr * R = Matrix.diagonal ![1, 1, 1, 1, 5]) ∧
                (∏ i : Fin 5, (Polynomial.X - Polynomial.C (eta Z i))) =
                    f (Polynomial.X : Polynomial (AdjoinRoot (Polynomial.cyclotomic 31 ℤ))) ∧
                  Irreducible fb ∧
                    Nat.card (AdjoinRoot fb) = 32 ∧
                      (∃ red : AdjoinRoot (Polynomial.cyclotomic 31 ℤ) →+* AdjoinRoot fb,
                        red Z = AdjoinRoot.root fb ∧
                          (∀ j : Fin 5, (red (eta Z j)) ^ 2 = red (eta Z (j + 1))) ∧
                            ∃ b : Module.Basis (Fin 5) (ZMod 2) (AdjoinRoot fb),
                              ∀ j, b j = red (eta Z j)) := by
  intro cosets eta m pwr Z f fb
  refine
    ⟨actualCosets, indep, ?_, col, powerCols, smith, prodPoly, irreducibleF, sizeE,
      ⟨red, redZ, rot, normal⟩⟩
  change 1 = -(∑ i : Fin 5, MetaMathlibExt.eta MetaMathlibExt.Z i)
  have h := oneV; simpa [liftV] using h.symm

end MetaMathlibExt
