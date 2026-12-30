/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Relations between the real cyclotomic units modulo thirty-seven

Use the truncated logarithm coordinate in the cyclotomic residue ring. Multiplication becomes
addition on principal units. Multiplying the formal derivative by its variable detects all
nonconstant coefficients through degree 35. The finite coefficient calculations certify the
seventeen actual generators before the two matrix products certify the kernel and image.
-/
namespace MetaMathlibExt
namespace RealUnits37
noncomputable section
public instance cyclotomicUnitPrime37 : Fact (Nat.Prime 37) := ⟨by decide⟩
private abbrev k :=
  ZMod 37

open Polynomial Finset
private abbrev P :=
  Polynomial k

private abbrev J : P :=
  X ^ 36

private abbrev R :=
  AdjoinRoot J

private noncomputable abbrev mk :=
  AdjoinRoot.mk J

private abbrev c (p : P) :=
  p.coeff 0

private abbrev theta (p : P) :=
  X * p.derivative

private lemma coeffTheta (p : P) (d : ℕ) : (theta p).coeff d = d * p.coeff d := by
  cases d with
  | zero => simp [theta]
  | succ d => simp [theta, coeff_derivative, coeff_X_mul, mul_comm]

private lemma eqJet (p q : P) : mk p = mk q ↔ ∀ i : Fin 36, p.coeff i = q.coeff i := by
  rw [AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]; simp [Fin.forall_iff, sub_eq_zero]

private lemma thetaEq {p q : P} (H : mk p = mk q) : mk (theta p) = mk (theta q) := by
  apply (eqJet ..).mpr; intro i; rw [coeffTheta, coeffTheta, (eqJet ..).mp H i]

private lemma integrate {p q : P} (H : mk (theta p) = mk (theta q)) (h : c p = c q) :
    mk p = mk q := by
  apply (eqJet ..).mpr; intro i; by_cases Z : i.val = 0; · simpa [Z] using h
  have eq := (eqJet ..).mp H i; rw [coeffTheta, coeffTheta] at eq;
  apply mul_left_cancel₀ _ eq;
  exact
    (ZMod.natCast_eq_zero_iff ..).not.mpr
      (fun H ↦ (Nat.le_of_dvd (by omega) H).not_gt (by omega))

private lemma thetaAdd (p q : P) : theta (p + q) = theta p + theta q := by
  simp [theta, mul_add]

private lemma thetaMul (p q : P) : theta (p * q) = p * theta q + q * theta p := by
  simp [theta, derivative_mul]; ring

private lemma thetaPow (p : P) (n : ℕ) : theta (p ^ n) = C (n : k) * p ^ (n - 1) * theta p :=
  by simp [theta, derivative_pow]; ring

private lemma thetaC (a : k) : theta (C a) = 0 := by simp [theta]

private noncomputable def logP (p : P) : P :=
  ∑ j ∈ range 35, C (((-1 : k) ^ j) / (j + 1 : k)) * (p - 1) ^ (j + 1)

private lemma czero {p : P} (h : c p = 1) : c (logP p) = 0 := by
  change p.coeff 0 = 1 at h;
  rw [coeff_zero_eq_eval_zero] at h; rw [c, coeff_zero_eq_eval_zero];
  simp [logP, eval_finsetSum, eval_mul, eval_sub, eval_pow, h]

private lemma thetaSum {ι : Type*} (s : Finset ι) (f : ι → P) :
    theta (∑ j ∈ s, f j) = ∑ j ∈ s, theta (f j) := by simp [theta, mul_sum]

private lemma logDer {p : P} (H : c p = 1) : mk p * mk (theta (logP p)) = mk (theta p) := by
  let y := p - 1; have Y : X ∣ y := X_dvd_iff.mpr (by simp [y, H]);
  have D : X ∣ theta p := dvd_mul_right ..
  have diff (j : ℕ) (h : j ∈ range 35) :
    theta (C (((-1 : k) ^ j) / (j + 1 : k)) * y ^ (j + 1)) = (-y) ^ j * theta p := by
    have Z : (j + 1 : k) ≠ 0 := by
      exact (by decide +kernel : ∀ j : Fin 35, ((j.val : k) + 1) ≠ 0) ⟨j, mem_range.mp h⟩
    rw [thetaMul, thetaC, mul_zero, add_zero, thetaPow, Nat.add_sub_cancel];
    have T : theta y = theta p := by simp [theta, y]
    rw [T]; push_cast; rw [show -y = (-1 : P) * y by ring, mul_pow];
    have Cc : C (((-1 : k) ^ j) / (j + 1 : k)) * C ((j : k) + 1) = (-1 : P) ^ j := by
      rw [← map_mul, div_mul_cancel₀ _ Z, map_pow, map_neg, map_one]
    linear_combination (y ^ j * theta p) * Cc
  have E : theta (logP p) = (∑ j ∈ range 35, (-y) ^ j) * theta p := by
    unfold logP;
    rw [thetaSum, Finset.sum_mul]; exact sum_congr rfl diff
  have G : (∑ j ∈ range 35, (-y) ^ j) * p = 1 - (-y) ^ 35 := by
    have H := geom_sum_mul (-y) 35; dsimp [y] at *; linear_combination -H
  have N : mk ((-y) ^ 35 * theta p) = 0 := by
    rw [AdjoinRoot.mk_eq_zero];
    change X ^ (35 + 1) ∣ _; rw [pow_succ];
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_neg.mpr Y) 35) D
  rw [E, ← map_mul,
    show
      p * ((∑ j ∈ range 35, (-y) ^ j) * theta p) = ((∑ j ∈ range 35, (-y) ^ j) * p) * theta p
      by ring,
    G, sub_mul, one_mul, map_sub, N, sub_zero]

private lemma invertible {p : P} (H : c p = 1) : IsUnit (mk p) := by
  have Y : X ∣ p - 1 := X_dvd_iff.mpr (by simp [H]);
  have E : mk ((p - 1) ^ 36) = 0 := AdjoinRoot.mk_eq_zero.mpr (pow_dvd_pow_of_dvd Y 36);
  have nil : IsNilpotent (mk p - 1) := ⟨36, by simpa using E⟩;
  simpa using IsNilpotent.isUnit_one_add nil

private lemma constProd (p q : P) (h : c p = 1) (i : c q = 1) : c (p * q) = 1 := by
  change p.coeff 0 = 1 at h; change q.coeff 0 = 1 at i; rw [c, mul_coeff_zero, h, i, one_mul]

private lemma logProd {p q : P} (h : c p = 1) (i : c q = 1) :
    mk (logP (p * q)) = mk (logP p) + mk (logP q) := by
  rw [← map_add];
  apply integrate _ (by simp [coeff_add, czero (constProd p q h i), czero h, czero i]);
  apply (invertible (constProd p q h i)).mul_right_inj.mp;
  rw [logDer (constProd p q h i), thetaMul, thetaAdd, map_add]; have A := logDer h;
  have B := logDer i; dsimp only [theta] at A B ⊢; simp only [map_mul, map_add] at A B ⊢;
  linear_combination -(mk q) * A - (mk p) * B

private lemma logOne : logP 1 = 0 := by simp [logP]

private lemma logEq {p q : P} (E : mk p = mk q) : mk (logP p) = mk (logP q) := by
  simp [logP, map_sum, E]

private lemma logKer {p : P} (h : c p = 1) : mk (logP p) = 0 ↔ mk p = 1 := by
  constructor
  · intro E; have H := thetaEq (q := 0) (by simpa using E : mk (logP p) = mk 0);
    have D := logDer h; rw [H, show theta 0 = 0 by simp [theta], map_zero, mul_zero] at D;
    apply (show mk p = mk 1 → mk p = 1 by simp);
    apply integrate (by simpa [theta] using D.symm) (by simpa using h)
  · intro E; simpa [logOne] using logEq (p := p) (q := 1) (by simpa only [map_one] using E)

private abbrev I :=
  Fin 17

private def M : Matrix I I k :=
  ![![23, 12, 4, 36, 34, 35, 2, 9, 19, 32, 11, 30, 15, 3, 31, 25, 22],
    ![16, 36, 13, 7, 0, 7, 2, 29, 17, 2, 16, 13, 17, 11, 11, 29, 36],
    ![31, 17, 17, 29, 9, 17, 9, 15, 0, 0, 15, 29, 9, 31, 15, 31, 29],
    ![14, 17, 9, 3, 0, 3, 24, 36, 5, 24, 14, 9, 5, 16, 16, 36, 17],
    ![23, 27, 6, 17, 32, 15, 25, 20, 4, 7, 9, 26, 28, 13, 19, 12, 5],
    ![13, 18, 18, 18, 0, 18, 0, 13, 0, 0, 13, 18, 0, 13, 13, 13, 18],
    ![17, 19, 9, 12, 32, 20, 28, 27, 7, 4, 15, 23, 25, 26, 6, 5, 13],
    ![6, 24, 23, 34, 0, 34, 28, 2, 16, 28, 6, 23, 16, 36, 36, 2, 24],
    ![33, 0, 0, 33, 33, 0, 33, 0, 0, 0, 0, 33, 33, 33, 0, 33, 33],
    ![30, 26, 21, 8, 0, 8, 20, 1, 35, 20, 30, 21, 35, 24, 24, 1, 26],
    ![13, 15, 27, 26, 32, 6, 25, 9, 4, 7, 19, 5, 28, 12, 20, 23, 17],
    ![3, 33, 33, 33, 0, 33, 0, 3, 0, 0, 3, 33, 0, 3, 3, 3, 33],
    ![6, 33, 24, 23, 31, 8, 4, 22, 1, 27, 25, 7, 30, 13, 18, 9, 35],
    ![5, 15, 28, 33, 0, 33, 8, 7, 31, 8, 5, 28, 31, 27, 27, 7, 15],
    ![36, 25, 25, 27, 15, 25, 15, 16, 0, 0, 16, 27, 15, 36, 16, 36, 27],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 19, 29, 22, 15, 30, 36, 17, 25, 16, 14, 23, 27, 5, 10, 35, 33]]

private def N : Matrix I I k :=
  ![![33, 31, 8, 7, 19, 23, 0, 25, 4, 36, 7, 34, 2, 25, 16, 0, 21],
    ![23, 0, 13, 0, 3, 0, 11, 0, 35, 0, 4, 0, 4, 0, 4, 0, 27],
    ![6, 36, 9, 0, 17, 21, 27, 14, 10, 0, 35, 20, 30, 16, 17, 0, 5],
    ![0, 1, 3, 0, 13, 12, 0, 23, 28, 0, 5, 22, 0, 21, 18, 0, 6],
    ![25, 11, 9, 28, 10, 8, 0, 36, 22, 34, 18, 29, 8, 19, 12, 0, 11],
    ![8, 1, 16, 0, 17, 12, 36, 23, 26, 0, 35, 22, 3, 21, 22, 0, 5],
    ![21, 20, 19, 25, 3, 11, 0, 29, 29, 33, 26, 16, 23, 2, 35, 0, 14],
    ![16, 26, 18, 33, 10, 24, 3, 26, 29, 27, 9, 5, 8, 32, 29, 0, 31],
    ![26, 6, 25, 21, 12, 15, 21, 9, 24, 7, 18, 11, 5, 16, 7, 0, 16],
    ![1, 20, 24, 25, 24, 11, 25, 29, 27, 33, 10, 16, 13, 2, 1, 0, 7],
    ![9, 31, 27, 7, 9, 23, 4, 25, 2, 36, 18, 34, 23, 25, 9, 0, 9],
    ![0, 36, 33, 0, 24, 21, 0, 14, 12, 0, 32, 20, 0, 16, 13, 0, 31],
    ![28, 6, 20, 21, 24, 15, 0, 9, 26, 7, 30, 11, 6, 16, 4, 0, 12],
    ![7, 17, 20, 34, 7, 34, 0, 23, 5, 11, 11, 11, 15, 17, 14, 0, 6],
    ![12, 17, 2, 34, 18, 34, 30, 23, 3, 11, 10, 11, 6, 17, 7, 0, 34],
    ![34, 26, 36, 33, 11, 24, 0, 26, 31, 27, 19, 5, 20, 32, 36, 0, 10],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def ker : I → k :=
  ![34, 1, 26, 10, 16, 10, 9, 7, 12, 9, 34, 26, 12, 33, 33, 7, 1]

private abbrev V :=
  Fin 36 → k

private def tr (p : P) : V := fun i ↦ p.coeff i.val

private def pol (f : V) : P :=
  ∑ i : Fin 36, C (f i) * X ^ i.val

private lemma trpol (f : V) : tr (pol f) = f := by funext j; simp [tr, pol, ← Fin.ext_iff]

private lemma same (p q : P) : mk p = mk q ↔ tr p = tr q := by rw [eqJet, funext_iff]; rfl

private def conv (a b : V) (i : Fin 36) : k :=
  ∑ j : Fin (i.val + 1), a ⟨j.val, by omega⟩ * b ⟨i.val - j.val, by omega⟩

private lemma prodtr (p q : P) (i : Fin 36) : tr (p * q) i = conv (tr p) (tr q) i := by
  rw [tr, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ p.coeff a * q.coeff b)];
  exact (Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff j * q.coeff (i.val - j)) _).symm

private def expv (s : k) : V := fun j ↦ s ^ j.val / (j.val.factorial : k)

private lemma eprod (s : k) (i : Fin 36) : conv (expv s) (expv 1) i = expv (s + 1) i :=
  (by decide +kernel : ∀ (s : k) (i : Fin 36), conv (expv s) (expv 1) i = expv (s + 1) i) s i

private abbrev Z : P :=
  pol (expv 1)

private lemma zpow (j : ℕ) : mk (Z ^ j) = mk (pol (expv j)) := by
  induction j with
  | zero =>
    apply (same ..).mpr; rw [pow_zero, trpol]; funext i
    simpa only [tr, coeff_one, Nat.cast_zero] using
      (by decide +kernel : ∀ i : Fin 36, (if i.val = 0 then (1 : k) else 0) = expv 0 i) i
  | succ j ih =>
    rw [pow_succ, map_mul, ih, ← map_mul]; apply (same ..).mpr; rw [trpol]
    funext i; rw [prodtr, trpol, show tr Z = expv 1 from trpol _]; simpa using eprod (j : k) i

private lemma cz : c Z = 1 := by
  exact (congrFun (trpol (expv 1)) (0 : Fin 36)).trans (by norm_num [expv])

private lemma lz : mk (logP Z) = mk X := by
  apply integrate _ (by rw [czero cz]; simp [c]); apply (invertible cz).mul_right_inj.mp;
  rw [logDer cz, ← map_mul]; apply (same ..).mpr; funext i;
  rw [tr, coeffTheta, show Z.coeff i.val = expv 1 i from congrFun (trpol _) i];
  change _ = tr (Z * theta X) i;
  rw [prodtr, show tr Z = expv 1 from trpol _, show theta (X : P) = X by simp [theta]];
  have T : tr (X : P) = fun i ↦ if i.val = 1 then 1 else 0 := by
    funext j;
    simp [tr, coeff_X, eq_comm]
  rw [T];
  exact
    (by decide +kernel :
        ∀ j : Fin 36,
          (j.val : k) * expv 1 j = conv (expv 1) (fun i ↦ if i.val = 1 then 1 else 0) j)
      i

private abbrev idx (i : Fin 17) : ℕ :=
  i.val + 2

private def half (i : Fin 17) : ℕ :=
  ((37 + 1 - idx i) * 19) % 37

private def circ (i : Fin 17) : P :=
  Z ^ (half i) * (∑ j ∈ range (idx i), Z ^ j)

private def gen (i : Fin 17) : P :=
  (circ i) ^ 36

private def cv (i : Fin 17) : V := fun j ↦ ∑ b ∈ range (idx i), expv ((half i + b : ℕ) : k) j

private lemma tc (i : Fin 17) : tr (circ i) = cv i := by
  have E : mk (circ i) = mk (∑ b ∈ range (idx i), pol (expv ((half i + b : ℕ) : k))) := by
    dsimp only [circ]; rw [Finset.mul_sum, map_sum, map_sum]; apply sum_congr rfl; intro b _;
    rw [← pow_add, zpow]
  rw [(same ..).mp E]; funext j; dsimp [tr, cv]; rw [finsetSum_coeff]; apply sum_congr rfl;
  intro b _; exact congrFun (trpol _) j

private lemma cc (i : Fin 17) : c (circ i) = (idx i : k) := by
  have E := congrFun (tc i) (0 : Fin 36); change c (circ i) = _ at E; simpa [cv, expv] using E

private lemma cg (i : Fin 17) : c (gen i) = 1 := by
  rw [c, coeff_zero_eq_eval_zero, gen, eval_pow, ← coeff_zero_eq_eval_zero];
  change c (circ i) ^ 36 = 1; rw [cc];
  exact
    ZMod.pow_card_sub_one_eq_one
      (by exact (by decide +kernel : ∀ i : Fin 17, (idx i : k) ≠ 0) i)

private lemma C37 (p : P) : mk (p ^ 37) = mk (C (c p)) := by
  have Y : X ∣ p - C (c p) := X_dvd_iff.mpr (by simp [c]);
  have N : mk ((p - C (c p)) ^ 37) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr
      ((pow_dvd_pow X (by decide : 36 ≤ 37)).trans (pow_dvd_pow_of_dvd Y 37));
  rw [sub_pow_char, ← map_pow, ZMod.pow_card, map_sub, sub_eq_zero] at N; exact N

private def degree (i : Fin 17) : ℕ :=
  2 * (i.val + 1)

private def coeff (i : Fin 17) (j : Fin 36) : k :=
  if j.val % 2 = 0 ∧ 2 ≤ j.val then M ⟨j.val / 2 - 1, by omega⟩ i else 0

private def lin (i : Fin 17) : P :=
  pol (coeff i)

private def cvtab : I → V :=
  ![![2, 0, 28, 0, 16, 0, 10, 0, 5, 0, 18, 0, 24, 0, 35, 0, 1, 0, 25, 0, 33, 0, 2, 0, 6, 0, 8,
      0, 14, 0, 7, 0, 9, 0, 21, 0],
    ![3, 0, 1, 0, 34, 0, 11, 0, 22, 0, 6, 0, 32, 0, 14, 0, 9, 0, 12, 0, 16, 0, 5, 0, 23, 0,
      24, 0, 20, 0, 3, 0, 26, 0, 33, 0],
    ![4, 0, 21, 0, 17, 0, 11, 0, 28, 0, 1, 0, 5, 0, 3, 0, 34, 0, 13, 0, 34, 0, 16, 0, 14, 0,
      30, 0, 9, 0, 3, 0, 5, 0, 11, 0],
    ![5, 0, 5, 0, 23, 0, 12, 0, 30, 0, 8, 0, 13, 0, 27, 0, 16, 0, 0, 0, 26, 0, 36, 0, 31, 0,
      22, 0, 1, 0, 36, 0, 23, 0, 32, 0],
    ![6, 0, 18, 0, 27, 0, 10, 0, 34, 0, 23, 0, 23, 0, 21, 0, 31, 0, 25, 0, 23, 0, 24, 0, 22,
      0, 13, 0, 33, 0, 7, 0, 12, 0, 0, 0],
    ![7, 0, 14, 0, 2, 0, 2, 0, 35, 0, 27, 0, 0, 0, 29, 0, 17, 0, 12, 0, 22, 0, 34, 0, 0, 0,
      14, 0, 15, 0, 29, 0, 32, 0, 11, 0],
    ![8, 0, 21, 0, 0, 0, 11, 0, 3, 0, 1, 0, 4, 0, 3, 0, 28, 0, 13, 0, 12, 0, 16, 0, 30, 0, 30,
      0, 20, 0, 3, 0, 19, 0, 11, 0],
    ![9, 0, 30, 0, 11, 0, 29, 0, 11, 0, 3, 0, 24, 0, 12, 0, 6, 0, 24, 0, 19, 0, 19, 0, 6, 0,
      8, 0, 9, 0, 22, 0, 11, 0, 20, 0],
    ![10, 0, 32, 0, 7, 0, 0, 0, 20, 0, 15, 0, 36, 0, 9, 0, 7, 0, 1, 0, 21, 0, 3, 0, 16, 0, 35,
      0, 35, 0, 0, 0, 29, 0, 14, 0],
    ![11, 0, 18, 0, 23, 0, 2, 0, 30, 0, 35, 0, 11, 0, 34, 0, 16, 0, 12, 0, 26, 0, 2, 0, 12, 0,
      31, 0, 1, 0, 29, 0, 23, 0, 8, 0],
    ![12, 0, 16, 0, 16, 0, 10, 0, 33, 0, 2, 0, 23, 0, 26, 0, 33, 0, 26, 0, 18, 0, 18, 0, 22,
      0, 4, 0, 29, 0, 7, 0, 8, 0, 5, 0],
    ![13, 0, 17, 0, 20, 0, 28, 0, 15, 0, 29, 0, 6, 0, 20, 0, 25, 0, 0, 0, 5, 0, 34, 0, 35, 0,
      7, 0, 21, 0, 26, 0, 12, 0, 12, 0],
    ![14, 0, 12, 0, 5, 0, 9, 0, 4, 0, 0, 0, 4, 0, 13, 0, 3, 0, 1, 0, 28, 0, 24, 0, 30, 0, 6,
      0, 10, 0, 11, 0, 5, 0, 6, 0],
    ![15, 0, 29, 0, 32, 0, 18, 0, 34, 0, 34, 0, 30, 0, 35, 0, 35, 0, 12, 0, 12, 0, 14, 0, 4,
      0, 21, 0, 13, 0, 19, 0, 24, 0, 24, 0],
    ![16, 0, 22, 0, 1, 0, 20, 0, 2, 0, 8, 0, 36, 0, 5, 0, 15, 0, 13, 0, 3, 0, 6, 0, 16, 0, 24,
      0, 12, 0, 14, 0, 6, 0, 13, 0],
    ![17, 0, 19, 0, 28, 0, 7, 0, 32, 0, 26, 0, 25, 0, 6, 0, 10, 0, 0, 0, 24, 0, 32, 0, 27, 0,
      3, 0, 15, 0, 16, 0, 25, 0, 17, 0],
    ![18, 0, 11, 0, 8, 0, 31, 0, 19, 0, 31, 0, 31, 0, 36, 0, 31, 0, 25, 0, 12, 0, 19, 0, 2, 0,
      19, 0, 27, 0, 17, 0, 16, 0, 10, 0]]

private lemma cvCert (i : I) : cv i = cvtab i := by fin_cases i <;> decide +kernel

private lemma diffc (i : Fin 17) :
    mk (theta (circ i)) + mk (circ i) * mk (theta (lin i)) = 0 := by
  rw [← map_mul, ← map_add, ← map_zero mk]; apply (same ..).mpr; funext j;
  change (theta (circ i) + circ i * theta (lin i)).coeff j.val = _;
  rw [coeff_add, coeffTheta, show (circ i).coeff j.val = cv i j from congrFun (tc _) _,
    show (circ i * theta (lin i)).coeff j.val = conv (tr (circ i)) (tr (theta (lin i))) j from
      prodtr ..,
    tc];
  have T : tr (theta (lin i)) = fun j ↦ (j.val : k) * coeff i j := by
    funext j;
    rw [tr, coeffTheta]; rw [show (lin i).coeff j.val = coeff i j from congrFun (trpol _) _]
  rw [T, cvCert]; change _ = 0;
  exact
    (by fin_cases i <;> decide +kernel :
        ∀ j : Fin 36,
          (j.val : k) * cvtab i j + conv (cvtab i) (fun j ↦ (j.val : k) * coeff i j) j = 0)
      j

private lemma lg (i : Fin 17) : mk (logP (gen i)) = mk (lin i) := by
  have N := diffc i; have A := logDer (cg i);
  have K : mk (theta (gen i)) = mk (gen i) * mk (theta (lin i)) := by
    have J : mk (C (36 : k)) = -1 := by
      rw [show (36 : k) = -1 by decide, map_neg, map_one, map_neg, map_one]
    dsimp only [gen];
    rw [thetaPow, map_mul, map_mul, Nat.cast_ofNat, J, show 36 - 1 = 35 by decide, map_pow,
      map_pow, show 36 = 35 + 1 by decide, pow_succ];
    linear_combination -(mk (circ i)) ^ 35 * N
  apply
    integrate _ (by rw [czero (cg i)]; exact (congrFun (trpol (coeff i)) (0 : Fin 36)).symm);
  apply (invertible (cg i)).mul_right_inj.mp; exact A.trans K

private def pp (v : I → k) : P :=
  ∏ i, gen i ^ (v i).val

private lemma logpow {p : P} (h : c p = 1) (n : ℕ) :
    mk (logP (p ^ n)) = mk (C (n : k)) * mk (logP p) := by
  induction n with
  | zero => simp [logOne]
  | succ n
    ih =>
    have cn : c (p ^ n) = 1 := by
      rw [c, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero];
      change c p ^ n = 1; rw [h, one_pow]
    rw [pow_succ, logProd cn h, ih, Nat.cast_add_one, map_add, map_one, map_add, map_one];
    ring

private lemma cpow (i : I) (n : ℕ) : c (gen i ^ n) = 1 := by
  rw [c, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero];
  change c (gen i) ^ n = 1; rw [cg, one_pow]

private lemma cpp (v : I → k) (s : Finset I) : c (∏ i ∈ s, gen i ^ (v i).val) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [c]
  | insert i s H ih => rw [prod_insert H, constProd _ _ (cpow ..) ih]

private lemma lp (v : I → k) : mk (logP (pp v)) = mk (∑ i, C (v i) * lin i) := by
  suffices
    ∀ s : Finset I, mk (logP (∏ i ∈ s, gen i ^ (v i).val)) = mk (∑ i ∈ s, C (v i) * lin i)
    from this univ
  intro s;
  induction s using Finset.induction_on with
  | empty => simp [logOne]
  | insert i s h ih =>
    rw [prod_insert h, sum_insert h, logProd (cpow ..) (cpp v s), logpow (cg i), ih, lg,
      map_add, map_mul, ZMod.natCast_zmod_val]

private def embed (w : I → k) : V := fun j ↦
  if j.val % 2 = 0 ∧ 2 ≤ j.val then w ⟨j.val / 2 - 1, by omega⟩ else 0

private lemma embinj : Function.Injective embed := by
  intro v w E; funext i;
  let j : Fin 36 := ⟨2 * (i.val + 1), by omega⟩; have h := congrFun E j;
  simpa [embed, j] using h

private lemma computed (v : I → k) : tr (logP (pp v)) = embed (M.mulVec v) := by
  rw [(same ..).mp (lp v)]; funext j; dsimp only [tr]; rw [finsetSum_coeff];
  simp_rw [coeff_C_mul,
    show ∀ i : I, (lin i).coeff j.val = coeff i j from fun i ↦ congrFun (trpol _) _];
  dsimp only [embed, coeff]; split_ifs <;> simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma eqLog (u v : P) (U : c u = 1) (V : c v = 1) :
    mk (logP u) = mk (logP v) ↔ mk u = mk v := by
  refine ⟨fun H ↦ ?_, logEq⟩
  let q := u * v ^ 36; have W : mk (v ^ 37) = 1 := by rw [C37, V, map_one, map_one]
  have V' : c (v ^ 36) = 1 := by
    rw [c, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]; change c v ^ 36 = 1;
    rw [V, one_pow]
  have eq : mk (logP q) = 0 := by
    rw [logProd U V', logpow V, H, Nat.cast_ofNat, show (36 : k) = -1 by decide, map_neg,
      map_one, map_neg, map_one];
    ring
  have J : mk q = 1 := (logKer (constProd _ _ U V')).mp eq; change mk (u * v ^ 36) = 1 at J;
  rw [map_mul, map_pow] at J; rw [map_pow] at W;
  calc
    mk u = mk u * mk v ^ 37 := by rw [W, mul_one]
    _ = mk v := by rw [pow_succ (mk v) 36, ← mul_assoc, J, one_mul]

private lemma matrixKer (v : I → k) : M.mulVec v = 0 ↔ ∃ c : k, v = c • ker := by
  let E : Matrix I I k := fun i j ↦ (if i = j then 1 else 0) - (if j = 16 then ker i else 0)
  have H : N * M = E := by
    ext i j;
    exact
      (by decide +kernel :
          ∀ i j : I, (N * M) i j = (if i = j then 1 else 0) - (if j = 16 then ker i else 0))
        i j
  have K : M.mulVec ker = 0 := by decide +kernel
  constructor
  · intro h; use v 16; have T := congrArg N.mulVec h;
    rw [Matrix.mulVec_mulVec, H, Matrix.mulVec_zero] at T; funext i; have Z := congrFun T i;
    change (∑ j, E i j * v j) = 0 at Z; dsimp [E] at Z;
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      ite_true, sum_ite_eq', Pi.smul_apply, smul_eq_mul] at *;
    linear_combination Z
  · rintro ⟨c, rfl⟩; rw [Matrix.mulVec_smul, K, smul_zero]

private lemma matrixRange (y : I → k) : (∃ v : I → k, M.mulVec v = y) ↔ y 15 = 0 := by
  have row : ∀ j : I, M 15 j = 0 := by decide +kernel
  have right : M * N = (fun i j : I ↦ if i = j ∧ i ≠ 15 then (1 : k) else 0) := by
    ext i j;
    exact (by decide +kernel : ∀ i j : I, (M * N) i j = if i = j ∧ i ≠ 15 then 1 else 0) i j
  constructor
  · rintro ⟨v, rfl⟩; simp [Matrix.mulVec, dotProduct, row]
  · intro H; use N.mulVec y; rw [Matrix.mulVec_mulVec, right]; funext i; by_cases Z : i = 15
    · subst i; simp [Matrix.mulVec, dotProduct, H]
    · simp [Matrix.mulVec, dotProduct, Z, ite_mul]

private lemma cword (v : I → k) : c (pp v) = 1 :=
  cpp v univ

private lemma kerProd (v : I → k) : mk (pp v) = 1 ↔ ∃ a : k, v = a • ker := by
  rw [← logKer (cword v), ← map_zero mk, same, computed, ← matrixKer];
  have H : embed 0 = tr (0 : P) := by funext i; simp [embed, tr]
  rw [← H, embinj.eq_iff]

private lemma imageSize : Nat.card (Set.range (fun v : I → k ↦ mk (pp v))) = 37 ^ 16 := by
  let g (x : { y : I → k // y 15 = 0 }) : Set.range (fun v : I → k ↦ mk (pp v)) :=
    ⟨mk (pp (N.mulVec x.val)), ⟨_, rfl⟩⟩
  have nm (x : { y : I → k // y 15 = 0 }) : M.mulVec (N.mulVec x.val) = x.val := by
    have right : M * N = (fun i j : I ↦ if i = j ∧ i ≠ 15 then (1 : k) else 0) := by
      ext i j;
      exact (by decide +kernel : ∀ i j : I, (M * N) i j = if i = j ∧ i ≠ 15 then 1 else 0) i j
    rw [Matrix.mulVec_mulVec, right]; funext i; by_cases Z : i = 15
    · subst i; simp [Matrix.mulVec, dotProduct, x.prop]
    · simp [Matrix.mulVec, dotProduct, Z, ite_mul]
  have bij : Function.Bijective g := by
    constructor
    · intro x y E;
      have H : mk (pp (N.mulVec x.val)) = mk (pp (N.mulVec y.val)) := congrArg Subtype.val E;
      have T := (same ..).mp (logEq H); rw [computed, computed, nm, nm] at T;
      exact Subtype.ext (embinj T)
    · rintro ⟨_, v, rfl⟩;
      let y : { w : I → k // w 15 = 0 } := ⟨M.mulVec v, (matrixRange _).mp ⟨v, rfl⟩⟩; use y;
      apply Subtype.ext; apply (eqLog _ _ (cword _) (cword _)).mp; apply (same ..).mpr;
      rw [computed, computed, nm]
  let e : { y : I → k // y 15 = 0 } ≃ (Fin 16 → k) :=
    ⟨fun x i ↦ x.val ((15 : I).succAbove i), fun f ↦ ⟨(15 : I).insertNth 0 f, by simp⟩,
      fun x ↦ by
      apply Subtype.ext;
      change
        (15 : Fin (16 + 1)).insertNth (α := fun _ ↦ k) 0
            ((15 : Fin (16 + 1)).removeNth x.val) =
          x.val;
      exact
        (congrArg
              (fun a : k ↦
                (15 : Fin (16 + 1)).insertNth (α := fun _ ↦ k) a
                  ((15 : Fin (16 + 1)).removeNth x.val))
              x.prop.symm).trans
          (Fin.insertNth_self_removeNth ..),
      fun f ↦ by funext i; simp⟩
  rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_congr e, Nat.card_fun,
    Nat.card_fin, Nat.card_zmod]

private abbrev Φ : P :=
  cyclotomic 37 k

private abbrev S :=
  AdjoinRoot Φ

private abbrev root : S :=
  AdjoinRoot.root Φ

private def lring {T : Type} [CommRing T] [Algebra k T] (v : T) : T :=
  ∑ j ∈ range 35, algebraMap k T (((-1 : k) ^ j) / (j + 1 : k)) * (v - 1) ^ (j + 1)

private lemma lmap (p : P) : lring (mk p) = mk (logP p) := by
  simp [lring, logP, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]

private lemma lmorph {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (g : A →ₐ[k] B) (v : A) : g (lring v) = lring (g v) := by simp [lring]

private lemma phiEq : Φ = (X - 1) ^ 36 := by
  apply
    mul_right_cancel₀ (b := (X - 1 : P))
      (by simpa only [map_one] using (Polynomial.X_sub_C_ne_zero (1 : k)));
  rw [cyclotomic_prime_mul_X_sub_one, ← pow_succ, show (36 + 1 : ℕ) = 37 by decide,
    sub_pow_char, one_pow]

private lemma iso : ∃ e : S ≃ₐ[k] R, e root = mk Z ∧ e (lring root) = mk X := by
  have Y : X ∣ Z - 1 := X_dvd_iff.mpr (by have H : Z.coeff 0 = 1 := cz; simp [H]);
  have H : Polynomial.eval₂ (Algebra.ofId k R).toRingHom (mk Z) Φ = 0 := by
    rw [phiEq];
    simp only [eval₂_pow, eval₂_sub, eval₂_X, eval₂_one];
    rw [← map_one mk, ← map_sub, ← map_pow];
    exact AdjoinRoot.mk_eq_zero.mpr (pow_dvd_pow_of_dvd Y _)
  let h : S →ₐ[k] R := AdjoinRoot.liftAlgHom Φ (Algebra.ofId k R) (mk Z) H;
  have hr : h root = mk Z := AdjoinRoot.liftAlgHom_root ..
  have hx : h (lring root) = mk X := by rw [lmorph, hr, lmap, lz]
  have sur : Function.Surjective h := by
    intro y;
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y; use aeval (lring root) f;
    rw [← Polynomial.aeval_algHom_apply, hx, AdjoinRoot.mk_X, AdjoinRoot.aeval_eq]
  have n1 : Φ ≠ 0 := Polynomial.cyclotomic_ne_zero 37 k;
  have n2 : J ≠ 0 := pow_ne_zero _ X_ne_zero
  let pb := AdjoinRoot.powerBasis n1; let qb := AdjoinRoot.powerBasis n2
  let : FiniteDimensional k S := Module.Finite.of_basis pb.basis;
  let : FiniteDimensional k R := Module.Finite.of_basis qb.basis
  have dim : Module.finrank k S = Module.finrank k R := by
    rw [pb.finrank, qb.finrank];
    dsimp only [pb, qb];
    rw [AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_dim, natDegree_cyclotomic,
      natDegree_X_pow];
    decide +kernel
  have inj : Function.Injective h :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := h.toLinearMap)).mpr
      sur;
  exact ⟨AlgEquiv.ofBijective h ⟨inj, sur⟩, hr, hx⟩

private def unitsAt {T : Type} [CommRing T] (z : T) (i : I) : T :=
  (z ^ (half i) * ∑ j ∈ range (idx i), z ^ j) ^ 36

private def word {T : Type} [CommRing T] (z : T) (v : I → k) : T :=
  ∏ i, (unitsAt z i) ^ (v i).val

private lemma transfer (e : S ≃ₐ[k] R) (H : e root = mk Z) (v : I → k) :
    e (word root v) = mk (pp v) := by simp [word, unitsAt, pp, gen, circ, H]

private def evenP {T : Type} [CommRing T] [Algebra k T] (x : T) (w : I → k) : T :=
  ∑ i, algebraMap k T (w i) * x ^ (degree i)

private lemma evenVec (w : I → k) : tr (∑ i, C (w i) * X ^ (degree i)) = embed w := by
  funext j; dsimp only [tr]; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow];
  by_cases H : j.val % 2 = 0 ∧ 2 ≤ j.val
  · let r : I := ⟨j.val / 2 - 1, by omega⟩;
    have A : degree r = j.val := by dsimp [r, degree]; omega
    rw [sum_eq_single r]
    · simp [A, embed, H, r]
    · intro i _ N; apply ite_eq_right; intro D; apply N; apply Fin.ext; dsimp [r, degree] at *;
      omega
    · simp
  · simp only [embed, ite_eq_right H]; apply sum_eq_zero; intro i _; apply ite_eq_right
    intro E; apply H;
    dsimp [degree] at E; constructor <;> omega

private lemma logs (v w : I → k) (e : S ≃ₐ[k] R) (H : e root = mk Z)
    (X : e (lring root) = mk X) :
    lring (word root v) = evenP (lring root) w ↔ M.mulVec v = w := by
  rw [← e.injective.eq_iff];
  rw [show e (lring (word root v)) = lring (e (word root v)) from lmorph e.toAlgHom _,
    transfer e H, lmap];
  have E :
    e (evenP (lring root) w) = mk (∑ i, C (w i) * Polynomial.X ^ (RealUnits37.degree i)) := by
    simp [evenP, X, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
  rw [E, same, computed, evenVec, embinj.eq_iff]

private lemma cardTransfer (e : S ≃ₐ[k] R) (H : e root = mk Z) :
    Nat.card (Set.range (word root)) = 37 ^ 16 := by
  let s := Set.range (word root);
  have Q : e '' s = Set.range (fun v : I → k ↦ mk (pp v)) := by
    ext x; constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (transfer e H v).symm⟩
    · rintro ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, transfer e H v⟩
  change Nat.card s = _; rw [← Nat.card_image_of_injective e.injective s, Q]; exact imageSize

private lemma homWord (e : S ≃ₐ[k] R) (H : e root = mk Z) (v w : I → k) :
    word root (v + w) = word root v * word root w := by
  apply e.injective;
  rw [map_mul, transfer e H, transfer e H, transfer e H, ← map_mul];
  apply (eqLog _ _ (cword _) (constProd _ _ (cword v) (cword w))).mp;
  rw [logProd (cword v) (cword w), ← map_add, same];
  change tr (logP (pp (v + w))) = tr (logP (pp v) + logP (pp w));
  rw [computed, Matrix.mulVec_add]; funext j; rw [tr, coeff_add];
  change embed (M.mulVec v + M.mulVec w) j = tr (logP (pp v)) j + tr (logP (pp w)) j;
  rw [computed, computed]; dsimp only [embed]; split_ifs <;> simp

end
end RealUnits37
open RealUnits37 Polynomial Finset

/-- **The relation among seventeen real cyclotomic units modulo thirty-seven.**

Work in the cyclotomic residue ring $\mathbb F_{37}[Z]/(\Phi_{37}(Z))$, and write $z$ for
the image of $Z$. For $2\le k\le18$, take $h$ such that $2h\equiv1-k\pmod{37}$ and set
$u_k=(z^h(1+z+\cdots+z^{k-1}))^{36}$. The exponent map from the seventeen-dimensional
vector space over the residue field takes addition to multiplication and has image of size
$37^{16}$. Its kernel is the line generated by the vector, in order of increasing $k$,
$(34,1,26,10,16,10,9,7,12,9,34,26,12,33,33,7,1)$.
This is a relation in the residue ring, not among the units of the number field.

Source: Keith Conrad, [Kummer’s Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/kummer.pdf#page=6),
pp. 1 and 5–6, gives the cyclotomic units and the coefficient equations in the proof of
Theorem 7. The rank and explicit exponent relation at the irregular prime are derived here. -/
public theorem relation_among_real_cyclotomic_unit_residues_at_thirty_seven :
    let F := ZMod 37;
    let f := cyclotomic 37 F;
    let z := AdjoinRoot.root f;
    let u (i : Fin 17) :=
      let k := i.val + 2;
      (z ^ (((38 - k) * 19) % 37) * ∑ j ∈ range k, z ^ j) ^ 36
    let word (v : Fin 17 → F) := ∏ i, (u i) ^ (v i).val;
    let g : Fin 17 → F := ![34, 1, 26, 10, 16, 10, 9, 7, 12, 9, 34, 26, 12, 33, 33, 7, 1]
    (∀ i, IsUnit (u i)) ∧
      (∀ v w, word (v + w) = word v * word w) ∧
        Nat.card (Set.range word) = 37 ^ 16 ∧ ∀ v, word v = 1 ↔ ∃ a : F, v = a • g := by
  obtain ⟨e, H, X⟩ := iso; refine ⟨fun i ↦ ?_, homWord e H, cardTransfer e H, fun v ↦ ?_⟩
  · change IsUnit (unitsAt root i); apply (MulEquiv.isUnit_map e).mp;
    have T : e (unitsAt root i) = mk (gen i) := by simp [unitsAt, gen, circ, H]
    rw [T]; exact invertible (cg i)
  · change word root v = 1 ↔ _; rw [← e.injective.eq_iff, transfer e H, map_one];
    exact kerProd v

/-- **The missing coefficient in the logarithms of the real cyclotomic units.**

For $z$ a primitive cyclotomic generator reduced modulo 37, take the seventeen units
$(z^h(1+z+\cdots+z^{k-1}))^{36}$ with $2\le k\le18$ and $2h\equiv1-k\pmod{37}$.
In the coordinate $X=\log z$ their products have as logarithms precisely the even
polynomials $\sum_{i=1}^{17} b_i X^{2i}$ with $b_{16}=0$. Here logarithm means the finite
sum through degree 35. The coordinate ring is $\mathbb F_{37}[X]/X^{36}$, so these
polynomials represent different elements when their coefficients differ.

Source: Keith Conrad, [Kummer’s Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/kummer.pdf#page=6),
proof of Theorem 7 on pp. 5–6, computes the logarithm coefficient matrix. The image in the
cyclotomic residue ring at 37 is determined here. -/
public theorem finite_logarithms_of_real_cyclotomic_unit_residues_at_thirty_seven :
    let F := ZMod 37;
    let f := cyclotomic 37 F;
    let A := AdjoinRoot f;
    let z := AdjoinRoot.root f;
    let L (a : A) :=
      ∑ j ∈ range 35, algebraMap F A (((-1 : F) ^ j) / (j + 1 : F)) * (a - 1) ^ (j + 1)
    let u (i : Fin 17) :=
      let k := i.val + 2;
      (z ^ (((38 - k) * 19) % 37) * ∑ j ∈ range k, z ^ j) ^ 36;
    let Q (w : Fin 17 → F) := ∑ i, algebraMap F A (w i) * L z ^ (2 * (i.val + 1))
    (∃ e : A ≃ₐ[F] AdjoinRoot ((X : Polynomial F) ^ 36),
        e (L z) = AdjoinRoot.root ((X : Polynomial F) ^ 36)) ∧
      Set.range (fun v : Fin 17 → F ↦ L (∏ i, (u i) ^ (v i).val)) =
          Q '' {w : Fin 17 → F | w 15 = 0} ∧
        Function.Injective Q := by
  obtain ⟨e, H, X⟩ := iso; refine ⟨⟨e, X⟩, ?_, ?_⟩
  · ext b; constructor
    · rintro ⟨v, rfl⟩; use M.mulVec v;
      exact ⟨(matrixRange _).mp ⟨v, rfl⟩, ((logs v _ e H X).mpr rfl).symm⟩
    · rintro ⟨w, W, rfl⟩; obtain ⟨v, V⟩ := (matrixRange w).mpr W;
      exact ⟨v, (logs v w e H X).mpr V⟩
  · intro v w E; have T := congrArg e E;
    change e (evenP (lring root) v) = e (evenP (lring root) w) at T;
    have F (v : I → k) :
      e (evenP (lring root) v) = mk (∑ i, C (v i) * Polynomial.X ^ (RealUnits37.degree i)) :=
      by simp [evenP, X, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
    rw [F, F, same, evenVec, evenVec] at T; exact embinj T

end MetaMathlibExt
