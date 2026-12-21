/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientSixNineIdentity
public import MathlibExt.Combinatorics.Enumerative.Partition.Overpartition
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer

import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import all MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesOneDivF1F2Dissection
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
# Liang's congruences modulo 512 for overpartitions

We prove `overpartition_three_pow_congr_zero_mod_512` by extracting every third
coefficient of the reciprocal square theta series.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open PowerSeries

noncomputable section

local notation "E" => expand 3 (by decide : (3 : ℕ) ≠ 0)
local notation "S" => PowerSeries (ZMod 512)

private def theta := rescale (-1 : ℤ) squareThetaSeries
private def gen := Nat.Partition.genFun (fun _ _ ↦ (2 : ℤ))

private lemma invTheta : theta * gen = 1 := by
  have h := congrArg (rescale (-1 : ℤ))
    overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
  simpa [map_mul, rescale_rescale, theta, gen] using h

private lemma thetaEuler : theta * qEulerProduct 2 = qEulerProduct 1 ^ 2 := by
  rw [qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero,
    ← overpartition_genFun_mul_pentagonalSeries_sq, ← mul_assoc, ← show gen =
      Nat.Partition.genFun (fun _ _ ↦ (2 : ℤ)) from rfl, invTheta, one_mul]

private def tailSq := theta - E (E theta)

open scoped Classical in
private lemma thetaCoeff (n : ℕ) :
    coeff n theta = (-1 : ℤ) ^ n *
      (if n = 0 then 1 else if ∃ m : ℕ, m ^ 2 = n then 2 else 0) := by
  classical
  rw [theta, coeff_rescale, coeff_squareThetaSeries]
  by_cases hn : n = 0
  · simp [hn]
  have he : n ∈ (Finset.Icc 1 n).image (fun m : ℕ => m ^ 2) ↔ ∃ m : ℕ, m ^ 2 = n := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, _, h⟩ => ⟨m, h⟩, fun ⟨m, h⟩ =>
      ⟨m, Finset.mem_Icc.mpr ⟨by nlinarith [Nat.pos_of_ne_zero hn],
        by nlinarith [Nat.pos_of_ne_zero hn]⟩, h⟩⟩
  simp only [he]

private lemma sqMod (m : ℕ) : m ^ 2 % 3 = 0 ∨ m ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have : m % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases m % 3 <;> decide

private lemma tailSupport (n : ℕ) (hn : n % 3 ≠ 1) : coeff n tailSq = 0 := by
  classical
  rw [tailSq, map_sub, sub_eq_zero]
  by_cases hd : 9 ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [show 9 * k = 3 * (3 * k) by omega, coeff_expand_mul, coeff_expand_mul,
      thetaCoeff, thetaCoeff, ← mul_assoc, pow_mul, show (-1 : ℤ) ^ (3 * 3) = -1 by decide]
    have he : (∃ m : ℕ, m ^ 2 = 3 * 3 * k) ↔ ∃ m : ℕ, m ^ 2 = k := by
      constructor
      · rintro ⟨m, hm⟩
        have hd' : 3 ∣ m := Nat.prime_three.dvd_of_dvd_pow (by rw [hm]; exact ⟨3*k, by ring⟩)
        obtain ⟨j, rfl⟩ := hd'
        exact ⟨j, by nlinarith⟩
      · rintro ⟨m, rfl⟩
        exact ⟨3*m, by ring⟩
    simp only [he, Nat.mul_eq_zero]; norm_num
  · have hzero : coeff n (E (E theta)) = 0 := by
      rw [coeff_expand]
      split
      next h =>
        rw [coeff_expand_of_not_dvd _ _ _ (by omega)]
      next => rfl
    have hns : ¬ ∃ m : ℕ, m ^ 2 = n := by
      rintro ⟨m, rfl⟩
      have hm : 3 ∣ m := Nat.prime_three.dvd_of_dvd_pow
        (Nat.dvd_of_mod_eq_zero ((sqMod m).resolve_right hn))
      obtain ⟨j, rfl⟩ := hm
      exact hd ⟨j^2, by ring⟩
    rw [hzero, thetaCoeff, ite_eq_right (by omega), ite_eq_right hns, mul_zero]

private def tc := PowerSeries.map (Int.castRingHom ℂ) theta

private lemma normTheta (w : ℂ) (hp : IsPrimitiveRoot w 3) :
    tc * rescale w tc * rescale (w ^ 2) tc * E (E tc) = E tc ^ 4 := by
  have root (z : ℂ) (hz : IsPrimitiveRoot z 3) : z ^ 2 + z + 1 = 0 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      add_comm, add_left_comm, add_assoc] using hz.geom_sum_eq_zero (by decide)
  have hp2 := hp.pow_of_coprime 2 (by decide)
  have h1 := norm_f_one w (root w hp) hp.pow_eq_one
  have h2 := congrArg (expand 2 two_ne_zero)
    (norm_f_one (w ^ 2) (root _ hp2) hp2.pow_eq_one)
  have hr (z : ℂ) : rescale z (f 2) = expand 2 two_ne_zero (rescale (z ^ 2) (f 1)) := by
    rw [← expand_f 2 1 two_ne_zero one_ne_zero]
    exact rescale_expand z 2 two_ne_zero (f 1)
  simp only [map_mul, map_pow, expand_f 2 1 two_ne_zero one_ne_zero,
    expand_f 2 9 two_ne_zero (by decide), expand_f 2 3 two_ne_zero (by decide),
    ← hr w, ← hr (w ^ 2), Nat.reduceMul] at h2
  have ht : tc * f 2 = f 1 ^ 2 := by
    simpa only [tc, f, map_mul, map_pow] using congrArg (PowerSeries.map (Int.castRingHom ℂ))
      thetaEuler
  have ht3 := congrArg E ht
  have ht9 := congrArg E ht3
  simp only [map_mul, map_pow, expand_f 3 1 (by decide) one_ne_zero,
    expand_f 3 2 (by decide) two_ne_zero, expand_f 3 3 (by decide) (by decide),
    expand_f 3 6 (by decide) (by decide), Nat.reduceMul] at ht3 ht9
  have hu : IsUnit (f 6) := IsUnit.map _ (isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_qEulerProduct (by decide : 1 ≤ 6)]; exact isUnit_one))
  apply (hu.pow 4).mul_right_cancel
  calc
    _ = (tc * f 2) * rescale w (tc * f 2) * rescale (w ^ 2) (tc * f 2) *
        (E (E tc) * f 18) := by rw [← h2, map_mul, map_mul]; ring
    _ = (f 1 * rescale w (f 1) * rescale (w ^ 2) (f 1) * f 9) ^ 2 := by
      rw [ht, ht9, map_pow, map_pow]; ring
    _ = _ := by rw [h1, ← mul_pow, ht3]; ring

private lemma cubicTheta : (E (E theta) ^ 3 + tailSq ^ 3) * E (E theta) = E theta ^ 4 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hp : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hw : w ^ 2 + w + 1 = 0 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      add_comm, add_left_comm, add_assoc] using hp.geom_sum_eq_zero (by decide)
  let B := PowerSeries.map (Int.castRingHom ℂ) tailSq
  let A := E (E tc)
  have splitT : tc = A + B := by
    simp only [B, A, tc, tailSq, map_sub, map_expand, add_sub_cancel]
  have rot (z : ℂ) (hz : z ^ 3 = 1) : rescale z tc = A + C z * B := by
    rw [splitT, map_add]
    have ha : rescale z A = A := by
      rw [show A = E (E tc) from rfl, rescale_expand, hz, rescale_one, RingHom.id_apply]
    rw [ha]
    congr 1
    ext n
    rw [coeff_rescale, coeff_C_mul]
    by_cases hn : n % 3 = 1
    · rw [pow_eq_pow_of_modEq (show n ≡ 1 [MOD 3] from hn) hz, pow_one]
    · simp [B, coeff_map, tailSupport n hn]
  have h := normTheta w hp
  rw [rot w hp.pow_eq_one, rot _ (hp.pow_of_coprime 2 (by decide)).pow_eq_one, map_pow] at h
  change tc * (A + C w * B) * (A + C w ^ 2 * B) * A = _ at h
  have ⟨hC, hC3⟩ := C_cube_root w hw hp.pow_eq_one
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  simp only [map_mul, map_add, map_pow, map_expand]
  change (A ^ 3 + B ^ 3) * A = E tc ^ 4
  rw [← h, splitT]
  linear_combination -(A+B)*A^2*B*hC - (A+B)*A*B^2*hC3

private def red := PowerSeries.map (Int.castRingHom (ZMod 512))
private def t := red theta
private def p := red gen
private def q := E p
private def z := red tailSq * E q
private def d := (t * q) ^ 4 - 1

private lemma tp : t * p = 1 := by rw [t, p, ← map_mul, invTheta, map_one]

private lemma aq : E t * q = 1 := by rw [q, ← map_mul, tp, map_one]

private lemma zadd : 1 + z = t * E q := by
  have h : E (E t) * E q = 1 := by rw [← map_mul, aq, map_one]
  have he : red tailSq = t - E (E t) := by simp only [t, tailSq, red, map_sub, map_expand]
  rw [z, he, sub_mul, h]; ring

private lemma zcube : z ^ 3 = E d := by
  have h := congrArg red cubicTheta
  simp only [red, map_mul, map_add, map_pow, map_expand] at h
  change (E (E t) ^ 3 + red tailSq ^ 3) * E (E t) = E t ^ 4 at h
  have he : E (E t) * E q = 1 := by rw [← map_mul, aq, map_one]
  rw [d, map_sub, map_one, map_pow, map_mul, mul_pow, ← h, z, mul_pow]
  linear_combination -( (E (E t) * E q)^3 + (E (E t) * E q)^2 + E (E t) * E q + 1 +
    red tailSq ^ 3 * E q ^ 3) * he

private def U : S →+ S where
  toFun F := PowerSeries.mk fun n => coeff (3*n) F
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

private lemma ucoeff (F : S) (n : ℕ) : coeff n (U F) = coeff (3*n) F :=
  coeff_mk n (fun k => coeff (3*k) F)

private lemma ue (F : S) : U (E F) = F := by
  ext n
  rw [ucoeff, coeff_expand_mul]

private lemma umul (A F : S) : U (E A * F) = A * U F := by
  ext n
  rw [ucoeff, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (E A).coeff i * F.coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i * (U F).coeff j)]
  simp only [ucoeff]
  have hs : (Finset.range (n + 1)).image (3 * ·) ⊆ Finset.range (3 * n + 1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_expand_mul, Nat.mul_sub]
  · intro i hi hi'
    rw [coeff_expand_of_not_dvd _ _ _ (by
      rintro ⟨j, rfl⟩
      simp only [Finset.mem_range] at hi
      exact hi' (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)), zero_mul]

private def Supp (m r : ℕ) (F : S) := ∀ n, coeff n F ≠ 0 → n % m = r % m

private lemma supportMul {m r s : ℕ} {F G : S} (hf : Supp m r F) (hg : Supp m s G) :
    Supp m (r+s) (F*G) := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨i,j⟩, hij, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [← Finset.mem_antidiagonal.mp hij, Nat.add_mod, hf i (left_ne_zero_of_mul h),
    hg j (right_ne_zero_of_mul h), ← Nat.add_mod]

private lemma zs : Supp 3 1 z := by
  have hf : Supp 3 1 (red tailSq) := by
    intro n hn
    by_contra h
    exact hn (by simp [red, coeff_map, tailSupport n h])
  have hg : Supp 3 0 (E q) := by
    intro n hn
    by_contra h
    exact hn (coeff_expand_of_not_dvd _ _ _ (by omega))
  exact supportMul hf hg

private lemma uz : U z = 0 ∧ U (z ^ 2) = 0 := by
  have aux (r : ℕ) (hr : r % 3 ≠ 0) (F : S) (hf : Supp 3 r F) : U F = 0 := by
    ext n
    rw [ucoeff, map_zero]
    by_contra h
    exact hr (by rw [← hf _ h, Nat.mul_mod_right])
  exact ⟨aux 1 (by decide) z zs, by rw [sq]; exact aux 2 (by decide) _ (supportMul zs zs)⟩

private lemma splitTheta : ∃ a b : S, Supp 4 0 a ∧ Supp 8 1 b ∧ t = 1 + 2 * (a+b) := by
  classical
  let c (n : ℕ) : ZMod 512 :=
    if n ≠ 0 ∧ ∃ m : ℕ, m ^ 2 = n then (-1)^n else 0
  let a : S := PowerSeries.mk fun n => if n % 4 = 0 then c n else 0
  let b : S := PowerSeries.mk fun n => if n % 8 = 1 then c n else 0
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro n h
    by_contra hn
    exact h (by simp [a, show n % 4 ≠ 0 from hn])
  · intro n h
    by_contra hn
    exact h (by simp [b, show n % 8 ≠ 1 from hn])
  ext n
  rw [t, red, coeff_map, thetaCoeff, map_add, coeff_one, two_mul, map_add, map_add]
  by_cases hn : n = 0
  · simp [a, b, c, hn]
  by_cases hm : ∃ m : ℕ, m ^ 2 = n
  · have hr : n % 4 = 0 ∨ n % 8 = 1 := by
      obtain ⟨m, rfl⟩ := hm
      have h : m^2 % 8 = 0 ∨ m^2 % 8 = 1 ∨ m^2 % 8 = 4 := by
        rw [Nat.pow_mod]
        have := Nat.mod_lt m (by decide : 0 < 8)
        interval_cases m % 8 <;> decide
      omega
    rcases hr with h | h
    · simp [a,b,c,hn,hm,h,show n % 8 ≠ 1 by omega, mul_two]
    · simp [a,b,c,hn,hm,h,show n % 4 ≠ 0 by omega, mul_two]
  · simp [a,b,c,hn,hm]

private lemma zero512 : (512 : S) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (C : ZMod 512 →+* S) (by decide : (512 : ZMod 512) = 0)

private lemma nilD : d^3 = 0 ∧ 8 * d^2 = 0 := by
  obtain ⟨a,b,_,_,ht⟩ := splitTheta
  have he : red tailSq = t - E (E t) := by simp only [t, tailSq, red, map_sub, map_expand]
  have hz : z = 2 * ((a+b - E (E (a+b))) * E q) := by
    rw [z, he, ht]
    simp only [map_add, map_one, map_mul, map_ofNat]
    ring
  constructor
  · apply_fun E using (fun _ _ h => by simpa only [ue] using congrArg U h)
    rw [map_pow, map_zero, ← zcube, hz, ← pow_mul, mul_pow]
    norm_num
    rw [zero512, zero_mul]
  · apply_fun E using (fun _ _ h => by simpa only [ue] using congrArg U h)
    rw [map_mul, map_ofNat, map_pow, map_zero, ← zcube, hz, ← pow_mul, mul_pow, ← mul_assoc]
    norm_num
    rw [zero512, zero_mul]

private lemma cancelD (x y : S) (h : (1 + d) * x = (1 + d) * y) : x = y := by
  have h1 : (1-d+d^2)*(1+d) = 1 := by linear_combination nilD.1
  linear_combination (1-d+d^2)*h - (x-y)*h1

private lemma up : U p = q * (1-d+d^2) := by
  apply cancelD
  rw [← umul]
  have hp : E (1+d)*p = E q * (1-z+z^2) := by
    rw [map_add, map_one, ← zcube, show 1+z^3 = (1-z+z^2)*(1+z) by ring, zadd]
    linear_combination (1-z+z^2)*E q * tp
  rw [hp, umul, map_add, map_sub, uz.1, uz.2, sub_zero, add_zero,
    show U 1 = 1 by simpa using ue 1]
  linear_combination -q * nilD.1

private lemma transport (k : ℕ) : E ((1+d)^k) * (1+d)^k = (1+z)^(4*k) := by
  rw [map_pow, ← mul_pow, pow_mul]
  congr 1
  rw [d, add_sub_cancel, map_pow, map_mul, ← mul_pow, zadd]
  congr 1
  linear_combination t * E q * aq

private lemma posEven (k n : ℕ) (hn : 4 * k = n + 1) :
    (1+d)^k * U (p*(1+d)^k) = q * U ((1+z)^n) := by
  rw [← umul, ← umul, mul_left_comm, transport, hn, pow_succ, mul_comm _ (1+z),
    ← mul_assoc, zadd, ← mul_assoc, mul_comm p t, tp, one_mul]

private lemma posOdd (k : ℕ) :
    (1+d)^k * U (q*(1+d)^k) = p * U ((1+z)^(4*k)) := by
  rw [← umul, mul_left_comm, transport, q, umul]

private lemma extractPoly (a b c : S) :
    U (E a + E b * z + E c * z^2) = a := by
  rw [map_add, map_add, ue, umul, umul, uz.1, uz.2, mul_zero, mul_zero, add_zero, add_zero]

private lemma u3 : U ((1+z)^3) = 1+d := by
  rw [← extractPoly (1+d) 3 3]
  apply congrArg U
  simp only [map_add, map_one, map_ofNat, ← zcube]
  ring

private lemma u4 : U ((1+z)^4) = 1+4*d := by
  rw [← extractPoly (1+4*d) (4+d) 6]
  apply congrArg U
  simp only [map_add, map_mul, map_one, map_ofNat, ← zcube]
  ring

private lemma u8 : U ((1+z)^8) = 1+56*d+28*d^2 := by
  rw [← extractPoly (1+56*d+28*d^2) (8+70*d+8*d^2) (28+56*d+d^2)]
  apply congrArg U
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, ← zcube]
  ring

private lemma uTwice : U (U p) = p * (1 + 45 * d) := by
  have h4 := posOdd 1
  have h8 := posOdd 2
  rw [pow_one, show (4 : ℕ) * 1 = 4 by rfl, u4] at h4
  rw [show (4 : ℕ) * 2 = 8 by rfl, u8] at h8
  have he : U (U p) = U q + U q + U q -
      (U (q*(1+d)) + U (q*(1+d)) + U (q*(1+d))) + U (q*(1+d)^2) := by
    rw [up, ← map_add, ← map_add, ← map_add, ← map_add, ← map_sub, ← map_add]
    apply congrArg U
    ring
  rw [he, q, ue]
  apply cancelD
  apply cancelD
  change (1+d)*((1+d)*(p+p+p-(U (q*(1+d))+U (q*(1+d))+U (q*(1+d))) +
    U (q*(1+d)^2))) = _
  linear_combination -3*(1+d)*h4 + h8 - 9*p*nilD.2 - 45*p*nilD.1

private def evenSeq (a : ℤ) := p + (a : S) * (p*d)
private def oddSeq (a : ℤ) := q + (a : S) * (q - U p)

private lemma uscale (a : ℤ) (x : S) : U ((a : S)*x) = (a : S)*U x := by
  simp only [← zsmul_eq_mul, map_zsmul]

private lemma uEven (a : ℤ) : U (evenSeq a) = oddSeq (a - 1) := by
  have h := posEven 1 3 rfl
  rw [pow_one, u3, mul_comm q] at h
  have hd := cancelD _ _ h
  rw [mul_add, mul_one, map_add] at hd
  rw [evenSeq, oddSeq, map_add, uscale, Int.cast_sub, Int.cast_one]
  linear_combination (a : S)*hd

private lemma uOdd (a : ℤ) : U (oddSeq a) = evenSeq (-45 * a) := by
  rw [oddSeq, evenSeq, map_add, uscale, map_sub, uTwice, show U q = p from ue p]
  push_cast
  ring

private lemma eightSteps (a : ℤ) :
    U^[8] (evenSeq (8*a)) = evenSeq (8*(4100625*a-501435)) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, uEven, uOdd]
  congr 1
  ring

private lemma iterEven (α : ℕ) : ∃ a : ℤ, U^[8 * α] p = evenSeq (8*a) := by
  induction α with
  | zero => exact ⟨0, by simp [evenSeq]⟩
  | succ α ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨4100625*a-501435, ?_⟩
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ha, eightSteps]

private lemma iterOdd (α : ℕ) : ∃ a : ℤ, U^[8 * α + 7] p = oddSeq (8*a) := by
  obtain ⟨a, ha⟩ := iterEven α
  refine ⟨11143-91125*a, ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, ha]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, uEven, uOdd]
  congr 1
  ring

private lemma supportPow {m r : ℕ} {F : S} (hf : Supp m r F) (i : ℕ) :
    Supp m (i * r) (F ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, zero_mul]
    intro n hn
    by_cases h : n = 0
    · rw [h]
    · exact (hn (by simp [coeff_one, h])).elim
  | succ i ih =>
    rw [pow_succ, Nat.succ_mul]
    exact supportMul ih hf

-- Only three odd squares could give residue seven among the first five powers.
-- With one or two even squares the binomial coefficient supplies the missing factors of two.
private lemma seven (n : ℕ) (hn : n % 8 = 7) : coeff n (8 * p) = 0 := by
  obtain ⟨a,b,ha,hb,ht⟩ := splitTheta
  have hb' : Supp 4 1 b := by
    intro k hk
    have := hb k hk
    omega
  have h (i j : ℕ) (hj : j ≤ 5) (hi : j = 3 → i = 0) :
      coeff n (a^i*b^j) = 0 := by
    by_contra hne
    have hm := supportMul (supportPow ha i) (supportPow hb' j) n hne
    have hj3 : j = 3 := by omega
    rw [hi hj3, pow_zero, one_mul] at hne
    have := supportPow hb j n hne
    omega
  have hpoly : 8 * p =
    8 • (a^0*b^0) -
    (16 • (a^1*b^0) + 16 • (a^0*b^1)) +
    (32 • (a^2*b^0) + 64 • (a^1*b^1) + 32 • (a^0*b^2)) -
    (64 • (a^3*b^0) + 192 • (a^2*b^1) + 192 • (a^1*b^2) + 64 • (a^0*b^3)) +
    (128 • (a^4*b^0) + 512 • (a^3*b^1) + 768 • (a^2*b^2) + 128 • (a^0*b^4)) -
    (256 • (a^5*b^0) + 1280 • (a^4*b^1) + 2560 • (a^3*b^2) +
      1280 • (a^1*b^4) + 256 • (a^0*b^5)) := by
    have hp := tp
    rw [ht] at hp
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (8-16*(a+b)+32*(a+b)^2-64*(a+b)^3+128*(a+b)^4-256*(a+b)^5)*hp +
      ((a+b)^6*p+a*b^3-5*a^2*b^3)*zero512
  rw [hpoly]
  simp only [map_add, map_sub, map_nsmul]
  simp (disch := decide) only [h, smul_zero, add_zero, sub_zero]

private lemma iterCoeff (k n : ℕ) : coeff n (U^[k] p) = coeff (3 ^ k * n) p := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ucoeff, ih, pow_succ, mul_assoc]

private lemma result (α m : ℕ) (hm : ¬ 3 ∣ m) (hr : m % 8 = 5) :
    512 ∣ Nat.card (Nat.Overpartition (3 ^ (8 * α + 7) * m)) := by
  have hq : coeff m q = 0 := coeff_expand_of_not_dvd _ _ _ hm
  have hu : coeff m (8 * U p) = 0 := by
    rw [show 8 * U p = U (8*p) by
      simpa only [Int.cast_ofNat] using (uscale 8 p).symm, ucoeff]
    exact seven _ (by omega)
  have hcoeff (n : ℕ) : coeff n p = (Nat.card (Nat.Overpartition n) : ZMod 512) := by
    rw [p, red, coeff_map, gen, ← overpartition_card_eq_coeff_genFun]
    simp
  obtain ⟨a, ha⟩ := iterOdd α
  rw [← ZMod.natCast_eq_zero_iff, ← hcoeff, ← iterCoeff, ha, oddSeq]
  have hzero : coeff m (8 * (q - U p)) = 0 := by
    rw [mul_sub, map_sub, hu, sub_zero]
    simpa only [Int.cast_ofNat] using
      (show coeff m (((8 : ℤ) : S)*q) = 0 by rw [← zsmul_eq_mul, map_zsmul, hq, smul_zero])
  rw [map_add, hq, zero_add, Int.cast_mul, Int.cast_ofNat, mul_comm 8, mul_assoc,
    ← zsmul_eq_mul, map_zsmul, hzero, smul_zero]

end

end Helpers

/-- **Liang's congruences modulo 512 for overpartitions.** For all natural numbers $\alpha$ and $n$,
the number $\overline{p}(m)$ of overpartitions of $m$ satisfies
$\overline{p}(3^{8\alpha+7}(24n+5)) \equiv 0 \pmod{512}$ and
$\overline{p}(3^{8\alpha+7}(24n+13)) \equiv 0 \pmod{512}$.

Source: Xue Liang, *Congruences Modulo 512 for the Overpartition Function*, INTEGERS 25 (2025),
Article A76, Theorem 1 (`integers-2025-A76-thm-1`). -/
public theorem overpartition_three_pow_congr_zero_mod_512 (α n : ℕ) :
    512 ∣ Nat.card (Nat.Overpartition (3 ^ (8 * α + 7) * (24 * n + 5))) ∧
      512 ∣ Nat.card (Nat.Overpartition (3 ^ (8 * α + 7) * (24 * n + 13)))
    := by
  exact ⟨result α _ (by omega) (by omega), result α _ (by omega) (by omega)⟩

end

end MetaMathlibExt
