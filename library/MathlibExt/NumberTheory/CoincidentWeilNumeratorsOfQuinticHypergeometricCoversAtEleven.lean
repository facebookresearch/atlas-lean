/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Nine quintic covers at eleven
-/
namespace QuinticHypergeometricWeil
open Finset Polynomial
private abbrev K :=
  ZMod 11

private abbrev V :=
  Fin 11

private def shift (l : Fin 9) : K :=
  l.val + 2

private def val (e : Fin 4) (a b c x : K) : K :=
  if e = 0 then x
  else
    if e = 1 then x ^ 2 + c
    else if e = 2 then x ^ 3 + b * x + c else x ^ 4 + a * x ^ 2 + b * x + c

private def key (e : Fin 4) (a b c : V) : Prop :=
  (e.val ≥ 3 ∨ a = 0) ∧
    (e.val ≥ 2 ∨ b = 0) ∧
      (e.val ≥ 1 ∨ c = 0) ∧
        (e = 0 ∨ ∀ x : K, val e a.val b.val c.val x ≠ 0) ∧
          (e.val ≠ 3 ∨
            ∀ u v : K,
              let w : K := a.val + u ^ 2 - v
              u * (w - v) ≠ (b.val : K) ∨ v * w ≠ (c.val : K))

private instance instQuinticPlaceTest (e : Fin 4) (a b c : V) : Decidable (key e a b c) :=
  by unfold key; infer_instance

private lemma splitQ (a b c u v w : K) :
    (X ^ 4 + C a * X ^ 2 + C b * X + C c : K[X]) =
        (X ^ 2 + C u * X + C v) * (X ^ 2 - C u * X + C w) ↔
      a = v + w - u ^ 2 ∧ b = u * (w - v) ∧ c = v * w := by
  constructor
  · intro h; have h2 := congrArg (fun f : K[X] => f.coeff 2) h
    have h1 := congrArg (fun f : K[X] => f.coeff 1) h
    have h0 := congrArg (fun f : K[X] => f.coeff 0) h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_X_pow,
      Nat.reduceEqDiff, ↓reduceIte, coeff_mul, Nat.antidiagonal_succ, Nat.reduceAdd,
      zero_add, HasAntidiagonal.antidiagonal_zero, map_singleton,
      Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
      Nat.succ_eq_add_one, Function.Embedding.refl_apply, cons_eq_insert, map_insert,
      coeff_C, mul_ite, mul_one, mul_zero, mem_insert, Prod.mk.injEq, zero_ne_one,
      OfNat.ofNat_ne_one, and_self, mem_singleton, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero,
      or_self, not_false_eq_true, sum_insert, OfNat.one_ne_ofNat, one_ne_zero, sum_singleton,
      add_zero, coeff_X,  AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub,
      Pi.sub_apply, sub_zero, zero_sub, mul_neg, sub_self, one_mul] at h2 h1 h0
    exact ⟨by linear_combination h2, by linear_combination h1, by linear_combination h0⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp only [map_add, map_sub, map_mul, map_pow]; ring

private def good (e : Fin 4) (a b c : V) (l : Fin 9) (k : K) : Prop :=
  let F := val e a.val b.val c.val
  let x := F k
  let y := F (k + 1)
  let z := F (k + shift l)
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ (x * z = y ∨ x * z = -y)

private instance instQuinticSplitTest (e : Fin 4) (a b c : V) (l : Fin 9) (k : K) :
    Decidable (good e a b c l k) := by unfold good; infer_instance

private def fifth (x y z : K) : Prop :=
  ∃ h : K, h ≠ 0 ∧ h ^ 5 = x ^ 2 * y ^ 3 * z ^ 2

private lemma baseChar :
    ∀ x y z : K, fifth x y z ↔ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ (x * z = y ∨ x * z = -y) := by
  unfold fifth; decide +kernel

private def masks : Fin 4 → V → V → ℕ :=
  ![![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![570, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 240, 660, 612, 1170, 1290, 360, 1542, 1122, 780, 408],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 44, 592, 1048, 162, 770, 770, 162, 1048, 592, 44],
      ![448, 4, 1318, 1536, 152, 1856, 1856, 152, 1536, 1318, 4],
      ![1092, 80, 648, 194, 128, 546, 546, 128, 194, 648, 80],
      ![1344, 20, 1108, 710, 128, 296, 296, 128, 710, 1108, 20],
      ![388, 532, 66, 1024, 450, 1256, 1256, 450, 1024, 66, 532],
      ![1156, 420, 64, 1538, 348, 288, 288, 348, 1538, 64, 420],
      ![1156, 1792, 530, 304, 1032, 256, 256, 1032, 304, 530, 1792],
      ![388, 74, 64, 536, 84, 36, 36, 84, 536, 64, 74],
      ![1344, 4, 292, 768, 42, 22, 22, 42, 768, 292, 4],
      ![1092, 1936, 98, 1164, 136, 256, 256, 136, 1164, 98, 1936],
      ![448, 56, 130, 1024, 1568, 1160, 1160, 1568, 1024, 130, 56]]]

private def tab : Fin 4 → V → Fin 9 → ℕ :=
  ![![![4, 2, 0, 2, 2, 2, 3, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![6, 9, 8, 13, 9, 9, 10, 10, 19], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![92, 94, 90, 90, 84, 94, 98, 78, 104], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![76, 69, 56, 72, 57, 79, 63, 69, 60], ![63, 69, 62, 85, 75, 70, 78, 72, 77],
      ![64, 72, 53, 55, 64, 56, 62, 68, 62], ![74, 77, 75, 80, 63, 77, 79, 71, 71],
      ![72, 85, 64, 77, 78, 66, 58, 59, 73], ![74, 76, 69, 71, 86, 78, 75, 77, 75],
      ![74, 55, 63, 63, 65, 59, 49, 69, 55], ![67, 37, 52, 50, 59, 60, 69, 57, 53],
      ![66, 58, 66, 46, 64, 56, 59, 53, 46], ![52, 80, 68, 95, 67, 79, 80, 68, 76],
      ![58, 63, 76, 55, 53, 61, 56, 50, 58]]]

private def allowed (r : Fin 4) (a b c : V) : Bool :=
  (masks r a b).testBit c.val

private lemma keys (r : Fin 4) (a : V) :
    ∀ b c : V, allowed r a b c = true ↔ key r a b c := by
  fin_cases r <;> fin_cases a <;> decide +kernel

private def count (r : Fin 4) (a : V) (l : Fin 9) : ℕ :=
  ∑ b : V,
    ∑ c : V,
      if allowed r a b c then ((univ : Finset K).filter (good r a b c l)).card else 0

private lemma ct0u0 : ∀ l : Fin 9, count 0 0 l = tab 0 0 l := by decide +kernel

private lemma ct0u1 : ∀ l : Fin 9, count 0 1 l = tab 0 1 l := by decide +kernel

private lemma ct0u2 : ∀ l : Fin 9, count 0 2 l = tab 0 2 l := by decide +kernel

private lemma ct0u3 : ∀ l : Fin 9, count 0 3 l = tab 0 3 l := by decide +kernel

private lemma ct0u4 : ∀ l : Fin 9, count 0 4 l = tab 0 4 l := by decide +kernel

private lemma ct0u5 : ∀ l : Fin 9, count 0 5 l = tab 0 5 l := by decide +kernel

private lemma ct0u6 : ∀ l : Fin 9, count 0 6 l = tab 0 6 l := by decide +kernel

private lemma ct0u7 : ∀ l : Fin 9, count 0 7 l = tab 0 7 l := by decide +kernel

private lemma ct0u8 : ∀ l : Fin 9, count 0 8 l = tab 0 8 l := by decide +kernel

private lemma ct0u9 : ∀ l : Fin 9, count 0 9 l = tab 0 9 l := by decide +kernel

private lemma ct0u10 : ∀ l : Fin 9, count 0 10 l = tab 0 10 l := by decide +kernel

private lemma ct1u0 : ∀ l : Fin 9, count 1 0 l = tab 1 0 l := by decide +kernel

private lemma ct1u1 : ∀ l : Fin 9, count 1 1 l = tab 1 1 l := by decide +kernel

private lemma ct1u2 : ∀ l : Fin 9, count 1 2 l = tab 1 2 l := by decide +kernel

private lemma ct1u3 : ∀ l : Fin 9, count 1 3 l = tab 1 3 l := by decide +kernel

private lemma ct1u4 : ∀ l : Fin 9, count 1 4 l = tab 1 4 l := by decide +kernel

private lemma ct1u5 : ∀ l : Fin 9, count 1 5 l = tab 1 5 l := by decide +kernel

private lemma ct1u6 : ∀ l : Fin 9, count 1 6 l = tab 1 6 l := by decide +kernel

private lemma ct1u7 : ∀ l : Fin 9, count 1 7 l = tab 1 7 l := by decide +kernel

private lemma ct1u8 : ∀ l : Fin 9, count 1 8 l = tab 1 8 l := by decide +kernel

private lemma ct1u9 : ∀ l : Fin 9, count 1 9 l = tab 1 9 l := by decide +kernel

private lemma ct1u10 : ∀ l : Fin 9, count 1 10 l = tab 1 10 l := by decide +kernel

private lemma ct2u0 : ∀ l : Fin 9, count 2 0 l = tab 2 0 l := by decide +kernel

private lemma ct2u1 : ∀ l : Fin 9, count 2 1 l = tab 2 1 l := by decide +kernel

private lemma ct2u2 : ∀ l : Fin 9, count 2 2 l = tab 2 2 l := by decide +kernel

private lemma ct2u3 : ∀ l : Fin 9, count 2 3 l = tab 2 3 l := by decide +kernel

private lemma ct2u4 : ∀ l : Fin 9, count 2 4 l = tab 2 4 l := by decide +kernel

private lemma ct2u5 : ∀ l : Fin 9, count 2 5 l = tab 2 5 l := by decide +kernel

private lemma ct2u6 : ∀ l : Fin 9, count 2 6 l = tab 2 6 l := by decide +kernel

private lemma ct2u7 : ∀ l : Fin 9, count 2 7 l = tab 2 7 l := by decide +kernel

private lemma ct2u8 : ∀ l : Fin 9, count 2 8 l = tab 2 8 l := by decide +kernel

private lemma ct2u9 : ∀ l : Fin 9, count 2 9 l = tab 2 9 l := by decide +kernel

private lemma ct2u10 : ∀ l : Fin 9, count 2 10 l = tab 2 10 l := by decide +kernel

private lemma ct3u0 : ∀ l : Fin 9, count 3 0 l = tab 3 0 l := by decide +kernel

private lemma ct3u1 : ∀ l : Fin 9, count 3 1 l = tab 3 1 l := by decide +kernel

private lemma ct3u2 : ∀ l : Fin 9, count 3 2 l = tab 3 2 l := by decide +kernel

private lemma ct3u3 : ∀ l : Fin 9, count 3 3 l = tab 3 3 l := by decide +kernel

private lemma ct3u4 : ∀ l : Fin 9, count 3 4 l = tab 3 4 l := by decide +kernel

private lemma ct3u5 : ∀ l : Fin 9, count 3 5 l = tab 3 5 l := by decide +kernel

private lemma ct3u6 : ∀ l : Fin 9, count 3 6 l = tab 3 6 l := by decide +kernel

private lemma ct3u7 : ∀ l : Fin 9, count 3 7 l = tab 3 7 l := by decide +kernel

private lemma ct3u8 : ∀ l : Fin 9, count 3 8 l = tab 3 8 l := by decide +kernel

private lemma ct3u9 : ∀ l : Fin 9, count 3 9 l = tab 3 9 l := by decide +kernel

private lemma ct3u10 : ∀ l : Fin 9, count 3 10 l = tab 3 10 l := by decide +kernel

private lemma ct (r : Fin 4) (a : V) : ∀ l : Fin 9, count r a l = tab r a l := by
  fin_cases r <;> fin_cases a
  · exact ct0u0
  · exact ct0u1
  · exact ct0u2
  · exact ct0u3
  · exact ct0u4
  · exact ct0u5
  · exact ct0u6
  · exact ct0u7
  · exact ct0u8
  · exact ct0u9
  · exact ct0u10
  · exact ct1u0
  · exact ct1u1
  · exact ct1u2
  · exact ct1u3
  · exact ct1u4
  · exact ct1u5
  · exact ct1u6
  · exact ct1u7
  · exact ct1u8
  · exact ct1u9
  · exact ct1u10
  · exact ct2u0
  · exact ct2u1
  · exact ct2u2
  · exact ct2u3
  · exact ct2u4
  · exact ct2u5
  · exact ct2u6
  · exact ct2u7
  · exact ct2u8
  · exact ct2u9
  · exact ct2u10
  · exact ct3u0
  · exact ct3u1
  · exact ct3u2
  · exact ct3u3
  · exact ct3u4
  · exact ct3u5
  · exact ct3u6
  · exact ct3u7
  · exact ct3u8
  · exact ct3u9
  · exact ct3u10

private def counts : Fin 9 → Fin 4 → ℕ :=
  ![![24, 84, 1404, 14884], ![14, 104, 1424, 14924], ![4, 84, 1354, 14164],
    ![14, 144, 1364, 15124], ![14, 104, 1274, 14724], ![14, 104, 1424, 14924],
    ![19, 119, 1489, 14679], ![4, 104, 1174, 14364], ![4, 194, 1564, 14314]]

private def coeffs : Fin 9 → Fin 9 → ℤ :=
  ![![1, 12, 53, 84, 25, 924, 6413, 15972, 14641],
    ![1, 2, -7, 14, 155, 154, -847, 2662, 14641],
    ![1, -8, 13, 74, -435, 814, 1573, -10648, 14641],
    ![1, 2, 13, 34, 225, 374, 1573, 2662, 14641],
    ![1, 2, -7, -36, 5, -396, -847, 2662, 14641],
    ![1, 2, -7, 14, 155, 154, -847, 2662, 14641],
    ![1, 7, 23, 99, 440, 1089, 2783, 9317, 14641],
    ![1, -8, 23, -66, 275, -726, 2783, -10648, 14641],
    ![1, -8, 68, -296, 1270, -3256, 8228, -10648, 14641]]

private def nc (l : Fin 9) (d : Fin 4) : ℕ :=
  4 +
    5 * ∑ e : Fin 4, if e.val + 1 ∣ d.val + 1 then (e.val + 1) * ∑ a : V, tab e a l else 0

private lemma counted : ∀ l : Fin 9, ∀ d : Fin 4, nc l d = counts l d := by decide +kernel

private def c (l : Fin 9) (i : ℕ) : ℤ :=
  if hi : i < 9 then coeffs l ⟨i, hi⟩ else 0

private def power (l : Fin 9) (i : Fin 4) : ℤ :=
  11 ^ (i.val + 1) + 1 - counts l i

private lemma numerical :
    (∀ l : Fin 9,
        c l 0 = 1 ∧
          c l 8 = 14641 ∧
            (∀ i : Fin 4,
                (i.val + 1 : ℕ) * c l (i.val + 1) +
                    ∑ j ∈ range (i.val + 1),
                      c l j * power l ⟨i.val - j, by have := i.isLt; omega⟩ =
                  0) ∧
              ∀ i : Fin 4, c l (8 - i.val) = 11 ^ (4 - i.val) * c l i.val) ∧
      (∀ l m : Fin 9,
        (coeffs l = coeffs m) ↔ l = m ∨ (l = 1 ∧ m = 5) ∨ (l = 5 ∧ m = 1)) :=
  by decide +kernel

private noncomputable def poly (l : Fin 9) : ℚ[X] :=
  ∑ j : Fin 9, monomial j.val ((coeffs l j : ℤ) : ℚ)

private lemma pc (l : Fin 9) (i : ℕ) : (poly l).coeff i = (c l i : ℚ) := by
  unfold poly; rw [finsetSum_coeff]; simp only [coeff_monomial_apply]; by_cases hi : i < 9
  · let j : Fin 9 := ⟨i, hi⟩
    have e (k : Fin 9) : k.val = i ↔ k = j :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [e, sum_ite_eq', mem_univ, ↓reduceIte, c, hi, j, ↓reduceDIte]
  · have ne (k : Fin 9) : k.val ≠ i := by have := k.isLt; omega
    simp [ne, c, hi]

private lemma peq (l m : Fin 9) : poly l = poly m ↔ coeffs l = coeffs m := by
  constructor
  · intro e; funext i; have h := congrArg (fun f : ℚ[X] => f.coeff i.val) e
    simpa [pc, c, i.isLt] using h
  · intro e; simp [poly, e]

private def candidate : Fin 9 → Fin 5 → ℚ :=
  ![![1, 6, (17 / 2), -9, (243 / 8)], ![1, 1, -4, 11, (117 / 2)],
    ![1, -4, (-3 / 2), 31, (-757 / 8)], ![1, 1, 6, 11, (167 / 2)],
    ![1, 1, -4, -14, (17 / 2)], ![1, 1, -4, 11, (117 / 2)],
    ![1, (7 / 2), (43 / 8), (491 / 16), (12563 / 128)], ![1, -4, (7 / 2), -19, (443 / 8)],
    ![1, -4, 26, -44, 121]]

private def taylor (l : Fin 9) (k : ℕ) : ℚ :=
  if h : k < 5 then candidate l ⟨k, h⟩ else 0

private lemma needed :
    (∀ l : Fin 9,
        taylor l 0 = 1 ∧
          ∀ k : Fin 5,
            (c l k.val : ℚ) =
              ∑ i ∈ range (k.val + 1), taylor l i * taylor l (k.val - i)) ∧
      (∀ l : Fin 9, taylor l 4 * taylor l 4 = 14641 ↔ l = 8) :=
  by decide +kernel

private lemma degP (l : Fin 9) : (poly l).natDegree = 8 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr; intro n hn
    simp [pc, c, show ¬n < 9 by omega]
  · rw [pc, (numerical.1 l).2.1]; norm_num

private lemma rootTest (l : Fin 9) (v : ℚ[X]) (eq : poly l = v * v) (h0 : v.coeff 0 = 1) :
    l = 8 := by
  have nz : v ≠ 0 := by intro h; rw [h] at h0; norm_num at h0
  have deg := degP l; rw [eq, natDegree_mul nz nz] at deg
  have d : v.natDegree = 4 := by omega
  have he (k : ℕ) : (c l k : ℚ) = ∑ i ∈ range (k + 1), v.coeff i * v.coeff (k - i) := by
    rw [← pc, eq, coeff_mul]
    exact
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => v.coeff a * v.coeff b) k
  have low (k : ℕ) (hk : k < 5) : v.coeff k = taylor l k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hz : k = 0
      · subst k; exact h0.trans (needed.1 l).1.symm
      have pos : 0 < k := by omega
      have A := he k; have B := (needed.1 l).2 ⟨k, hk⟩
      change (c l k : ℚ) = ∑ i ∈ range (k + 1), taylor l i * taylor l (k - i) at B
      have C := A.symm.trans B
      rw [sum_range_succ, sum_range_succ, Nat.sub_self, h0, (needed.1 l).1, mul_one,
        mul_one] at C
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      rw [sum_range_succ', sum_range_succ', h0, (needed.1 l).1, Nat.sub_zero, one_mul,
        one_mul] at C
      have z :
        (∑ i ∈ range j, v.coeff (i + 1) * v.coeff (j + 1 - (i + 1))) =
          ∑ i ∈ range j, taylor l (i + 1) * taylor l (j + 1 - (i + 1)) := by
        apply sum_congr rfl; intro i hi; have := mem_range.mp hi
        rw [ih (i + 1) (by omega) (by omega), ih (j + 1 - (i + 1)) (by omega) (by omega)]
      rw [z] at C; linarith
  have top : ((poly l).leadingCoeff : ℚ) = 14641 := by
    rw [leadingCoeff, degP, pc, (numerical.1 l).2.1]; norm_num
  rw [eq, leadingCoeff_mul, leadingCoeff, d, low 4 (by decide)] at top
  exact (needed.2 l).mp top

private lemma exceptional :
    poly 8 = (1 - 2 * X + 11 * X ^ 2) ^ 4 ∧
      poly 1 =
        (1 - 9 * X + 41 * X ^ 2 - 99 * X ^ 3 + 121 * X ^ 4) *
          (1 + 11 * X + 51 * X ^ 2 + 121 * X ^ 3 + 121 * X ^ 4) := by
  constructor <;>
      norm_num [poly, coeffs, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial] <;>
    ring

private lemma square (l : Fin 9) : IsSquare (poly l) ↔ l = 8 := by
  constructor
  · rintro ⟨v, h⟩; have e := congrArg (fun f : ℚ[X] => f.coeff 0) h
    rw [pc, (numerical.1 l).1, Int.cast_one, mul_coeff_zero] at e
    rcases mul_self_eq_one_iff.mp e.symm with h0 | h0
    · exact rootTest l v h h0
    · exact rootTest l (-v) (by simpa using h) (by simp [h0])
  · rintro rfl; rw [exceptional.1]; exact ⟨(1 - 2 * X + 11 * X ^ 2) ^ 2, by ring⟩

/-- **Coincident Weil numerators of nine quintic covers at eleven.**
Let $C_\lambda$ be the smooth projective model of
$$w^5=u^2(u-1)^3(u-\lambda)^2,$$
where $\lambda$ runs from two to ten in $\mathbf F_{11}$. There are eight
Weil numerators. The only distinct parameters giving the same numerator are
three and seven, with common polynomial
$$(1-9T+41T^2-99T^3+121T^4)(1+11T+51T^2+121T^3+121T^4).$$
Only the numerator at ten is a square in $\mathbf Q[T]$. It is the fourth
power of $1-2T+11T^2$, and its counts in degrees one through four are
$4,194,1564,14314$.

The four branch points each contribute one. At a closed point of degree $e$
with monic polynomial $g$ coprime to the three finite branch factors, the
residue-field norm tests whether the right-hand side is a fifth power.
For $e\mid d\le4$, raising the norm to $d/e$ does not change this test,
since $d/e$ is prime to five. The split condition is
$g(0)g(\lambda)=\pm g(1)$; a split point contributes $5e$. Translation
removes the coefficient of degree $e-1$ uniquely, since $e<11$. In degrees
two and three one excludes linear factors. In degree four one also excludes
a product of two monic quadratics. Newton identities and genus-four
reciprocity determine the numerator from the four counts.

Source: Paula Tretkoff, [Transcendence of special values of modular and hypergeometric functions](https://swc-math.github.io/aws/2008/08TretkoffNotes.pdf#page=4),
Lecture I, Part 4, p. 4. The family with weights $2/5,3/5,2/5,3/5$ and its
genus are from the lecture. The finite-field counts and comparisons are
derived here; no characteristic-zero isogeny is assumed over the prime field. -/
public theorem coincident_weil_numerators_of_quintic_hypergeometric_covers_at_eleven :
    let K := ZMod 11
    let F (e : Fin 4) (a b c x : K) :=
      if e = 0 then x
      else
        if e = 1 then x ^ 2 + c
        else if e = 2 then x ^ 3 + b * x + c else x ^ 4 + a * x ^ 2 + b * x + c
    (∀ x y z : K,
        (∃ h : K, h ≠ 0 ∧ h ^ 5 = x ^ 2 * y ^ 3 * z ^ 2) ↔
          x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ (x * z = y ∨ x * z = -y)) ∧
      (∀ a b c u v w : K,
          (X ^ 4 + C a * X ^ 2 + C b * X + C c : K[X]) =
              (X ^ 2 + C u * X + C v) * (X ^ 2 - C u * X + C w) ↔
            a = v + w - u ^ 2 ∧ b = u * (w - v) ∧ c = v * w) ∧
        ∃ ok : Fin 4 → Fin 11 → Fin 11 → Fin 11 → Bool,
          (∀ e a b c,
              ok e a b c = true ↔
                (e.val ≥ 3 ∨ a = 0) ∧
                  (e.val ≥ 2 ∨ b = 0) ∧
                    (e.val ≥ 1 ∨ c = 0) ∧
                      (e = 0 ∨ ∀ x : K, F e a.val b.val c.val x ≠ 0) ∧
                        (e.val ≠ 3 ∨
                          ∀ u v : K,
                            let w : K := a.val + u ^ 2 - v
                            u * (w - v) ≠ (b.val : K) ∨ v * w ≠ (c.val : K))) ∧
            let H (e : Fin 4) (l : Fin 9) : ℕ :=
              ∑ a : Fin 11,
                ∑ b : Fin 11,
                  ∑ c : Fin 11,
                    if ok e a b c then
                      ((univ : Finset K).filter fun k =>
                          let g := F e a.val b.val c.val
                          let x := g k
                          let y := g (k + 1)
                          let z := g (k + ((l.val : K) + 2))
                          x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ (x * z = y ∨ x * z = -y)).card
                    else 0
            let N (l : Fin 9) (d : Fin 4) : ℕ :=
              4 +
                5 * ∑ e : Fin 4, if e.val + 1 ∣ d.val + 1 then (e.val + 1) * H e l else 0
            ∃ A : Fin 9 → ℕ → ℤ,
              ∃ P : Fin 9 → ℚ[X],
                (∀ l j, (P l).coeff j = (A l j : ℚ)) ∧
                  (∀ l,
                      A l 0 = 1 ∧
                        A l 8 = 14641 ∧
                          (∀ i : Fin 4,
                              (i.val + 1 : ℕ) * A l (i.val + 1) +
                                  (∑ j ∈ range (i.val + 1),
                                    A l j *
                                      (11 ^ (i.val - j + 1) + 1 -
                                        (N l ⟨i.val - j, by have := i.isLt; omega⟩ :
                                          ℤ))) =
                                0) ∧
                            ∀ i : Fin 4, A l (8 - i.val) = 11 ^ (4 - i.val) * A l i.val) ∧
                    (∀ l m : Fin 9,
                        P l = P m ↔ l = m ∨ (l = 1 ∧ m = 5) ∨ (l = 5 ∧ m = 1)) ∧
                      (∀ l, IsSquare (P l) ↔ l = 8) ∧
                        P 8 = (1 - 2 * X + 11 * X ^ 2) ^ 4 ∧
                          P 1 =
                              (1 - 9 * X + 41 * X ^ 2 - 99 * X ^ 3 + 121 * X ^ 4) *
                                (1 + 11 * X + 51 * X ^ 2 + 121 * X ^ 3 + 121 * X ^ 4) ∧
                            N 8 = ![4, 194, 1564, 14314] := by
  intro K F; refine ⟨baseChar, splitQ, allowed, keys, ?_⟩; intro H N
  have hs (e : Fin 4) (l : Fin 9) : H e l = ∑ a : V, tab e a l := by
    change (∑ a : V, count e a l) = _; simp only [ct]
  have hn (l : Fin 9) (d : Fin 4) : N l d = counts l d := by
    change
      4 + 5 * (∑ e : Fin 4, if e.val + 1 ∣ d.val + 1 then (e.val + 1) * H e l else 0) = _
    simp only [hs]; exact counted l d
  refine
    ⟨c, poly, pc, ?_, fun l m => (peq l m).trans (numerical.2 l m), square, exceptional.1,
      exceptional.2, ?_⟩
  · intro l; simp only [hn]; exact numerical.1 l
  · funext d; rw [hn]; fin_cases d <;> rfl


end QuinticHypergeometricWeil
