/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Seven is the least progression-free radix for two maximal Behrend shells -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def digits (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 5 → ℕ :=
  ![x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.1.val, x.2.2.2.2.val]

private def rad (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℕ :=
  x.1.val ^ 2 + x.2.1.val ^ 2 + x.2.2.1.val ^ 2 + x.2.2.2.1.val ^ 2 + x.2.2.2.2.val ^ 2

private def value (b : ℕ) (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℕ :=
  Nat.ofDigits b (List.ofFn (digits x))

private def shell (r : ℕ) : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  univ.filter (fun x ↦ rad x = r)

private def S (r b : ℕ) : Finset ℕ :=
  (shell r).image (value b)

private def aps (V : Finset ℕ) : ℕ :=
  ((V ×ˢ V).filter (fun p ↦ p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ V)).card

private def radii : Fin 2 → ℕ :=
  ![14, 18]

private def sz : Fin 2 → Fin 6 → ℕ :=
  ![![42, 64, 70, 70, 70, 70], ![45, 65, 70, 70, 70, 70]]

private def apn : Fin 2 → Fin 6 → ℕ :=
  ![![295, 427, 120, 68, 18, 0], ![382, 417, 162, 61, 6, 0]]

private abbrev T :=
  Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4

private theorem top (r : ℕ) : (shell r).card ≤ 70 ∧ ((shell r).card = 70 ↔ r = 14 ∨ r = 18) := by
  by_cases h : r ≤ 45
  · exact
      (by decide +kernel :
          ∀ i : Fin 46,
            (shell i.val).card ≤ 70 ∧ ((shell i.val).card = 70 ↔ i.val = 14 ∨ i.val = 18))
        ⟨r, by omega⟩
  · have mx : ∀ x : T, rad x ≤ 45 := by decide +kernel
    have e : shell r = ∅ := by apply filter_eq_empty_iff.mpr; intro x _; have t := mx x; omega
    rw [e, card_empty]; omega

private theorem len (x : T) (j : Fin 5) : digits x j ≤ 3 :=
  (by decide +kernel : ∀ x : T, ∀ j : Fin 5, digits x j ≤ 3) x j

private theorem dbl {n : ℕ} (b : ℕ) (a c : Fin n → ℕ) :
    Nat.ofDigits b (List.ofFn (fun j ↦ a j + c j)) =
      Nat.ofDigits b (List.ofFn a) + Nat.ofDigits b (List.ofFn c) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, Nat.ofDigits_cons]; rw [ih]; ring

private theorem midpoint {b : ℕ} (hb : 7 ≤ b) (x y z : T)
    (eq : value b x + value b z = value b y + value b y) :
    ∀ j : Fin 5, digits x j + digits z j = digits y j + digits y j := by
  unfold value at eq; rw [← dbl, ← dbl] at eq;
  apply
    congrFun <| List.ofFn_inj.mp <| Nat.ofDigits_inj_of_len_eq (by omega) (by simp) ?_ ?_ eq
  · intro n hn; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn; have x1 := len x j;
    have z1 := len z j; omega
  · intro n hn; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn; have y1 := len y j; omega

private theorem strict (r b : ℕ) (hb : 7 ≤ b) : aps (S r b) = 0 := by
  apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro ⟨u, v⟩ h uv;
  obtain ⟨hu, hv⟩ := mem_product.mp h; obtain ⟨x, hx, rfl⟩ := mem_image.mp hu;
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv; obtain ⟨z, hz, ec⟩ := mem_image.mp uv.2
  have c := midpoint hb x y z (by have lt := uv.1; change value b x < value b y at lt; omega)
  have a := (mem_filter.mp hx).2; have d := (mem_filter.mp hy).2;
  have e := (mem_filter.mp hz).2
  have one (j : Fin 5) :
    (digits x j : ℤ) ^ 2 + (digits z j : ℤ) ^ 2 - 2 * (digits y j : ℤ) ^ 2 =
      2 * ((digits x j : ℤ) - (digits y j : ℤ)) ^ 2 := by
    have t0 := c j
    have t : (digits x j : ℤ) + (digits z j : ℤ) = (digits y j : ℤ) + (digits y j : ℤ) := by
      exact_mod_cast t0
    linear_combination t * ((digits z j : ℤ) - (digits x j : ℤ) + 2 * (digits y j : ℤ))
  have radix (q : T) : ∑ i : Fin 5, (digits q i : ℤ) ^ 2 = (rad q : ℤ) := by
    simp [digits, rad, Fin.sum_univ_succ, add_assoc]
  have allsq : (∑ j : Fin 5, 2 * ((digits x j : ℤ) - (digits y j : ℤ)) ^ 2) = 0 := by
    simp_rw [← one];
    rw [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, radix, radix, radix, a, d, e];
    ring
  have n0 (j : Fin 5) : ((digits x j : ℤ) - (digits y j : ℤ)) ^ 2 = 0 := by
    have h :=
      Finset.single_le_sum (f := fun j : Fin 5 ↦
        2 * ((digits x j : ℤ) - (digits y j : ℤ)) ^ 2) (fun i _ ↦ by
    positivity) (mem_univ j)
    rw [allsq] at h; nlinarith [sq_nonneg ((digits x j : ℤ) - (digits y j : ℤ))]
  have ed : digits x = digits y := by
    funext j; have a := sq_eq_zero_iff.mp (n0 j)
    exact_mod_cast sub_eq_zero.mp a
  have vv : value b x = value b y :=
    congrArg (fun f : Fin 5 → ℕ ↦ Nat.ofDigits b (List.ofFn f)) ed;
  exact (ne_of_lt uv.1) vv

private def points : Fin 2 → Finset T :=
  ![{(0, 0, 1, 2, 3), (0, 0, 1, 3, 2), (0, 0, 2, 1, 3), (0, 0, 2, 3, 1), (0, 0, 3, 1, 2),
      (0, 0, 3, 2, 1), (0, 1, 0, 2, 3), (0, 1, 0, 3, 2), (0, 1, 2, 0, 3), (0, 1, 2, 3, 0),
      (0, 1, 3, 0, 2), (0, 1, 3, 2, 0), (0, 2, 0, 1, 3), (0, 2, 0, 3, 1), (0, 2, 1, 0, 3),
      (0, 2, 1, 3, 0), (0, 2, 3, 0, 1), (0, 2, 3, 1, 0), (0, 3, 0, 1, 2), (0, 3, 0, 2, 1),
      (0, 3, 1, 0, 2), (0, 3, 1, 2, 0), (0, 3, 2, 0, 1), (0, 3, 2, 1, 0), (1, 0, 0, 2, 3),
      (1, 0, 0, 3, 2), (1, 0, 2, 0, 3), (1, 0, 2, 3, 0), (1, 0, 3, 0, 2), (1, 0, 3, 2, 0),
      (1, 1, 2, 2, 2), (1, 2, 0, 0, 3), (1, 2, 0, 3, 0), (1, 2, 1, 2, 2), (1, 2, 2, 1, 2),
      (1, 2, 2, 2, 1), (1, 2, 3, 0, 0), (1, 3, 0, 0, 2), (1, 3, 0, 2, 0), (1, 3, 2, 0, 0),
      (2, 0, 0, 1, 3), (2, 0, 0, 3, 1), (2, 0, 1, 0, 3), (2, 0, 1, 3, 0), (2, 0, 3, 0, 1),
      (2, 0, 3, 1, 0), (2, 1, 0, 0, 3), (2, 1, 0, 3, 0), (2, 1, 1, 2, 2), (2, 1, 2, 1, 2),
      (2, 1, 2, 2, 1), (2, 1, 3, 0, 0), (2, 2, 1, 1, 2), (2, 2, 1, 2, 1), (2, 2, 2, 1, 1),
      (2, 3, 0, 0, 1), (2, 3, 0, 1, 0), (2, 3, 1, 0, 0), (3, 0, 0, 1, 2), (3, 0, 0, 2, 1),
      (3, 0, 1, 0, 2), (3, 0, 1, 2, 0), (3, 0, 2, 0, 1), (3, 0, 2, 1, 0), (3, 1, 0, 0, 2),
      (3, 1, 0, 2, 0), (3, 1, 2, 0, 0), (3, 2, 0, 0, 1), (3, 2, 0, 1, 0), (3, 2, 1, 0, 0)},
    {(0, 0, 0, 3, 3), (0, 0, 3, 0, 3), (0, 0, 3, 3, 0), (0, 1, 2, 2, 3), (0, 1, 2, 3, 2),
      (0, 1, 3, 2, 2), (0, 2, 1, 2, 3), (0, 2, 1, 3, 2), (0, 2, 2, 1, 3), (0, 2, 2, 3, 1),
      (0, 2, 3, 1, 2), (0, 2, 3, 2, 1), (0, 3, 0, 0, 3), (0, 3, 0, 3, 0), (0, 3, 1, 2, 2),
      (0, 3, 2, 1, 2), (0, 3, 2, 2, 1), (0, 3, 3, 0, 0), (1, 0, 2, 2, 3), (1, 0, 2, 3, 2),
      (1, 0, 3, 2, 2), (1, 2, 0, 2, 3), (1, 2, 0, 3, 2), (1, 2, 2, 0, 3), (1, 2, 2, 3, 0),
      (1, 2, 3, 0, 2), (1, 2, 3, 2, 0), (1, 3, 0, 2, 2), (1, 3, 2, 0, 2), (1, 3, 2, 2, 0),
      (2, 0, 1, 2, 3), (2, 0, 1, 3, 2), (2, 0, 2, 1, 3), (2, 0, 2, 3, 1), (2, 0, 3, 1, 2),
      (2, 0, 3, 2, 1), (2, 1, 0, 2, 3), (2, 1, 0, 3, 2), (2, 1, 2, 0, 3), (2, 1, 2, 3, 0),
      (2, 1, 3, 0, 2), (2, 1, 3, 2, 0), (2, 2, 0, 1, 3), (2, 2, 0, 3, 1), (2, 2, 1, 0, 3),
      (2, 2, 1, 3, 0), (2, 2, 3, 0, 1), (2, 2, 3, 1, 0), (2, 3, 0, 1, 2), (2, 3, 0, 2, 1),
      (2, 3, 1, 0, 2), (2, 3, 1, 2, 0), (2, 3, 2, 0, 1), (2, 3, 2, 1, 0), (3, 0, 0, 0, 3),
      (3, 0, 0, 3, 0), (3, 0, 1, 2, 2), (3, 0, 2, 1, 2), (3, 0, 2, 2, 1), (3, 0, 3, 0, 0),
      (3, 1, 0, 2, 2), (3, 1, 2, 0, 2), (3, 1, 2, 2, 0), (3, 2, 0, 1, 2), (3, 2, 0, 2, 1),
      (3, 2, 1, 0, 2), (3, 2, 1, 2, 0), (3, 2, 2, 0, 1), (3, 2, 2, 1, 0), (3, 3, 0, 0, 0)}]

private theorem pointsOK (i : Fin 2) : shell (radii i) = points i := by
  revert i
  decide +kernel

private def images : Fin 2 → Fin 6 → Finset ℕ :=
  ![![{ 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 37,
        38, 39, 42, 43, 44, 45, 46, 48, 50, 52, 53, 54, 56, 57, 58, 59, 60, 64, 65, 66, 68 },
      { 18, 20, 24, 28, 32, 34, 36, 38, 48, 54, 56, 60, 64, 66, 72, 82, 84, 86, 88, 90, 92,
        96, 100, 102, 108, 110, 114, 134, 138, 144, 152, 158, 160, 162, 164, 168, 172, 174,
        180, 190, 192, 198, 206, 212, 214, 216, 230, 232, 238, 244, 246, 248, 250, 252, 254,
        258, 262, 264, 272, 276, 288, 298, 300, 306 },
      { 27, 30, 39, 45, 54, 57, 75, 78, 99, 108, 114, 120, 135, 141, 147, 156, 177, 180, 198,
        201, 210, 216, 225, 228, 267, 270, 291, 300, 306, 312, 362, 387, 396, 410, 422, 425,
        432, 450, 456, 480, 519, 525, 531, 540, 561, 564, 579, 588, 602, 614, 617, 624, 662,
        665, 677, 705, 708, 720, 774, 777, 786, 792, 801, 804, 834, 840, 864, 897, 900, 912 },
      { 38, 42, 58, 66, 82, 86, 138, 142, 178, 190, 202, 210, 258, 266, 278, 290, 326, 330,
        382, 386, 402, 410, 426, 430, 638, 642, 678, 690, 702, 710, 812, 878, 890, 912, 932,
        936, 950, 1002, 1010, 1050, 1258, 1266, 1278, 1290, 1326, 1330, 1378, 1390, 1412,
        1432, 1436, 1450, 1532, 1536, 1556, 1626, 1630, 1650, 1882, 1886, 1902, 1910, 1926,
        1930, 2002, 2010, 2050, 2126, 2130, 2150 },
      { 51, 56, 81, 91, 116, 121, 231, 236, 291, 306, 326, 336, 441, 451, 471, 486, 541, 546,
        656, 661, 686, 696, 721, 726, 1311, 1316, 1371, 1386, 1406, 1416, 1598, 1731, 1746,
        1778, 1808, 1813, 1836, 1946, 1956, 2016, 2601, 2611, 2631, 2646, 2701, 2706, 2811,
        2826, 2858, 2888, 2893, 2916, 3068, 3073, 3103, 3241, 3246, 3276, 3896, 3901, 3926,
        3936, 3961, 3966, 4106, 4116, 4176, 4321, 4326, 4356 },
      { 66, 72, 108, 120, 156, 162, 360, 366, 444, 462, 492, 504, 696, 708, 738, 756, 834,
        840, 1038, 1044, 1080, 1092, 1128, 1134, 2418, 2424, 2502, 2520, 2550, 2562, 2858,
        3090, 3108, 3152, 3194, 3200, 3234, 3432, 3444, 3528, 4812, 4824, 4854, 4872, 4950,
        4956, 5148, 5166, 5210, 5252, 5258, 5292, 5546, 5552, 5594, 5832, 5838, 5880, 7212,
        7218, 7254, 7266, 7302, 7308, 7548, 7560, 7644, 7890, 7896, 7938 }],
    ![{ 9, 15, 18, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 43, 44, 45, 46,
        47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 64, 65, 66, 68, 69, 70, 72,
        73, 74 },
      { 12, 30, 36, 54, 56, 62, 72, 74, 78, 82, 84, 86, 88, 90, 98, 104, 106, 108, 110, 116,
        144, 146, 156, 162, 164, 168, 170, 180, 182, 186, 190, 194, 196, 198, 200, 210, 216,
        218, 222, 226, 228, 234, 244, 246, 248, 250, 252, 254, 258, 260, 262, 264, 266, 268,
        270, 278, 290, 294, 302, 304, 308, 312, 316, 318, 324 },
      { 15, 51, 60, 107, 110, 122, 155, 158, 167, 173, 182, 185, 195, 204, 218, 230, 233, 240,
        299, 302, 314, 395, 398, 419, 428, 434, 440, 458, 482, 488, 539, 542, 551, 557, 566,
        569, 587, 590, 611, 620, 626, 632, 647, 653, 659, 668, 689, 692, 710, 713, 722, 728,
        737, 740, 771, 780, 794, 806, 809, 816, 842, 866, 872, 902, 905, 914, 920, 929, 932,
        960 },
      { 18, 78, 90, 188, 192, 212, 288, 292, 308, 316, 332, 336, 378, 390, 412, 432, 436, 450,
        688, 692, 712, 888, 892, 928, 940, 952, 960, 1012, 1052, 1060, 1288, 1292, 1308, 1316,
        1332, 1336, 1388, 1392, 1428, 1440, 1452, 1460, 1508, 1516, 1528, 1540, 1576, 1580,
        1632, 1636, 1652, 1660, 1676, 1680, 1878, 1890, 1912, 1932, 1936, 1950, 2012, 2052,
        2060, 2132, 2136, 2152, 2160, 2176, 2180, 2250 },
      { 21, 111, 126, 303, 308, 338, 483, 488, 513, 523, 548, 553, 651, 666, 698, 728, 733,
        756, 1383, 1388, 1418, 1743, 1748, 1803, 1818, 1838, 1848, 1958, 2018, 2028, 2643,
        2648, 2673, 2683, 2708, 2713, 2823, 2828, 2883, 2898, 2918, 2928, 3033, 3043, 3063,
        3078, 3133, 3138, 3248, 3253, 3278, 3288, 3313, 3318, 3891, 3906, 3938, 3968, 3973,
        3996, 4118, 4178, 4188, 4328, 4333, 4358, 4368, 4393, 4398, 4536 },
      { 24, 150, 168, 458, 464, 506, 752, 758, 794, 806, 842, 848, 1032, 1050, 1094, 1136,
        1142, 1176, 2516, 2522, 2564, 3104, 3110, 3188, 3206, 3236, 3248, 3446, 3530, 3542,
        4868, 4874, 4910, 4922, 4958, 4964, 5162, 5168, 5246, 5264, 5294, 5306, 5498, 5510,
        5540, 5558, 5636, 5642, 5840, 5846, 5882, 5894, 5930, 5936, 7206, 7224, 7268, 7310,
        7316, 7350, 7562, 7646, 7658, 7898, 7904, 7940, 7952, 7988, 7994, 8232 }]]

private theorem imagesOK (i : Fin 2) (j : Fin 6) : S (radii i) (j.val + 2) = images i j := by
  unfold S; rw [pointsOK];
  exact
    (by decide +kernel :
        ∀ i : Fin 2, ∀ j : Fin 6, (points i).image (value (j.val + 2)) = images i j)
      i j

private def countFast (V : Finset ℕ) :=
  ∑ x ∈ V, (V.filter (fun y ↦ x < y ∧ 2 * y - x ∈ V)).card

private theorem countOK (V : Finset ℕ) : aps V = countFast V := by
  unfold aps countFast
  rw [card_filter, sum_product]; apply sum_congr rfl; intro a _; rw [card_filter]

private theorem c00 : countFast (images 0 0) = apn 0 0 := by decide +kernel

private theorem c01 : countFast (images 0 1) = apn 0 1 := by decide +kernel

private theorem c02 : countFast (images 0 2) = apn 0 2 := by decide +kernel

private theorem c03 : countFast (images 0 3) = apn 0 3 := by decide +kernel

private theorem c04 : countFast (images 0 4) = apn 0 4 := by decide +kernel

private theorem c05 : countFast (images 0 5) = apn 0 5 := by decide +kernel

private theorem c10 : countFast (images 1 0) = apn 1 0 := by decide +kernel

private theorem c11 : countFast (images 1 1) = apn 1 1 := by decide +kernel

private theorem c12 : countFast (images 1 2) = apn 1 2 := by decide +kernel

private theorem c13 : countFast (images 1 3) = apn 1 3 := by decide +kernel

private theorem c14 : countFast (images 1 4) = apn 1 4 := by decide +kernel

private theorem c15 : countFast (images 1 5) = apn 1 5 := by decide +kernel

private theorem prof (i : Fin 2) (j : Fin 6) :
    (S (radii i) (j.val + 2)).card = sz i j ∧ aps (S (radii i) (j.val + 2)) = apn i j := by
  rw [imagesOK, countOK]; constructor
  · exact (by decide +kernel : ∀ i : Fin 2, ∀ j : Fin 6, (images i j).card = sz i j) i j
  · fin_cases i <;> fin_cases j
    · exact c00
    · exact c01
    · exact c02
    · exact c03
    · exact c04
    · exact c05
    · exact c10
    · exact c11
    · exact c12
    · exact c13
    · exact c14
    · exact c15

/-- **Seven is the least progression-free radix for two maximal Behrend shells**

For $x\in\{0,1,2,3\}^5$ put $r(x)=\sum_i x_i^2$, $e_b(x)=\sum_{i=0}^4x_i b^i$,
and $S_{r,b}=\{e_b(x):r(x)=r\}$. Exactly the shells of squared radii 14 and 18 attain
the maximum size 70. For bases two through seven, the first image has sizes
$42,64,70,70,70,70$, and the second has sizes $45,65,70,70,70,70$.
The counts of strictly increasing three-term arithmetic progressions in the images are
$295,427,120,68,18,0$ and $382,417,162,61,6,0$, respectively. Each image is counted as
a set, without multiplicities. Every shell is progression-free in base seven or larger,
since no digit sum exceeds six and a sphere has no nonconstant midpoint progression.

Source: Kannan Soundararajan, [Additive Combinatorics: Winter 2007](https://math.stanford.edu/~ksound/Notes.pdf#page=12),
“Behrend’s Example”, p. 12, proof of Theorem A. The maximal shells and the exact counts
at smaller bases are derived here. -/
public theorem seven_is_the_least_progression_free_radix_for_two_maximal_behrend_shells :
    let digits (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 5 → ℕ :=
      ![x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.1.val, x.2.2.2.2.val]
    let rad (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℕ :=
      x.1.val ^ 2 + x.2.1.val ^ 2 + x.2.2.1.val ^ 2 + x.2.2.2.1.val ^ 2 + x.2.2.2.2.val ^ 2
    let value (b : ℕ) (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℕ :=
      Nat.ofDigits b (List.ofFn (digits x))
    let shell (r : ℕ) : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
      univ.filter (fun x ↦ rad x = r)
    let S (r b : ℕ) : Finset ℕ := (shell r).image (value b)
    let aps (V : Finset ℕ) : ℕ :=
      ((V ×ˢ V).filter (fun p ↦ p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ V)).card
    let radii : Fin 2 → ℕ := ![14, 18]
    let sz : Fin 2 → Fin 6 → ℕ := ![![42, 64, 70, 70, 70, 70], ![45, 65, 70, 70, 70, 70]]
    let apn : Fin 2 → Fin 6 → ℕ := ![![295, 427, 120, 68, 18, 0], ![382, 417, 162, 61, 6, 0]]
    (∀ r : ℕ, (shell r).card ≤ 70 ∧ ((shell r).card = 70 ↔ r = 14 ∨ r = 18)) ∧
      (∀ i : Fin 2,
          ∀ j : Fin 6,
            (S (radii i) (j.val + 2)).card = sz i j ∧
              aps (S (radii i) (j.val + 2)) = apn i j) ∧
        (∀ r b : ℕ, 7 ≤ b → aps (S r b) = 0) ∧
          ∀ i : Fin 2, ∀ b : ℕ, 2 ≤ b → (aps (S (radii i) b) = 0 ↔ 7 ≤ b) := by
  intro digits rad value shell S aps radii sz apn
  refine ⟨top, prof, strict, ?_⟩; intro i b hb; constructor
  · intro h; by_contra! small; let j : Fin 6 := ⟨b - 2, by omega⟩;
    have eq : j.val + 2 = b := by dsimp [j]; omega
    have non : MetaMathlibExt.apn i j ≠ 0 :=
      (by decide +kernel : ∀ i : Fin 2, ∀ j : Fin 6, j.val < 5 → MetaMathlibExt.apn i j ≠ 0) i
        j (by
    dsimp [j]; omega)
    have z := (prof i j).2; rw [eq] at z; exact non (z.symm.trans h)
  · exact strict (radii i) b

end MetaMathlibExt
