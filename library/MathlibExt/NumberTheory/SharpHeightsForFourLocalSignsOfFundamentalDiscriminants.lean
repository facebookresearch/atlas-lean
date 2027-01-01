/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Determine sharp heights for four local signs of fundamental discriminants -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def disc (s : Fin 2) (n : ℕ) : ℤ :=
  if s = 0 then (n : ℤ) else -(n : ℤ)

private def fund (s : Fin 2) (n : ℕ) : Bool :=
  decide
    (1 < n ∧
      ((disc s n % 4 = 1 ∧ Squarefree n) ∨
        (n % 4 = 0 ∧ (disc s n / 4 % 4 = 2 ∨ disc s n / 4 % 4 = 3) ∧ Squarefree (n / 4))))

private def oddSign (d : ℤ) (p : ℕ) : ℕ :=
  if d % (p : ℤ) = 0 then 1
  else
    if (List.range p).any (fun a ↦ decide (((a * a % p : ℕ) : ℤ) = d % (p : ℤ))) then 2 else 0

private def code (s : Fin 2) (n : ℕ) : Fin 81 :=
  let d := disc s n;
  let t : ℕ := if d % 2 = 0 then 1 else if d % 8 = 1 ∨ d % 8 = 7 then 2 else 0;
  Fin.ofNat 81 (27 * t + 9 * oddSign d 3 + 3 * oddSign d 5 + oddSign d 7)

private def good (x : Fin 81) : Bool :=
  (List.range 4).all (fun i ↦ decide (x.val / 3 ^ i % 3 ≠ 1))

private def seen (s : Fin 2) (h : ℕ) : Finset (Fin 81) :=
  ((Finset.range (h + 1)).filter (fun n ↦ fund s n = true)).image (code s)

private def bound (s : Fin 2) : ℕ :=
  if s = 0 then 1365 else 2660

private def unitBound (s : Fin 2) : ℕ :=
  if s = 0 then 1009 else 311

private def lastC (s : Fin 2) : Fin 81 :=
  if s = 0 then 13 else 49

private def heights (i : Fin 6) : ℕ :=
  ![128, 256, 512, 1024, 2048, 3000] i

private def nums (s : Fin 2) (i : Fin 6) : ℕ :=
  if s = 0 then ![32, 50, 67, 79, 81, 81] i else ![40, 54, 71, 77, 79, 81] i

private def earlyG0 : Array ℕ :=
  #[173, 77, 53, 5, 1085, 365, 101, 581, 29, 213, 357, 93, 285, 1365, 165, 69, 21, 141]

private def earlyG1 : Array ℕ :=
  #[13, 133, 37, 565, 805, 85, 61, 301, 109, 152, 728, 8, 440, 140, 380, 104, 56, 44]

private def earlyG2 : Array ℕ :=
  #[12, 168, 312, 780, 840, 60, 24, 924, 156, 328, 28, 88, 40, 280, 520, 76, 364, 184]

private def earlyG3 : Array ℕ :=
  #[17, 497, 113, 185, 665, 65, 41, 161, 281, 33, 273, 57, 465, 105, 345, 129, 609, 249]

private def earlyG4 : Array ℕ :=
  #[73, 217, 193, 145, 385, 505, 241, 721, 1009, 43, 427, 187, 235, 595, 115, 211, 91, 19]

private def earlyG5 : Array ℕ :=
  #[123, 483, 3, 435, 1155, 195, 51, 651, 339, 107, 203, 83, 155, 35, 395, 11, 371, 59]

private def earlyG6 : Array ℕ :=
  #[88, 532, 52, 340, 280, 40, 4, 616, 136, 228, 168, 132, 120, 420, 1140, 456, 84, 24]

private def earlyG7 : Array ℕ :=
  #[8, 308, 68, 260, 2660, 20, 116, 56, 104, 127, 7, 103, 295, 1015, 55, 79, 511, 31]

private def earlyG8 : Array ℕ :=
  #[183, 903, 87, 15, 2415, 255, 39, 231, 111, 23, 287, 47, 95, 455, 215, 71, 119, 311]

private def early (n : ℕ) : ℕ :=
  let bank : Fin 9 → Array ℕ :=
    ![earlyG0, earlyG1, earlyG2, earlyG3, earlyG4, earlyG5, earlyG6, earlyG7, earlyG8];
  (bank (Fin.ofNat 9 (n / 18)))[n % 18]!

private def firstC (s : Fin 2) (x : Fin 81) : ℕ :=
  early (81 * s.val + x.val)

private def low (n : ℕ) : Prop :=
  ∀ s : Fin 2, fund s n = true → firstC s (code s n) ≤ n

private theorem lowCC0 : ∀ t : Fin 16, low (0 + t.val) := by unfold low; decide +kernel

private theorem lowCC1 : ∀ t : Fin 16, low (16 + t.val) := by unfold low; decide +kernel

private theorem lowCC2 : ∀ t : Fin 16, low (32 + t.val) := by unfold low; decide +kernel

private theorem lowCC3 : ∀ t : Fin 16, low (48 + t.val) := by unfold low; decide +kernel

private theorem lowCC4 : ∀ t : Fin 16, low (64 + t.val) := by unfold low; decide +kernel

private theorem lowCC5 : ∀ t : Fin 16, low (80 + t.val) := by unfold low; decide +kernel

private theorem lowCC6 : ∀ t : Fin 16, low (96 + t.val) := by unfold low; decide +kernel

private theorem lowCC7 : ∀ t : Fin 16, low (112 + t.val) := by unfold low; decide +kernel

private theorem lowCC8 : ∀ t : Fin 16, low (128 + t.val) := by unfold low; decide +kernel

private theorem lowCC9 : ∀ t : Fin 16, low (144 + t.val) := by unfold low; decide +kernel

private theorem lowCC10 : ∀ t : Fin 16, low (160 + t.val) := by unfold low; decide +kernel

private theorem lowCC11 : ∀ t : Fin 16, low (176 + t.val) := by unfold low; decide +kernel

private theorem lowCC12 : ∀ t : Fin 16, low (192 + t.val) := by unfold low; decide +kernel

private theorem lowCC13 : ∀ t : Fin 16, low (208 + t.val) := by unfold low; decide +kernel

private theorem lowCC14 : ∀ t : Fin 16, low (224 + t.val) := by unfold low; decide +kernel

private theorem lowCC15 : ∀ t : Fin 16, low (240 + t.val) := by unfold low; decide +kernel

private theorem lowCC16 : ∀ t : Fin 16, low (256 + t.val) := by unfold low; decide +kernel

private theorem lowCC17 : ∀ t : Fin 16, low (272 + t.val) := by unfold low; decide +kernel

private theorem lowCC18 : ∀ t : Fin 16, low (288 + t.val) := by unfold low; decide +kernel

private theorem lowCC19 : ∀ t : Fin 16, low (304 + t.val) := by unfold low; decide +kernel

private theorem lowCC20 : ∀ t : Fin 16, low (320 + t.val) := by unfold low; decide +kernel

private theorem lowCC21 : ∀ t : Fin 16, low (336 + t.val) := by unfold low; decide +kernel

private theorem lowCC22 : ∀ t : Fin 16, low (352 + t.val) := by unfold low; decide +kernel

private theorem lowCC23 : ∀ t : Fin 16, low (368 + t.val) := by unfold low; decide +kernel

private theorem lowCC24 : ∀ t : Fin 16, low (384 + t.val) := by unfold low; decide +kernel

private theorem lowCC25 : ∀ t : Fin 16, low (400 + t.val) := by unfold low; decide +kernel

private theorem lowCC26 : ∀ t : Fin 16, low (416 + t.val) := by unfold low; decide +kernel

private theorem lowCC27 : ∀ t : Fin 16, low (432 + t.val) := by unfold low; decide +kernel

private theorem lowCC28 : ∀ t : Fin 16, low (448 + t.val) := by unfold low; decide +kernel

private theorem lowCC29 : ∀ t : Fin 16, low (464 + t.val) := by unfold low; decide +kernel

private theorem lowCC30 : ∀ t : Fin 16, low (480 + t.val) := by unfold low; decide +kernel

private theorem lowCC31 : ∀ t : Fin 16, low (496 + t.val) := by unfold low; decide +kernel

private theorem lowCC32 : ∀ t : Fin 16, low (512 + t.val) := by unfold low; decide +kernel

private theorem lowCC33 : ∀ t : Fin 16, low (528 + t.val) := by unfold low; decide +kernel

private theorem lowCC34 : ∀ t : Fin 16, low (544 + t.val) := by unfold low; decide +kernel

private theorem lowCC35 : ∀ t : Fin 16, low (560 + t.val) := by unfold low; decide +kernel

private theorem lowCC36 : ∀ t : Fin 16, low (576 + t.val) := by unfold low; decide +kernel

private theorem lowCC37 : ∀ t : Fin 16, low (592 + t.val) := by unfold low; decide +kernel

private theorem lowCC38 : ∀ t : Fin 16, low (608 + t.val) := by unfold low; decide +kernel

private theorem lowCC39 : ∀ t : Fin 16, low (624 + t.val) := by unfold low; decide +kernel

private theorem lowCC40 : ∀ t : Fin 16, low (640 + t.val) := by unfold low; decide +kernel

private theorem lowCC41 : ∀ t : Fin 16, low (656 + t.val) := by unfold low; decide +kernel

private theorem lowCC42 : ∀ t : Fin 16, low (672 + t.val) := by unfold low; decide +kernel

private theorem lowCC43 : ∀ t : Fin 16, low (688 + t.val) := by unfold low; decide +kernel

private theorem lowCC44 : ∀ t : Fin 16, low (704 + t.val) := by unfold low; decide +kernel

private theorem lowCC45 : ∀ t : Fin 16, low (720 + t.val) := by unfold low; decide +kernel

private theorem lowCC46 : ∀ t : Fin 16, low (736 + t.val) := by unfold low; decide +kernel

private theorem lowCC47 : ∀ t : Fin 16, low (752 + t.val) := by unfold low; decide +kernel

private theorem lowCC48 : ∀ t : Fin 16, low (768 + t.val) := by unfold low; decide +kernel

private theorem lowCC49 : ∀ t : Fin 16, low (784 + t.val) := by unfold low; decide +kernel

private theorem lowCC50 : ∀ t : Fin 16, low (800 + t.val) := by unfold low; decide +kernel

private theorem lowCC51 : ∀ t : Fin 16, low (816 + t.val) := by unfold low; decide +kernel

private theorem lowCC52 : ∀ t : Fin 16, low (832 + t.val) := by unfold low; decide +kernel

private theorem lowCC53 : ∀ t : Fin 16, low (848 + t.val) := by unfold low; decide +kernel

private theorem lowCC54 : ∀ t : Fin 16, low (864 + t.val) := by unfold low; decide +kernel

private theorem lowCC55 : ∀ t : Fin 16, low (880 + t.val) := by unfold low; decide +kernel

private theorem lowCC56 : ∀ t : Fin 16, low (896 + t.val) := by unfold low; decide +kernel

private theorem lowCC57 : ∀ t : Fin 16, low (912 + t.val) := by unfold low; decide +kernel

private theorem lowCC58 : ∀ t : Fin 16, low (928 + t.val) := by unfold low; decide +kernel

private theorem lowCC59 : ∀ t : Fin 16, low (944 + t.val) := by unfold low; decide +kernel

private theorem lowCC60 : ∀ t : Fin 16, low (960 + t.val) := by unfold low; decide +kernel

private theorem lowCC61 : ∀ t : Fin 16, low (976 + t.val) := by unfold low; decide +kernel

private theorem lowCC62 : ∀ t : Fin 16, low (992 + t.val) := by unfold low; decide +kernel

private theorem lowCC63 : ∀ t : Fin 16, low (1008 + t.val) := by unfold low; decide +kernel

private theorem lowCC64 : ∀ t : Fin 16, low (1024 + t.val) := by unfold low; decide +kernel

private theorem lowCC65 : ∀ t : Fin 16, low (1040 + t.val) := by unfold low; decide +kernel

private theorem lowCC66 : ∀ t : Fin 16, low (1056 + t.val) := by unfold low; decide +kernel

private theorem lowCC67 : ∀ t : Fin 16, low (1072 + t.val) := by unfold low; decide +kernel

private theorem lowCC68 : ∀ t : Fin 16, low (1088 + t.val) := by unfold low; decide +kernel

private theorem lowCC69 : ∀ t : Fin 16, low (1104 + t.val) := by unfold low; decide +kernel

private theorem lowCC70 : ∀ t : Fin 16, low (1120 + t.val) := by unfold low; decide +kernel

private theorem lowCC71 : ∀ t : Fin 16, low (1136 + t.val) := by unfold low; decide +kernel

private theorem lowCC72 : ∀ t : Fin 16, low (1152 + t.val) := by unfold low; decide +kernel

private theorem lowCC73 : ∀ t : Fin 16, low (1168 + t.val) := by unfold low; decide +kernel

private theorem lowCC74 : ∀ t : Fin 16, low (1184 + t.val) := by unfold low; decide +kernel

private theorem lowCC75 : ∀ t : Fin 16, low (1200 + t.val) := by unfold low; decide +kernel

private theorem lowCC76 : ∀ t : Fin 16, low (1216 + t.val) := by unfold low; decide +kernel

private theorem lowCC77 : ∀ t : Fin 16, low (1232 + t.val) := by unfold low; decide +kernel

private theorem lowCC78 : ∀ t : Fin 16, low (1248 + t.val) := by unfold low; decide +kernel

private theorem lowCC79 : ∀ t : Fin 16, low (1264 + t.val) := by unfold low; decide +kernel

private theorem lowCC80 : ∀ t : Fin 16, low (1280 + t.val) := by unfold low; decide +kernel

private theorem lowCC81 : ∀ t : Fin 16, low (1296 + t.val) := by unfold low; decide +kernel

private theorem lowCC82 : ∀ t : Fin 16, low (1312 + t.val) := by unfold low; decide +kernel

private theorem lowCC83 : ∀ t : Fin 16, low (1328 + t.val) := by unfold low; decide +kernel

private theorem lowCC84 : ∀ t : Fin 16, low (1344 + t.val) := by unfold low; decide +kernel

private theorem lowCC85 : ∀ t : Fin 16, low (1360 + t.val) := by unfold low; decide +kernel

private theorem lowCC86 : ∀ t : Fin 16, low (1376 + t.val) := by unfold low; decide +kernel

private theorem lowCC87 : ∀ t : Fin 16, low (1392 + t.val) := by unfold low; decide +kernel

private theorem lowCC88 : ∀ t : Fin 16, low (1408 + t.val) := by unfold low; decide +kernel

private theorem lowCC89 : ∀ t : Fin 16, low (1424 + t.val) := by unfold low; decide +kernel

private theorem lowCC90 : ∀ t : Fin 16, low (1440 + t.val) := by unfold low; decide +kernel

private theorem lowCC91 : ∀ t : Fin 16, low (1456 + t.val) := by unfold low; decide +kernel

private theorem lowCC92 : ∀ t : Fin 16, low (1472 + t.val) := by unfold low; decide +kernel

private theorem lowCC93 : ∀ t : Fin 16, low (1488 + t.val) := by unfold low; decide +kernel

private theorem lowCC94 : ∀ t : Fin 16, low (1504 + t.val) := by unfold low; decide +kernel

private theorem lowCC95 : ∀ t : Fin 16, low (1520 + t.val) := by unfold low; decide +kernel

private theorem lowCC96 : ∀ t : Fin 16, low (1536 + t.val) := by unfold low; decide +kernel

private theorem lowCC97 : ∀ t : Fin 16, low (1552 + t.val) := by unfold low; decide +kernel

private theorem lowCC98 : ∀ t : Fin 16, low (1568 + t.val) := by unfold low; decide +kernel

private theorem lowCC99 : ∀ t : Fin 16, low (1584 + t.val) := by unfold low; decide +kernel

private theorem lowCC100 : ∀ t : Fin 16, low (1600 + t.val) := by unfold low; decide +kernel

private theorem lowCC101 : ∀ t : Fin 16, low (1616 + t.val) := by unfold low; decide +kernel

private theorem lowCC102 : ∀ t : Fin 16, low (1632 + t.val) := by unfold low; decide +kernel

private theorem lowCC103 : ∀ t : Fin 16, low (1648 + t.val) := by unfold low; decide +kernel

private theorem lowCC104 : ∀ t : Fin 16, low (1664 + t.val) := by unfold low; decide +kernel

private theorem lowCC105 : ∀ t : Fin 16, low (1680 + t.val) := by unfold low; decide +kernel

private theorem lowCC106 : ∀ t : Fin 16, low (1696 + t.val) := by unfold low; decide +kernel

private theorem lowCC107 : ∀ t : Fin 16, low (1712 + t.val) := by unfold low; decide +kernel

private theorem lowCC108 : ∀ t : Fin 16, low (1728 + t.val) := by unfold low; decide +kernel

private theorem lowCC109 : ∀ t : Fin 16, low (1744 + t.val) := by unfold low; decide +kernel

private theorem lowCC110 : ∀ t : Fin 16, low (1760 + t.val) := by unfold low; decide +kernel

private theorem lowCC111 : ∀ t : Fin 16, low (1776 + t.val) := by unfold low; decide +kernel

private theorem lowCC112 : ∀ t : Fin 16, low (1792 + t.val) := by unfold low; decide +kernel

private theorem lowCC113 : ∀ t : Fin 16, low (1808 + t.val) := by unfold low; decide +kernel

private theorem lowCC114 : ∀ t : Fin 16, low (1824 + t.val) := by unfold low; decide +kernel

private theorem lowCC115 : ∀ t : Fin 16, low (1840 + t.val) := by unfold low; decide +kernel

private theorem lowCC116 : ∀ t : Fin 16, low (1856 + t.val) := by unfold low; decide +kernel

private theorem lowCC117 : ∀ t : Fin 16, low (1872 + t.val) := by unfold low; decide +kernel

private theorem lowCC118 : ∀ t : Fin 16, low (1888 + t.val) := by unfold low; decide +kernel

private theorem lowCC119 : ∀ t : Fin 16, low (1904 + t.val) := by unfold low; decide +kernel

private theorem lowCC120 : ∀ t : Fin 16, low (1920 + t.val) := by unfold low; decide +kernel

private theorem lowCC121 : ∀ t : Fin 16, low (1936 + t.val) := by unfold low; decide +kernel

private theorem lowCC122 : ∀ t : Fin 16, low (1952 + t.val) := by unfold low; decide +kernel

private theorem lowCC123 : ∀ t : Fin 16, low (1968 + t.val) := by unfold low; decide +kernel

private theorem lowCC124 : ∀ t : Fin 16, low (1984 + t.val) := by unfold low; decide +kernel

private theorem lowCC125 : ∀ t : Fin 16, low (2000 + t.val) := by unfold low; decide +kernel

private theorem lowCC126 : ∀ t : Fin 16, low (2016 + t.val) := by unfold low; decide +kernel

private theorem lowCC127 : ∀ t : Fin 16, low (2032 + t.val) := by unfold low; decide +kernel

private theorem lowCC128 : ∀ t : Fin 16, low (2048 + t.val) := by unfold low; decide +kernel

private theorem lowCC129 : ∀ t : Fin 16, low (2064 + t.val) := by unfold low; decide +kernel

private theorem lowCC130 : ∀ t : Fin 16, low (2080 + t.val) := by unfold low; decide +kernel

private theorem lowCC131 : ∀ t : Fin 16, low (2096 + t.val) := by unfold low; decide +kernel

private theorem lowCC132 : ∀ t : Fin 16, low (2112 + t.val) := by unfold low; decide +kernel

private theorem lowCC133 : ∀ t : Fin 16, low (2128 + t.val) := by unfold low; decide +kernel

private theorem lowCC134 : ∀ t : Fin 16, low (2144 + t.val) := by unfold low; decide +kernel

private theorem lowCC135 : ∀ t : Fin 16, low (2160 + t.val) := by unfold low; decide +kernel

private theorem lowCC136 : ∀ t : Fin 16, low (2176 + t.val) := by unfold low; decide +kernel

private theorem lowCC137 : ∀ t : Fin 16, low (2192 + t.val) := by unfold low; decide +kernel

private theorem lowCC138 : ∀ t : Fin 16, low (2208 + t.val) := by unfold low; decide +kernel

private theorem lowCC139 : ∀ t : Fin 16, low (2224 + t.val) := by unfold low; decide +kernel

private theorem lowCC140 : ∀ t : Fin 16, low (2240 + t.val) := by unfold low; decide +kernel

private theorem lowCC141 : ∀ t : Fin 16, low (2256 + t.val) := by unfold low; decide +kernel

private theorem lowCC142 : ∀ t : Fin 16, low (2272 + t.val) := by unfold low; decide +kernel

private theorem lowCC143 : ∀ t : Fin 16, low (2288 + t.val) := by unfold low; decide +kernel

private theorem lowCC144 : ∀ t : Fin 16, low (2304 + t.val) := by unfold low; decide +kernel

private theorem lowCC145 : ∀ t : Fin 16, low (2320 + t.val) := by unfold low; decide +kernel

private theorem lowCC146 : ∀ t : Fin 16, low (2336 + t.val) := by unfold low; decide +kernel

private theorem lowCC147 : ∀ t : Fin 16, low (2352 + t.val) := by unfold low; decide +kernel

private theorem lowCC148 : ∀ t : Fin 16, low (2368 + t.val) := by unfold low; decide +kernel

private theorem lowCC149 : ∀ t : Fin 16, low (2384 + t.val) := by unfold low; decide +kernel

private theorem lowCC150 : ∀ t : Fin 16, low (2400 + t.val) := by unfold low; decide +kernel

private theorem lowCC151 : ∀ t : Fin 16, low (2416 + t.val) := by unfold low; decide +kernel

private theorem lowCC152 : ∀ t : Fin 16, low (2432 + t.val) := by unfold low; decide +kernel

private theorem lowCC153 : ∀ t : Fin 16, low (2448 + t.val) := by unfold low; decide +kernel

private theorem lowCC154 : ∀ t : Fin 16, low (2464 + t.val) := by unfold low; decide +kernel

private theorem lowCC155 : ∀ t : Fin 16, low (2480 + t.val) := by unfold low; decide +kernel

private theorem lowCC156 : ∀ t : Fin 16, low (2496 + t.val) := by unfold low; decide +kernel

private theorem lowCC157 : ∀ t : Fin 16, low (2512 + t.val) := by unfold low; decide +kernel

private theorem lowCC158 : ∀ t : Fin 16, low (2528 + t.val) := by unfold low; decide +kernel

private theorem lowCC159 : ∀ t : Fin 16, low (2544 + t.val) := by unfold low; decide +kernel

private theorem lowCC160 : ∀ t : Fin 16, low (2560 + t.val) := by unfold low; decide +kernel

private theorem lowCC161 : ∀ t : Fin 16, low (2576 + t.val) := by unfold low; decide +kernel

private theorem lowCC162 : ∀ t : Fin 16, low (2592 + t.val) := by unfold low; decide +kernel

private theorem lowCC163 : ∀ t : Fin 16, low (2608 + t.val) := by unfold low; decide +kernel

private theorem lowCC164 : ∀ t : Fin 16, low (2624 + t.val) := by unfold low; decide +kernel

private theorem lowCC165 : ∀ t : Fin 16, low (2640 + t.val) := by unfold low; decide +kernel

private theorem lowCC166 : ∀ t : Fin 5, low (2656 + t.val) := by unfold low; decide +kernel

/-- If `low` holds on the `m` heights starting at `a` and the `n` heights starting at
`a + m`, it holds on all `m + n` heights starting at `a`. -/
private theorem low_append {a m n : ℕ} (left : ∀ i : Fin m, low (a + i.val))
    (right : ∀ i : Fin n, low (a + m + i.val)) : ∀ i : Fin (m + n), low (a + i.val) := by
  refine Fin.addCases left ?_
  intro i
  change low (a + (m + i.val))
  rw [← Nat.add_assoc]
  exact right i

private theorem lowC (n : ℕ) (hn : n ≤ 2660) : low n := by
  have blocks : ∀ b : Fin 83, ∀ t : Fin 32, low (32 * b.val + t.val) := by
    intro b
    fin_cases b
    · exact low_append lowCC0 lowCC1
    · exact low_append lowCC2 lowCC3
    · exact low_append lowCC4 lowCC5
    · exact low_append lowCC6 lowCC7
    · exact low_append lowCC8 lowCC9
    · exact low_append lowCC10 lowCC11
    · exact low_append lowCC12 lowCC13
    · exact low_append lowCC14 lowCC15
    · exact low_append lowCC16 lowCC17
    · exact low_append lowCC18 lowCC19
    · exact low_append lowCC20 lowCC21
    · exact low_append lowCC22 lowCC23
    · exact low_append lowCC24 lowCC25
    · exact low_append lowCC26 lowCC27
    · exact low_append lowCC28 lowCC29
    · exact low_append lowCC30 lowCC31
    · exact low_append lowCC32 lowCC33
    · exact low_append lowCC34 lowCC35
    · exact low_append lowCC36 lowCC37
    · exact low_append lowCC38 lowCC39
    · exact low_append lowCC40 lowCC41
    · exact low_append lowCC42 lowCC43
    · exact low_append lowCC44 lowCC45
    · exact low_append lowCC46 lowCC47
    · exact low_append lowCC48 lowCC49
    · exact low_append lowCC50 lowCC51
    · exact low_append lowCC52 lowCC53
    · exact low_append lowCC54 lowCC55
    · exact low_append lowCC56 lowCC57
    · exact low_append lowCC58 lowCC59
    · exact low_append lowCC60 lowCC61
    · exact low_append lowCC62 lowCC63
    · exact low_append lowCC64 lowCC65
    · exact low_append lowCC66 lowCC67
    · exact low_append lowCC68 lowCC69
    · exact low_append lowCC70 lowCC71
    · exact low_append lowCC72 lowCC73
    · exact low_append lowCC74 lowCC75
    · exact low_append lowCC76 lowCC77
    · exact low_append lowCC78 lowCC79
    · exact low_append lowCC80 lowCC81
    · exact low_append lowCC82 lowCC83
    · exact low_append lowCC84 lowCC85
    · exact low_append lowCC86 lowCC87
    · exact low_append lowCC88 lowCC89
    · exact low_append lowCC90 lowCC91
    · exact low_append lowCC92 lowCC93
    · exact low_append lowCC94 lowCC95
    · exact low_append lowCC96 lowCC97
    · exact low_append lowCC98 lowCC99
    · exact low_append lowCC100 lowCC101
    · exact low_append lowCC102 lowCC103
    · exact low_append lowCC104 lowCC105
    · exact low_append lowCC106 lowCC107
    · exact low_append lowCC108 lowCC109
    · exact low_append lowCC110 lowCC111
    · exact low_append lowCC112 lowCC113
    · exact low_append lowCC114 lowCC115
    · exact low_append lowCC116 lowCC117
    · exact low_append lowCC118 lowCC119
    · exact low_append lowCC120 lowCC121
    · exact low_append lowCC122 lowCC123
    · exact low_append lowCC124 lowCC125
    · exact low_append lowCC126 lowCC127
    · exact low_append lowCC128 lowCC129
    · exact low_append lowCC130 lowCC131
    · exact low_append lowCC132 lowCC133
    · exact low_append lowCC134 lowCC135
    · exact low_append lowCC136 lowCC137
    · exact low_append lowCC138 lowCC139
    · exact low_append lowCC140 lowCC141
    · exact low_append lowCC142 lowCC143
    · exact low_append lowCC144 lowCC145
    · exact low_append lowCC146 lowCC147
    · exact low_append lowCC148 lowCC149
    · exact low_append lowCC150 lowCC151
    · exact low_append lowCC152 lowCC153
    · exact low_append lowCC154 lowCC155
    · exact low_append lowCC156 lowCC157
    · exact low_append lowCC158 lowCC159
    · exact low_append lowCC160 lowCC161
    · exact low_append lowCC162 lowCC163
    · exact low_append lowCC164 lowCC165
  have full (i : Fin 2656) : low i.val := by
    have h := blocks ⟨i.val / 32, by omega⟩ (Fin.ofNat 32 i.val)
    change low (32 * (i.val / 32) + i.val % 32) at h
    rwa [Nat.div_add_mod] at h
  exact Fin.addCases (motive := fun i : Fin (2656 + 5) ↦ low i.val) full lowCC166
    ⟨n, Nat.lt_succ_of_le hn⟩

private theorem witnesses :
    ∀ s : Fin 2,
      ∀ x : Fin 81,
        fund s (firstC s x) = true ∧ code s (firstC s x) = x ∧ firstC s x ≤ bound s :=
  by decide +kernel

private theorem memberC (s : Fin 2) (x : Fin 81) (h : ℕ) : x ∈ seen s h ↔ firstC s x ≤ h := by
  constructor
  · intro hx; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hr, hf⟩ := Finset.mem_filter.mp hn; have lt := Finset.mem_range.mp hr
    by_cases small : n ≤ 2660
    · exact le_trans (lowC n small s hf) (by omega)
    · have w := (witnesses s (code s n)).2.2;
      have hb : bound s ≤ 2660 := by fin_cases s <;> decide
      omega
  · intro h0;
    exact
      Finset.mem_image.mpr
        ⟨firstC s x,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (witnesses s x).1⟩,
          (witnesses s x).2.1⟩

private theorem setC (s : Fin 2) (h : ℕ) :
    seen s h = Finset.univ.filter (fun x ↦ firstC s x ≤ h) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, memberC]

private theorem gate :
    ∀ s : Fin 2,
      (∀ x : Fin 81,
          (firstC s x = bound s ↔ x = lastC s) ∧
            (good x = true →
              firstC s x ≤ unitBound s ∧ (firstC s x = unitBound s ↔ x = 80))) ∧
        good 80 = true :=
  by decide +kernel

private theorem measures :
    ∀ s : Fin 2,
      ∀ i : Fin 6, (Finset.univ.filter (fun x ↦ firstC s x ≤ heights i)).card = nums s i :=
  by decide +kernel

/-- **Determine sharp heights for four local signs of fundamental discriminants**

For a fundamental discriminant $d$ with $|d|>1$, take its quadratic signs at $2,3,5,7$, in
that order. A fundamental discriminant is squarefree and $1\bmod4$, or equals $4m$ with $m$
squarefree and $m\equiv2,3\bmod4$. At odd primes use the quadratic residue symbol. At two the
sign is zero for even $d$, positive for $d\equiv\pm1\bmod8$, and negative otherwise.

For height bounds $128,256,512,1024,2048,3000$ the numbers of distinct signatures are
$32,50,67,79,81,81$ for positive discriminants and $40,54,71,77,79,81$ for negative ones. All
81 signatures first occur by absolute height $1365$ on the positive side and $2660$ on the
negative side. The last signatures are uniquely $(-1,0,0,0)$ and $(0,1,0,0)$, respectively.
The 16 signatures without a zero first occur by heights $1009$ and $311$, respectively; in
both cases the last signature is $(1,1,1,1)$.

Source: Kannan Soundararajan, [*The distribution of values of zeta and L-functions*](https://arxiv.org/pdf/2112.03389#page=3)
§1, p. 3, quadratic character values at the primes and their dependence on the discriminant,
arXiv:2112.03389v1, 6 December 2021. The least heights and the two finite censuses are derived
here. -/
public theorem sharp_heights_for_four_local_signs_of_fundamental_discriminants :
    let disc (s : Fin 2) (n : ℕ) : ℤ := if s = 0 then (n : ℤ) else -(n : ℤ)
    let fund (s : Fin 2) (n : ℕ) : Bool :=
      decide
        (1 < n ∧
          ((disc s n % 4 = 1 ∧ Squarefree n) ∨
            (n % 4 = 0 ∧ (disc s n / 4 % 4 = 2 ∨ disc s n / 4 % 4 = 3) ∧ Squarefree (n / 4))))
    let oddSign (d : ℤ) (p : ℕ) : ℕ :=
      if d % (p : ℤ) = 0 then 1
      else
        if (List.range p).any (fun a ↦ decide (((a * a % p : ℕ) : ℤ) = d % (p : ℤ))) then 2
        else 0
    let code (s : Fin 2) (n : ℕ) : Fin 81 :=
      let d := disc s n;
      let t : ℕ := if d % 2 = 0 then 1 else if d % 8 = 1 ∨ d % 8 = 7 then 2 else 0;
      Fin.ofNat 81 (27 * t + 9 * oddSign d 3 + 3 * oddSign d 5 + oddSign d 7)
    let good (x : Fin 81) : Bool :=
      (List.range 4).all (fun i ↦ decide (x.val / 3 ^ i % 3 ≠ 1))
    let seen (s : Fin 2) (h : ℕ) : Finset (Fin 81) :=
      ((Finset.range (h + 1)).filter (fun n ↦ fund s n = true)).image (code s)
    let bound (s : Fin 2) : ℕ := if s = 0 then 1365 else 2660
    let unitBound (s : Fin 2) : ℕ := if s = 0 then 1009 else 311
    let lastC (s : Fin 2) : Fin 81 := if s = 0 then 13 else 49
    let heights (i : Fin 6) : ℕ := ![128, 256, 512, 1024, 2048, 3000] i
    let nums (s : Fin 2) (i : Fin 6) : ℕ :=
      if s = 0 then ![32, 50, 67, 79, 81, 81] i else ![40, 54, 71, 77, 79, 81] i
    (∀ s i, (seen s (heights i)).card = nums s i) ∧
      (Finset.univ.filter (fun x : Fin 81 ↦ good x = true)).card = 16 ∧
        ∀ s h,
          ((∀ x : Fin 81, x ∈ seen s h) ↔ bound s ≤ h) ∧
            ((∀ x : Fin 81, good x = true → x ∈ seen s h) ↔ unitBound s ≤ h) ∧
              ∀ x : Fin 81,
                (x ∈ seen s (bound s) ∧ x ∉ seen s (bound s - 1) ↔ x = lastC s) ∧
                  (good x = true ∧ x ∈ seen s (unitBound s) ∧ x ∉ seen s (unitBound s - 1) ↔
                    x = 80) := by
  intro disc fund oddSign code good seen bound unitBound lastC heights nums
  refine ⟨fun s i ↦ ?_, by decide +kernel, ?_⟩
  · change (MetaMathlibExt.seen s (MetaMathlibExt.heights i)).card = _; rw [setC];
    exact measures s i
  · intro s h; change ((∀ x : Fin 81, x ∈ MetaMathlibExt.seen s h) ↔ _) ∧ _
    change
      (((∀ x : Fin 81, x ∈ MetaMathlibExt.seen s h) ↔ MetaMathlibExt.bound s ≤ h) ∧
        ((∀ x : Fin 81, MetaMathlibExt.good x = true → x ∈ MetaMathlibExt.seen s h) ↔
            MetaMathlibExt.unitBound s ≤ h) ∧
          ∀ x : Fin 81,
            (x ∈ MetaMathlibExt.seen s (MetaMathlibExt.bound s) ∧
                  x ∉ MetaMathlibExt.seen s (MetaMathlibExt.bound s - 1) ↔
                x = MetaMathlibExt.lastC s) ∧
              (MetaMathlibExt.good x = true ∧
                  x ∈ MetaMathlibExt.seen s (MetaMathlibExt.unitBound s) ∧
                    x ∉ MetaMathlibExt.seen s (MetaMathlibExt.unitBound s - 1) ↔
                x = 80))
    simp only [memberC]; have g := gate s; constructor
    · exact
        ⟨fun hf ↦ ((g.1 (MetaMathlibExt.lastC s)).1.mpr rfl) ▸ hf _, fun bh x ↦
          le_trans (witnesses s x).2.2 bh⟩
    · constructor
      · exact
          ⟨fun hf ↦ (((g.1 80).2 g.2).2.mpr rfl) ▸ hf 80 g.2, fun bh x gx ↦
            le_trans (((g.1 x).2 gx).1) bh⟩
      · intro x; have bpos : 0 < MetaMathlibExt.bound s := by fin_cases s <;> decide
        have upos : 0 < MetaMathlibExt.unitBound s := by fin_cases s <;> decide
        constructor
        · rw [← (g.1 x).1]; omega
        · constructor
          · rintro ⟨gx, hx, hy⟩; apply (((g.1 x).2 gx).2).mp; omega
          · rintro rfl;
            refine ⟨g.2, ?_, ?_⟩ <;> have hh := (((g.1 80).2 g.2).2.mpr rfl) <;> omega

end MetaMathlibExt
