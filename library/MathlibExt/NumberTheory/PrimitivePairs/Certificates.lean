/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimitivePairs.Enumeration
public import MathlibExt.NumberTheory.PrimitivePairs.FastChecks
public import MathlibExt.NumberTheory.PrimitivePairs.FieldChecks

/-!
# Checking the remaining field sizes

The sieve determines the size and the prime list at every leaf. Each block gives
certificates in search order, visiting the inclusion branch first for prime sets
and the exclusion branch first for additional factors.
-/

namespace MetaMathlibExt.PrimitivePairs

private inductive Witness where
  | skip
  | bad (a b : ℕ)
  | ok (x y : ℕ)
  | ext (p : ℕ) (h : List ℕ)
  deriving DecidableEq

private def verify (q : ℕ) (ps : List ℕ) : Witness → Bool
  | .skip => [2, 3, 4, 5, 7, 9, 13, 25, 121].contains q
  | .bad a b => incompatible q a b
  | .ok x y => pairTest q ps x y
  | .ext p h => extensionTest q ps p h

private def Good (q : ℕ) (ps : List ℕ) : Prop :=
  q ∉ ({2, 3, 4, 5, 7, 9, 13, 25, 121} : Finset ℕ) → ps.toFinset = (q - 1).primeFactors →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
      ∃ x : F, IsPrimitiveRoot x (q - 1) ∧ IsPrimitiveRoot (x + x⁻¹) (q - 1)

private lemma certify {t : Cases} (w : List Witness) (h : t.run verify w = some []) :
    t.All Good := by
  refine Cases.all_of_run ?_ h
  intro q ps c hv he hs F _ _ hq
  cases c with
  | skip => exact False.elim (he (by simpa [verify] using hv))
  | bad a b => exact False.elim (incompatible_false hq (a := a) (b := b) hv)
  | ok x y => exact pair_of_test hq hs (x := x) (y := y) hv
  | ext p h => exact pair_of_extension hq hs (p := p) (h := h) hv

private def table : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
   797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
   929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
   1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
   1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
   1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367,
   1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
   1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579,
   1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693,
   1697, 1699]

-- Only inclusion of the small primes matters. Trial division here filters the range
-- to shorten the table without making the proof depend on any primality oracle.
private def candidate (n : ℕ) : Bool :=
  2 ≤ n && (List.range' 2 40).all fun k => n ≤ k || n % k != 0

set_option maxRecDepth 4096 in
private theorem table_eq : table = (List.range 1700).filter candidate := by decide +kernel

private theorem in_table (n : ℕ) (hn : n.Prime) :
    n ∈ table ∨ ∀ b ∈ table, b < n := by
  rw [table_eq]
  by_cases h : n < 1700
  · left
    refine List.mem_filter.mpr ⟨List.mem_range.mpr h, ?_⟩
    simp only [candidate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, bne_iff_ne]
    refine ⟨hn.two_le, ?_⟩
    intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hk
    exact or_iff_not_imp_left.mpr fun he hz =>
      (Nat.prime_def_lt'.mp hn).2 _ (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)
  · right
    exact fun b hb => (List.mem_range.mp (List.mem_filter.mp hb).1).trans_le (not_lt.mp h)

-- Join two blocks without unfolding all the checks below them.
private lemma join {pre : List ℕ} {k i p : ℕ}
    (ht : table.drop i = p :: table.drop (i + 1)) (hk : k + 1 ≤ (table.drop i).length)
    (left : (search (pre ++ [p]) k (table.drop (i + 1))).All Good)
    (right : (search pre (k + 1) (table.drop (i + 1))).All Good) :
    (search pre (k + 1) (table.drop i)).All Good := by
  rw [ht] at hk ⊢
  rw [search, ite_eq_right (Nat.succ_ne_zero _)]
  dsimp only
  rw [List.length_take, min_eq_left hk, ite_eq_right (lt_irrefl _)]
  split
  · trivial
  · exact ⟨left, right⟩

-- Keep the kernel reductions of large certificate blocks sequential to bound peak memory.
set_option Elab.async false

-- One distinct prime factor
private theorem block1_from_2 :
    (search [] 1 (table.drop 0)).All Good := by
  apply certify (w :=
    [.skip, .skip, .skip, .ok 5 12, .bad 3 11, .bad 5 13, .skip, .bad 2 5, .bad 2 7, .bad 2 3,
     .bad 2 13, .ext 2 [1, 1, 0], .bad 2 3, .bad 2 7, .bad 2 9, .bad 2 5, .bad 2 3, .bad 2 15,
     .ext 2 [1, 0, 0, 1, 0], .bad 2 19])
  decide +kernel

-- Two distinct prime factors
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 257 certificates in this subtree in one reduction.
private theorem block2_from_2 :
    (search [] 2 (table.drop 0)).All Good := by
  apply certify (w :=
    [.skip, .ok 14 10, .bad 5 11, .ok 3 112, .ok 13 88, .skip, .ok 5 20, .ok 14 53, .bad 5 13,
     .bad 7 139, .skip, .ok 11 31, .bad 7 31, .bad 11 59, .ext 7 [4, 5], .bad 5 29, .ok 20 85,
     .ok 7 21, .ext 17 [6, 10], .bad 5 173, .ok 17 176, .ok 7 172, .bad 5 77, .ok 13 368,
     .ok 2 8, .bad 3 17, .ok 11 148, .bad 3 7, .ok 2 53, .bad 3 167, .ok 6 13, .bad 3 67,
     .ext 3 [1, 1, 0, 0], .ok 3 137, .bad 7 23, .bad 3 89, .bad 3 107, .ok 3 217, .bad 3 5,
     .bad 3 11, .bad 3 229, .ok 8 19, .ok 8 82, .bad 3 19, .bad 3 131, .ok 17 37, .bad 3 25,
     .ok 3 153, .ok 5 19, .ext 3 [2, 2, 0, 0, 1], .bad 3 5, .bad 5 97, .ok 3 33, .bad 3 59,
     .ok 14 241, .ext 3 [2, 2, 1], .bad 3 113, .ok 3 21, .bad 3 35, .bad 11 19, .bad 3 139,
     .bad 5 7, .bad 3 193, .bad 3 23, .ok 6 29, .bad 3 91, .bad 5 109, .bad 3 13, .bad 7 11,
     .bad 3 17, .bad 5 61, .bad 3 203, .ok 10 43, .bad 3 31, .bad 5 37, .bad 3 41, .ok 2 32,
     .bad 3 13, .ok 5 145, .bad 3 155, .bad 3 7, .ext 5 [2, 1, 2], .bad 3 83, .bad 7 71,
     .bad 3 25, .ok 2 77, .bad 3 11, .ok 6 105, .ok 5 55, .bad 3 55, .bad 7 47, .bad 3 29,
     .ok 3 61, .bad 3 115, .bad 5 19, .bad 3 7, .bad 13 29, .ok 6 24, .bad 3 71, .bad 5 17,
     .bad 7 17, .bad 3 79, .bad 11 43, .bad 3 41, .bad 5 49, .bad 3 163, .bad 3 5, .ok 2 137,
     .bad 3 179, .bad 11 13, .bad 3 95, .ok 3 193, .bad 3 49, .ok 3 101, .bad 3 65, .bad 3 53,
     .ok 3 109, .ok 13 103, .bad 3 37, .ok 2 92, .bad 3 119, .bad 3 65, .ok 2 197, .bad 7 29,
     .bad 3 5, .bad 3 23, .bad 7 59, .bad 5 43, .bad 3 143, .bad 3 73, .bad 19 23, .ok 5 96,
     .bad 3 151, .bad 3 85, .ok 2 257, .ok 5 163, .bad 3 175, .bad 5 11, .bad 3 61, .bad 3 31,
     .ok 3 189, .bad 13 23, .bad 3 101, .bad 3 35, .bad 3 109, .bad 5 67, .ok 17 262, .ok 7 161,
     .bad 3 121, .ok 10 125, .bad 3 43, .bad 5 79, .bad 3 133, .bad 3 47, .bad 3 149, .bad 5 91,
     .bad 3 17, .ok 11 96, .ok 19 372, .bad 3 161, .ok 5 307, .bad 5 103, .bad 17 31, .bad 7 11,
     .bad 3 181, .bad 3 185, .ok 14 376, .bad 3 7, .ext 2 [1, 1, 0, 0], .bad 2 19, .bad 2 47,
     .bad 2 23, .bad 2 113, .bad 2 17, .bad 2 169, .bad 2 203, .bad 2 11, .bad 2 37,
     .ext 2 [1, 0, 0, 0, 0, 1], .bad 2 221, .bad 2 95, .bad 2 71, .bad 2 17, .bad 2 91,
     .bad 2 25, .bad 2 149, .bad 2 5, .bad 2 127, .bad 2 59, .bad 2 11, .bad 2 13, .bad 2 77,
     .bad 2 115, .bad 2 29, .bad 2 43, .bad 2 257, .bad 2 35, .bad 2 13, .bad 2 11, .bad 2 131,
     .bad 2 47, .bad 2 35, .bad 2 7, .bad 2 167, .bad 2 31, .bad 2 185, .bad 2 65, .bad 2 97,
     .bad 2 71, .bad 2 53, .bad 2 5, .bad 2 239, .bad 2 89, .bad 2 133, .bad 2 23, .bad 2 275,
     .bad 2 101, .bad 2 107, .bad 2 55, .bad 2 119, .bad 2 125, .bad 2 67, .bad 2 73, .bad 2 19,
     .bad 2 155, .bad 2 161, .bad 2 41, .bad 2 85, .bad 2 191, .bad 2 197, .bad 2 103,
     .bad 2 209, .bad 2 7, .bad 2 227, .bad 2 59, .bad 2 245, .bad 2 251, .bad 2 9, .bad 2 123,
     .bad 2 11, .bad 2 7, .bad 2 69, .bad 2 33, .bad 2 43, .bad 2 3, .bad 2 29, .bad 2 73,
     .bad 2 39, .bad 2 93, .bad 2 103, .bad 2 27, .bad 2 39, .bad 2 23, .bad 2 15, .bad 2 67,
     .bad 2 81, .bad 2 9])
  decide +kernel

-- 3 distinct prime factors
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 862 certificates in this subtree in one reduction.
private theorem block3_2_3_from_5 :
    (search [2, 3] 1 (table.drop 2)).All Good := by
  apply certify (w :=
    [.ok 3 24, .ok 7 115, .ok 3 504, .bad 11 31, .bad 7 13, .bad 11 41, .ok 43 1090, .ok 13 1744,
     .ok 43 251, .bad 7 193, .bad 43 157, .ok 13 325, .ok 12 1700, .bad 11 221, .bad 29 419,
     .bad 23 317, .ok 17 35, .bad 7 43, .bad 19 79, .bad 13 577, .ok 21 90, .bad 17 53,
     .bad 7 643, .ok 13 346, .bad 37 73, .bad 23 587, .ok 17 1352, .ok 24 3737, .ok 18 4609,
     .skip, .ok 7 93, .ok 26 834, .ext 19 [6, 16], .ok 19 493, .ok 13 3475, .bad 23 47,
     .bad 11 491, .bad 7 463, .ok 7 5562, .ok 34 112, .ok 11 557, .bad 17 353, .bad 7 103,
     .bad 13 277, .ok 28 877, .bad 7 1543, .ok 28 3500, .bad 13 37, .ext 7 [2, 1, 6, 3],
     .bad 11 1091, .bad 11 131, .bad 19 379, .bad 29 149, .bad 13 997, .ext 31 [19, 10],
     .ok 43 2611, .bad 43 67, .ok 17 5100, .bad 17 113, .ok 37 556, .bad 7 823, .bad 23 167,
     .bad 41 281, .ok 31 2261, .ok 12 30, .bad 5 59, .bad 29 71, .ok 6 112, .ok 11 573,
     .bad 5 247, .ok 2 192, .ok 7 2276, .bad 5 227, .bad 17 467, .bad 41 83, .bad 59 173,
     .bad 5 17, .bad 19 31, .bad 23 179, .bad 11 23, .bad 5 353, .ok 15 116, .bad 67 79,
     .ok 6 1897, .bad 5 1361, .ext 13 [6, 2], .bad 11 107, .ok 37 7825, .bad 5 101, .ok 17 1055,
     .bad 17 89, .bad 5 2117, .bad 13 349, .ok 15 60, .bad 13 181, .ok 17 848, .ok 10 4950,
     .bad 5 121, .bad 43 211, .ok 34 133, .bad 5 941, .ok 26 1500, .bad 23 263, .bad 5 269,
     .ext 97 [68, 31], .bad 37 109, .ok 29 1049, .bad 5 1613, .bad 19 283, .ok 15 5750,
     .ok 13 44, .ok 10 519, .bad 7 163, .ok 34 75, .ok 10 228, .bad 5 119, .bad 5 1307,
     .ok 11 1632, .ok 3 3568, .bad 7 19, .ok 18 906, .ok 5 164, .ok 24 2021, .bad 29 41,
     .bad 5 713, .bad 5 53, .bad 5 581, .bad 13 61, .ok 5 5233, .ok 20 852, .ok 7 2044,
     .ext 23 [13, 2], .bad 37 157, .bad 5 317, .bad 7 97, .bad 7 151, .ok 7 1818, .bad 5 1901,
     .ok 13 1801, .ok 15 860, .bad 5 169, .bad 7 1207, .ok 29 59, .bad 5 203, .bad 5 47,
     .bad 17 179, .bad 19 37, .ok 12 3815, .bad 7 43, .bad 71 89, .ok 6 137, .ok 10 213,
     .bad 7 67, .bad 5 1217, .bad 5 281, .bad 11 383, .ok 20 67, .ok 5 1628, .ok 5 380,
     .ext 53 [8, 3], .bad 5 337, .ext 5 [2, 1, 1, 4], .bad 7 1159, .ok 34 640, .bad 41 137,
     .ok 7 364, .bad 5 749, .bad 11 227, .ok 7 1077, .ok 5 3001, .bad 5 1997, .ok 5 67,
     .bad 5 347, .ok 21 138, .bad 11 43, .ok 19 406, .bad 5 551, .ok 6 6892, .bad 5 41,
     .ok 42 455, .ok 14 233, .bad 11 167, .bad 7 787, .ok 35 222, .bad 7 991, .bad 5 49,
     .ok 7 2106, .bad 19 43, .bad 31 79, .bad 5 1469, .bad 23 71, .bad 59 83, .bad 5 653,
     .bad 7 1399, .ok 23 2294, .bad 5 23, .bad 11 197, .ext 7 [3, 3, 3], .bad 67 97, .bad 13 79,
     .ok 12 1295, .bad 5 1847, .ok 31 164, .bad 7 619, .bad 5 137, .ok 14 454, .bad 47 131,
     .ok 26 360, .bad 5 1733, .ext 37 [20, 28], .bad 5 821, .bad 11 83, .bad 7 391, .ok 7 4698,
     .bad 5 73, .bad 13 421, .bad 41 89, .ok 5 2924, .ok 2 72, .bad 5 127, .bad 5 83,
     .bad 89 107, .bad 11 113, .ok 21 376, .ok 11 137, .bad 7 907, .ok 2 417, .bad 5 497,
     .bad 29 257, .bad 7 79, .ok 37 664, .ok 38 2261, .bad 5 221, .ok 10 1004, .ext 47 [14, 39],
     .bad 5 53, .bad 7 631, .bad 11 73, .bad 5 7, .bad 7 103, .ok 22 236, .ok 10 1107,
     .bad 37 127, .ok 2 177, .bad 5 209, .bad 13 241, .ok 32 913, .bad 17 41, .ok 11 201,
     .bad 5 1253, .bad 7 199, .ok 5 1676, .bad 5 557, .ok 13 7081, .ok 19 2657, .bad 11 17,
     .bad 73 79, .bad 13 43, .bad 5 67, .ok 19 2134, .ok 15 214, .ok 6 937, .bad 17 197,
     .bad 5 149, .bad 7 319, .bad 37 181, .ok 28 613, .bad 5 893, .bad 13 229, .ok 13 4821,
     .ok 7 1708, .ok 6 192, .bad 5 1643, .bad 23 29, .ok 6 1672, .bad 5 1199, .bad 5 89,
     .bad 31 43, .bad 7 571, .bad 7 127, .bad 5 533, .ok 22 1112, .ok 19 1609, .ext 73 [33, 34],
     .bad 11 323, .bad 5 1421, .bad 13 19, .ok 23 505, .bad 5 443, .bad 7 949, .bad 17 29,
     .bad 7 211, .bad 43 103, .bad 5 197, .ok 15 1590, .bad 17 521, .bad 11 179, .bad 5 1181,
     .bad 31 127, .ok 10 2372, .bad 7 37, .bad 5 31, .bad 23 101, .ok 22 6039, .bad 11 47,
     .ok 2 777, .bad 5 929, .ok 10 320, .bad 19 163, .bad 7 1327, .bad 5 413, .bad 11 563,
     .ok 13 2554, .bad 23 359, .ok 3 192, .bad 7 121, .ok 12 1070, .bad 5 1523, .bad 5 113,
     .ok 24 800, .ok 33 3110, .ok 22 176, .bad 5 677, .bad 37 61, .bad 7 967, .ok 7 2586,
     .bad 5 361, .bad 11 29, .bad 5 191, .bad 7 409, .bad 31 277, .bad 7 13, .bad 23 83,
     .bad 5 229, .bad 19 67, .bad 11 347, .bad 5 509, .bad 17 449, .bad 7 727, .bad 5 71,
     .ok 6 892, .ok 5 1280, .ok 23 208, .bad 5 17, .ok 6 5317, .bad 13 109, .bad 7 607,
     .ok 5 1705, .bad 29 293, .bad 5 1133, .ok 6 312, .bad 7 157, .bad 5 659, .ok 13 295,
     .ext 13 [11, 12, 10], .bad 11 599, .bad 5 293, .bad 23 191, .bad 29 101, .bad 5 1757,
     .ok 14 4616, .bad 13 31, .bad 17 71, .bad 7 517, .bad 5 161, .bad 19 127, .ok 15 980,
     .ok 7 237, .bad 5 193, .ok 15 444, .bad 7 919, .bad 7 61, .ok 3 856, .bad 5 767, .ok 20 148,
     .ok 15 356, .ok 6 6397, .bad 5 341, .ok 19 2441, .bad 7 487, .bad 17 401, .ok 15 337,
     .bad 5 263, .ok 5 2371, .ok 5 356, .bad 11 239, .bad 5 1577, .ok 7 508, .bad 7 751,
     .bad 5 701, .bad 43 163, .bad 5 19, .ok 11 1046, .bad 17 251, .bad 13 73, .bad 5 569,
     .bad 7 1219, .bad 7 271, .ok 14 4484, .ok 5 2281, .bad 5 1517, .ok 10 60, .bad 5 299,
     .ok 5 2695, .ok 21 116, .bad 7 61, .ok 5 1201, .bad 43 139, .bad 5 797, .bad 13 613,
     .bad 5 107, .bad 7 229, .bad 11 437, .ok 6 897, .bad 5 641, .ok 10 1506, .bad 13 493,
     .ok 5 2569, .bad 5 1709, .bad 11 53, .ok 3 1168, .bad 13 31, .bad 5 233, .bad 7 499,
     .bad 17 137, .bad 5 1397, .ok 29 2759, .ok 5 248, .bad 17 107, .bad 5 1091, .ok 20 202,
     .ok 15 500, .bad 5 97, .bad 7 1039, .bad 13 373, .ok 32 593, .bad 5 371, .ok 14 4385,
     .ok 5 500, .ok 2 1857, .ok 10 752, .ok 13 6289, .bad 5 989, .ok 17 244, .bad 41 47,
     .ok 2 2892, .bad 5 257, .ok 32 3283, .bad 7 367, .bad 5 1541, .bad 11 467, .bad 5 131,
     .bad 13 151, .bad 7 841, .bad 7 187, .bad 5 157, .ok 15 364, .bad 47 167, .ok 10 1580,
     .bad 7 97, .bad 5 407, .bad 17 359, .bad 23 59, .bad 13 313, .ok 5 1633, .bad 79 103,
     .bad 5 217, .bad 7 109, .ok 21 1219, .ext 19 [13, 11, 3], .bad 5 61, .bad 17 269,
     .ok 11 1397, .bad 7 871, .ok 5 320, .bad 7 337, .bad 5 283, .bad 11 13, .bad 53 89,
     .bad 5 629, .bad 19 331, .ok 6 692, .ok 3 1648, .bad 7 151, .bad 5 329, .ok 5 2965,
     .bad 11 299, .ok 5 2636, .bad 5 167, .ok 24 1797, .ok 30 4284, .ok 2 837, .bad 5 1001,
     .bad 47 71, .ok 5 4009, .bad 5 179, .ok 3 1792, .bad 13 619, .ok 19 584, .bad 5 1073,
     .bad 7 73, .bad 23 311, .ok 3 608, .ok 3 1816, .bad 5 1631, .bad 7 37, .ok 20 1923,
     .bad 5 29, .bad 11 659, .bad 23 41, .bad 11 257, .bad 5 377, .ok 5 3397, .ok 7 1084,
     .ok 7 4314, .bad 11 89, .bad 5 587, .bad 19 103, .ok 2 2937, .bad 7 559, .bad 5 313,
     .bad 17 59, .bad 31 97, .bad 5 401, .bad 7 859, .bad 19 211, .ok 5 3212, .ok 6 872,
     .bad 5 623, .bad 31 67, .ok 2 3117, .ok 15 2230, .bad 5 43, .bad 11 293, .bad 7 307,
     .bad 5 1289, .ok 7 621, .ok 10 771, .ok 17 1359, .bad 41 53, .bad 7 19, .bad 5 869,
     .bad 31 37, .bad 19 181, .ok 5 1381, .bad 13 529, .bad 5 917, .bad 19 61, .bad 5 139,
     .bad 7 331, .ok 10 705, .bad 41 113, .bad 7 169, .ok 5 1424, .bad 5 473, .bad 41 173,
     .ok 43 153, .bad 5 239, .ok 33 2856, .ok 2 1197, .bad 5 1433, .bad 17 281, .bad 7 181,
     .bad 29 131, .bad 17 149, .bad 71 107, .bad 5 1013, .bad 13 103, .bad 5 803, .ok 15 372,
     .bad 7 1147, .bad 53 101, .bad 29 47, .bad 61 67, .bad 5 109, .ok 7 1564, .bad 5 11,
     .bad 7 589, .ok 6 2297, .bad 23 239, .ok 30 543, .bad 5 839, .ok 24 1306, .bad 7 799,
     .bad 5 287, .bad 13 331, .bad 19 151, .ok 10 4026, .ok 10 1023, .ok 11 800, .bad 11 263,
     .bad 5 1157, .bad 11 137, .ok 3 3016, .bad 23 131, .bad 5 241, .ok 5 931, .bad 7 661,
     .bad 5 617, .bad 31 199, .ok 10 168, .bad 5 947, .bad 7 451, .bad 59 107, .bad 5 323,
     .bad 29 167, .ok 6 2697, .bad 11 587, .ok 3 1088, .bad 7 697, .ok 6 2717, .bad 5 1301,
     .ok 5 1003, .ok 5 2000, .bad 5 133, .bad 61 109, .bad 7 241, .ok 2 2532, .ok 11 931,
     .bad 5 1349, .ok 18 490, .bad 5 1019, .bad 43 79, .ok 11 5569, .ok 7 761, .bad 5 211,
     .ok 5 1412, .bad 13 541, .bad 19 97, .ok 12 2315, .bad 5 737, .ok 13 3981, .ok 20 1607,
     .bad 11 509, .ok 14 814, .bad 5 1493, .ok 12 795, .bad 5 1127, .bad 13 289, .bad 11 683,
     .bad 11 173, .bad 13 439, .bad 5 761, .bad 7 1087, .ok 3 1328, .bad 59 101, .bad 29 137,
     .bad 5 1589, .bad 7 289, .ok 30 3468, .bad 5 809, .ok 3 1392, .ok 29 2614, .bad 5 833,
     .bad 5 419, .bad 61 103, .bad 59 71, .bad 13 163, .bad 5 1271, .bad 19 223, .bad 5 431,
     .bad 23 281, .bad 31 139, .ok 5 1327, .ok 6 5512, .bad 5 881, .ok 3 1496, .bad 5 1343,
     .bad 11 37, .bad 5 91, .ok 10 2057, .ok 21 1754, .bad 11 19, .bad 5 1379, .ok 5 1844,
     .bad 5 467, .bad 47 149, .bad 7 667, .ok 37 2098, .bad 7 1021, .bad 5 953, .bad 29 83,
     .ok 2 3612, .ok 11 3949, .bad 5 491, .bad 37 199, .ok 14 1066, .bad 5 503, .bad 19 397,
     .bad 47 107, .bad 7 361, .bad 11 689, .bad 31 163, .bad 13 199, .ok 3 5176, .bad 7 739,
     .bad 23 113, .bad 5 1559, .ok 21 516, .bad 5 527, .bad 7 1129, .bad 11 479, .ok 2 1332,
     .bad 13 409, .bad 5 539, .bad 17 317, .bad 13 211, .bad 5 1097, .ok 24 1984, .bad 11 503,
     .bad 7 397, .ok 5 2228, .ok 12 1180, .bad 5 1121, .bad 5 23, .ok 18 1615, .bad 37 79,
     .bad 5 1169, .bad 7 421, .bad 71 83, .bad 5 599, .bad 53 113, .ok 11 560, .ok 13 2335,
     .bad 5 611, .bad 41 149, .bad 53 59, .bad 13 37, .bad 43 73, .ok 24 2901, .bad 17 191,
     .bad 43 151, .bad 7 67, .bad 5 1313, .ok 14 1208, .bad 5 1337, .bad 31 109, .bad 29 233,
     .bad 5 683, .ok 6 5697, .bad 23 149, .bad 7 979, .ok 12 1455, .bad 5 277, .bad 13 271,
     .bad 5 1409, .ok 30 1335, .bad 11 647, .bad 5 719, .bad 7 1027, .ok 13 568, .ok 5 4333,
     .ok 3 2432, .bad 5 1457, .bad 13 283, .bad 7 1051, .bad 7 529, .bad 5 1481, .bad 5 743,
     .bad 17 437, .bad 7 541, .ok 5 4549, .ok 5 1544, .bad 7 157, .bad 17 227, .ok 6 6437,
     .bad 11 353, .bad 5 1553, .ok 3 2616, .bad 17 461, .bad 5 791, .ok 13 1844, .bad 7 577,
     .bad 17 239, .ok 18 2523, .bad 11 377, .bad 7 601, .bad 5 851, .bad 5 863, .ok 5 2623,
     .bad 53 83, .bad 5 887, .bad 7 13, .ok 3 3008, .bad 7 649, .ok 5 1832, .bad 5 923,
     .ok 23 2040, .ok 19 3002, .ok 6 3992, .bad 5 971, .bad 31 157, .bad 13 379, .bad 11 449,
     .bad 7 709, .bad 5 199, .bad 5 1007, .ok 3 3416, .bad 37 139, .bad 5 1031, .ok 2 2592,
     .bad 19 277, .bad 17 311, .bad 7 757, .ok 5 3199, .ok 3 3632, .bad 7 781, .bad 5 1103,
     .bad 5 223, .ok 6 4692, .ok 13 2185, .ok 3 3792, .bad 7 817, .bad 7 829, .ok 3 3888,
     .bad 11 533, .bad 17 347, .bad 19 313, .bad 31 193, .bad 5 1211, .ok 34 928, .bad 5 1223,
     .bad 11 557, .bad 23 269, .ok 7 4435, .bad 5 1247, .bad 5 1259, .bad 7 901, .ok 5 2552,
     .ok 2 3192, .bad 5 1283, .bad 11 593, .ok 3 4368, .bad 7 937, .bad 29 227, .ok 10 672,
     .bad 5 1331, .ok 7 4795, .bad 23 293, .bad 5 271, .ok 3 4608, .bad 11 629, .bad 7 997,
     .ok 5 2816, .bad 19 373, .bad 17 419, .ok 21 3771, .ok 10 5055, .bad 29 251, .bad 67 109,
     .bad 41 179, .bad 5 59, .bad 83 89, .bad 13 571, .bad 5 1499, .bad 5 1511, .bad 79 97,
     .bad 5 307, .ok 18 4723, .bad 5 1547, .bad 61 127, .bad 43 181])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 359 certificates in this subtree in one reduction.
private theorem block3_2_from_5 :
    (search [2] 2 (table.drop 2)).All Good := by
  apply certify (w :=
    [.ok 7 68, .ok 6 88, .bad 47 73, .bad 3 13, .bad 3 817, .bad 17 103, .bad 3 47, .bad 3 109,
     .bad 3 2287, .ok 8 271, .bad 13 29, .bad 3 389, .ok 3 97, .bad 37 53, .bad 3 467,
     .ok 3 2337, .bad 3 187, .bad 3 1307, .ok 3 937, .bad 19 59, .ok 13 3632, .bad 3 1867,
     .bad 3 83, .ok 46 2871, .bad 3 37, .bad 7 173, .bad 19 29, .bad 3 917, .bad 13 17,
     .bad 3 269, .bad 3 367, .bad 3 49, .bad 47 103, .bad 31 71, .ok 3 297, .bad 3 163,
     .bad 3 587, .bad 7 503, .ok 8 90, .bad 19 89, .bad 3 217, .ok 10 2936, .bad 3 29,
     .bad 3 1127, .ok 8 496, .ok 3 177, .bad 3 289, .bad 3 347, .ok 3 697, .bad 3 1387,
     .bad 3 19, .bad 7 59, .bad 23 37, .bad 3 1417, .bad 11 31, .bad 3 7, .bad 3 227,
     .bad 19 179, .ok 3 457, .bad 3 907, .ok 21 112, .bad 23 157, .bad 3 317, .bad 3 127,
     .ok 2 953, .ok 7 442, .bad 3 1267, .bad 3 169, .ok 3 1017, .bad 3 77, .ok 17 491, .ok 2 233,
     .bad 3 767, .bad 3 307, .bad 7 263, .bad 3 409, .bad 3 97, .ok 2 728, .bad 7 83, .bad 3 967,
     .bad 3 43, .bad 11 211, .ok 23 307, .bad 3 517, .bad 3 23, .bad 7 443, .bad 17 73,
     .bad 3 827, .bad 7 53, .bad 3 617, .bad 3 247, .ok 6 253, .bad 3 329, .bad 3 137,
     .bad 7 293, .ok 2 413, .bad 3 547, .bad 17 193, .ok 14 168, .bad 3 239, .bad 3 287,
     .ok 3 577, .bad 3 1147, .bad 3 157, .ok 29 1164, .ok 2 473, .bad 3 209, .bad 3 59,
     .bad 11 241, .ok 2 533, .bad 3 707, .bad 3 197, .bad 13 227, .ok 10 1073, .bad 3 787,
     .bad 13 47, .bad 3 113, .bad 3 407, .ok 11 233, .bad 11 61, .bad 3 1117, .bad 3 149,
     .bad 7 383, .bad 3 79, .bad 7 29, .bad 3 947, .bad 17 43, .bad 3 487, .bad 23 127,
     .bad 7 113, .bad 3 527, .bad 29 109, .bad 3 277, .bad 11 151, .bad 3 41, .bad 3 11,
     .bad 13 137, .ok 18 72, .bad 3 647, .bad 3 337, .bad 43 47, .ok 28 654, .bad 3 229,
     .bad 3 119, .ok 8 811, .ok 2 548, .bad 3 727, .bad 3 377, .bad 7 323, .bad 31 41,
     .bad 3 847, .bad 3 437, .ok 2 1313, .bad 3 457, .ok 2 1373, .bad 13 107, .bad 3 103,
     .bad 3 497, .bad 11 271, .ok 11 1110, .bad 3 1007, .ok 10 1424, .bad 3 349, .bad 7 233,
     .bad 3 557, .bad 3 577, .bad 3 199, .ok 18 1326, .bad 3 637, .ok 2 968, .bad 3 73,
     .bad 11 181, .ok 7 1515, .bad 23 97, .bad 3 757, .bad 29 79, .bad 3 259, .bad 3 797,
     .ok 14 1564, .bad 3 31, .bad 3 857, .bad 3 877, .bad 3 299, .ok 7 1169, .bad 17 163,
     .bad 3 937, .bad 19 149, .bad 3 977, .bad 37 83, .bad 3 1037, .bad 31 101, .bad 3 1057,
     .bad 5 31, .bad 3 565, .bad 13 83, .bad 3 103, .ok 12 1989, .bad 3 719, .ok 13 108,
     .bad 3 137, .bad 5 493, .bad 3 61, .bad 3 263, .bad 3 425, .bad 5 73, .ok 2 1277,
     .ext 3 [1, 1, 1, 2, 2, 2], .bad 31 47, .bad 3 971, .ok 7 212, .ok 20 1437, .bad 3 53,
     .ok 5 577, .bad 3 635, .bad 3 89, .bad 3 23, .bad 13 41, .bad 3 355, .ok 3 713, .bad 17 19,
     .bad 5 451, .bad 3 215, .ok 12 764, .bad 3 859, .bad 11 37, .bad 3 271, .bad 5 13,
     .bad 3 145, .bad 11 79, .bad 3 193, .bad 3 173, .bad 17 61, .bad 3 691, .bad 5 23,
     .bad 3 383, .ok 5 924, .bad 3 67, .bad 5 241, .bad 3 803, .ok 2 332, .bad 3 439,
     .ok 27 2465, .ok 7 644, .bad 3 55, .ok 8 525, .bad 3 551, .bad 3 95, .ok 14 1601,
     .bad 3 313, .ok 5 756, .bad 5 199, .bad 3 221, .bad 3 341, .bad 5 409, .bad 3 41,
     .ok 11 1017, .ok 5 703, .bad 3 775, .bad 29 43, .bad 3 277, .bad 3 151, .bad 5 283,
     .bad 3 481, .ok 2 752, .bad 3 509, .ok 5 955, .bad 3 593, .bad 5 367, .bad 19 101,
     .bad 3 649, .ok 7 1796, .bad 3 235, .bad 3 733, .bad 3 761, .ok 8 1470, .ok 10 737,
     .bad 23 109, .bad 7 41, .bad 3 191, .bad 5 229, .bad 3 763, .bad 3 125, .bad 7 107,
     .bad 3 499, .ok 2 212, .bad 3 31, .bad 7 239, .bad 3 169, .ok 3 341, .bad 3 25, .bad 3 71,
     .ok 3 429, .ok 5 415, .bad 3 455, .bad 5 163, .bad 3 181, .bad 3 301, .bad 5 361, .ok 5 384,
     .bad 3 631, .bad 3 115, .ok 2 1037, .bad 3 389, .bad 3 433, .bad 17 79, .bad 5 59,
     .bad 3 521, .ok 7 1155, .bad 37 47, .bad 3 203, .bad 3 653, .ok 6 80, .bad 3 295,
     .bad 29 61, .bad 3 55, .bad 23 43, .bad 3 659, .ok 7 435, .bad 3 133, .bad 5 151,
     .bad 3 503, .bad 3 269, .ok 12 953, .bad 3 107, .bad 5 77, .bad 11 97, .bad 3 373,
     .ok 5 739, .bad 7 197, .bad 5 307, .bad 3 529, .bad 3 581, .ok 5 744, .bad 3 211, .ok 5 264,
     .bad 3 431, .bad 3 29, .bad 5 313, .bad 3 329, .ok 3 661, .bad 5 211, .ok 2 632, .bad 3 155,
     .bad 7 209, .bad 3 533, .bad 3 601, .bad 5 7, .bad 3 583, .ok 7 795, .bad 3 131, .bad 3 469,
     .ok 19 1496, .bad 3 545, .ok 5 720, .bad 3 445, .ok 6 244, .bad 13 131, .bad 3 629,
     .bad 7 257])
  decide +kernel

private theorem block3_from_3 :
    (search [] 3 (table.drop 1)).All Good := by
  apply certify (w :=
    [.bad 2 53, .bad 2 23, .bad 2 2573, .bad 2 263, .bad 2 919, .bad 2 1313, .bad 2 79,
     .bad 2 1103, .bad 2 197, .bad 2 1969, .bad 2 473, .bad 2 827, .bad 2 2363, .bad 2 709,
     .bad 2 4253, .bad 2 83, .bad 2 227, .bad 2 413, .bad 2 2063, .bad 2 31, .bad 2 619,
     .bad 2 743, .bad 2 557, .bad 2 49, .bad 2 317, .bad 2 61, .bad 2 293, .bad 2 1463,
     .bad 2 439, .ext 2 [1, 1, 1, 0, 0, 0, 0, 1], .bad 2 319, .bad 2 383, .bad 2 1913,
     .bad 2 287, .bad 2 143, .bad 2 713, .bad 2 107, .bad 2 1283, .bad 2 173, .bad 2 863,
     .bad 2 259, .bad 2 1553, .bad 2 109, .bad 2 17, .bad 2 653, .bad 2 233, .bad 2 1163,
     .bad 2 349, .bad 2 139, .bad 2 347, .bad 2 833, .bad 2 77, .bad 2 769, .bad 2 923,
     .bad 2 323, .bad 2 1613, .bad 2 121, .bad 2 353, .bad 2 529, .bad 2 199, .bad 2 1193,
     .bad 2 443, .bad 2 83, .bad 2 229, .bad 2 1373, .bad 2 503, .bad 2 377, .bad 2 533,
     .bad 2 799, .bad 2 137, .bad 2 1643, .bad 2 593, .bad 2 623, .bad 2 167, .bad 2 91,
     .bad 2 379, .bad 2 773, .bad 2 803, .bad 2 409, .bad 2 53, .bad 2 953, .bad 2 983,
     .bad 2 257, .bad 2 1043, .bad 2 559, .bad 2 1133, .bad 2 589, .bad 2 1223, .bad 2 1253,
     .bad 2 649, .bad 2 1343, .bad 2 679, .bad 2 1433, .bad 2 181, .bad 2 739, .bad 2 1493,
     .bad 2 1583, .bad 2 29, .bad 2 1271, .bad 2 809, .bad 2 347, .bad 2 65, .bad 2 137,
     .bad 2 239, .bad 2 205, .bad 2 1229, .bad 2 179, .bad 2 625, .bad 2 67, .bad 2 25,
     .bad 2 1397, .bad 2 599, .bad 2 121, .bad 2 725, .bad 2 305, .bad 2 457, .bad 2 163,
     .bad 2 977, .bad 2 389, .bad 2 583, .bad 2 431, .bad 2 323, .bad 2 113, .bad 2 247,
     .bad 2 557, .bad 2 155, .bad 2 641, .bad 2 11, .bad 2 373, .bad 2 767, .bad 2 415,
     .bad 2 109, .bad 2 935, .bad 2 1019, .bad 2 1061, .bad 2 541, .bad 2 281, .bad 2 1145,
     .bad 2 1187, .bad 2 215, .bad 2 161, .bad 2 281, .bad 2 421, .bad 2 157, .bad 2 941,
     .bad 2 95, .bad 2 1139, .bad 2 479, .ext 2 [1, 0, 0, 0, 1, 1, 0, 0, 1, 0], .bad 2 611,
     .bad 2 677, .bad 2 355, .bad 2 97, .bad 2 875, .bad 2 487, .bad 2 1007, .bad 2 83,
     .bad 2 995, .bad 2 371, .bad 2 139, .bad 2 449, .bad 2 283, .bad 2 605, .bad 2 361,
     .bad 2 25, .bad 2 839, .bad 2 917, .bad 2 517, .bad 2 485, .bad 2 587, .bad 2 185,
     .bad 2 791, .bad 2 59, .bad 2 41, .bad 2 827, .bad 2 221, .bad 2 193, .bad 2 337,
     .bad 2 963, .bad 2 57, .bad 2 1593, .bad 2 569, .bad 2 149, .bad 2 93, .bad 2 333,
     .bad 2 403, .bad 2 127, .bad 2 543, .bad 2 81, .bad 2 359, .bad 2 753, .bad 2 823,
     .bad 2 179, .bad 2 117, .bad 2 523, .bad 2 553])
  decide +kernel

private theorem count3 : (search [] 3 (table.drop 0)).All Good := by
  refine join (p := 2) rfl (by decide +kernel) ?_ ?_
  · refine join (p := 3) rfl (by decide +kernel) ?_ ?_
    · exact block3_2_3_from_5
    · exact block3_2_from_5
  · exact block3_from_3

-- 4 distinct prime factors
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 1308 certificates in this subtree in one reduction.
private theorem block4_2_3_5_from_7 :
    (search [2, 3, 5] 1 (table.drop 3)).All Good := by
  apply certify (w :=
    [.ok 2 108, .ok 14 1380, .bad 41 251, .ok 12 30025, .ok 37 946, .ok 6 6132, .bad 23 2237,
     .bad 59 89, .bad 11 3341, .ok 10 23636, .ok 10 118136, .ok 3 424, .bad 11 401, .ok 7 26468,
     .bad 23 137, .ok 10 19856, .bad 19 829, .ok 13 59379, .bad 61 1291, .bad 31 61,
     .bad 101 131, .bad 37 2503, .bad 13 727, .bad 83 797, .ok 22 19352, .bad 53 107,
     .bad 19 2089, .ok 35 27576, .ok 52 12156, .bad 23 5177, .bad 17 5003, .ok 3 34024,
     .ok 2 213, .bad 17 173, .bad 11 1871, .bad 11 191, .bad 61 241, .bad 17 6053, .ok 2 5253,
     .bad 31 2371, .ok 10 47261, .bad 13 97, .ok 46 4073, .bad 29 2129, .ok 17 1129,
     .ok 10 39701, .bad 17 109, .bad 19 199, .bad 47 563, .bad 41 461, .bad 13 10177, .bad 11 71,
     .bad 11 1031, .bad 163 487, .ok 56 27394, .bad 13 2617, .ok 2 51033, .ext 29 [15, 28],
     .ok 31 1359, .ok 92 39016, .ok 65 1293, .ok 71 4212, .ok 17 17312, .bad 13 8077, .ok 22 595,
     .bad 13 1357, .bad 19 6499, .ok 23 4406, .bad 193 457, .ext 251 [208, 231], .ok 13 4666,
     .bad 11 4811, .bad 103 367, .bad 37 613, .bad 151 751, .ok 41 21615, .ext 41 [17, 35],
     .bad 19 619, .bad 191 431, .bad 31 271, .bad 127 463, .bad 97 433, .ext 71 [38, 42],
     .ok 23 1557, .bad 11 2291, .ok 51 56875, .ok 22 2084, .bad 53 1997, .bad 19 3979,
     .ok 51 39186, .bad 11 12371, .ok 79 547, .bad 43 547, .bad 53 317, .bad 11 10691,
     .bad 167 503, .bad 17 593, .bad 41 1721, .bad 13 3877, .ok 11 13757, .bad 257 353,
     .bad 11 611, .ok 52 10003, .ok 41 10695, .ok 38 4813, .ok 101 66969, .bad 31 1951,
     .ok 68 661, .bad 13 7237, .bad 17 3953, .bad 61 661, .bad 73 1657, .ok 11 9786,
     .ok 19 28314, .bad 11 7331, .bad 37 1453, .bad 19 5659, .ok 11 312, .ok 37 2196,
     .bad 73 547, .bad 13 127, .bad 7 2593, .bad 37 223, .bad 7 5893, .ok 7 715, .ok 2 5448,
     .ok 7 2129, .bad 17 3203, .bad 53 467, .ok 11 2712, .bad 37 883, .ok 2 7428, .bad 41 1811,
     .bad 7 1273, .bad 13 3427, .ok 18 25264, .ok 13 67867, .ok 2 333, .bad 53 137, .ok 2 39933,
     .ok 47 1241, .bad 31 1171, .bad 29 569, .bad 17 4853, .bad 7 283, .bad 23 947, .ok 2 4953,
     .bad 59 839, .bad 13 457, .bad 19 181, .bad 7 4243, .bad 71 251, .bad 193 277, .ok 23 942,
     .bad 13 1117, .bad 7 943, .bad 79 919, .bad 61 541, .bad 17 233, .bad 7 127, .ok 37 3248,
     .ext 109 [52, 62], .bad 191 311, .bad 29 1229, .bad 19 139, .bad 113 257, .bad 43 307,
     .bad 13 5077, .ext 89 [24, 4], .ext 199 [16, 42], .ok 7 6796, .bad 7 10183, .ok 7 1516,
     .ext 241 [46, 13], .bad 17 1553, .bad 7 2263, .ok 13 30475, .ok 19 22529, .bad 59 179,
     .bad 7 7543, .bad 13 2437, .ok 57 4133, .ok 61 17719, .bad 53 797, .ok 7 48282, .bad 17 23,
     .bad 11 461, .bad 19 3469, .ok 3 1304, .bad 101 251, .bad 7 199, .ok 24 34556, .ok 26 1152,
     .bad 7 2173, .ok 2 2928, .bad 59 1289, .ok 18 27644, .ok 31 3089, .ok 29 3176, .ok 3 11704,
     .ok 12 4400, .bad 37 1423, .bad 7 4513, .bad 11 71, .ok 6 8457, .bad 47 83, .bad 7 7243,
     .ok 37 9524, .ok 66 669, .bad 29 1049, .ok 23 2058, .bad 19 3079, .bad 7 1003, .bad 11 3191,
     .ok 31 12260, .bad 23 2747, .bad 7 223, .bad 17 1193, .bad 29 269, .bad 43 907, .bad 31 151,
     .bad 11 5531, .bad 7 3343, .bad 19 739, .ok 29 26657, .bad 73 577, .ok 7 453, .bad 47 863,
     .ok 51 12593, .bad 11 851, .bad 17 2753, .ok 86 6943, .ext 79 [2, 49], .bad 41 761,
     .bad 97 193, .bad 7 8023, .bad 7 1783, .ok 73 40249, .ok 44 12808, .bad 109 229,
     .bad 103 727, .ok 29 20686, .bad 7 73, .bad 13 667, .ok 24 1831, .bad 7 6193, .bad 41 311,
     .bad 37 1723, .ok 50 938, .bad 19 1369, .bad 7 1093, .bad 29 1319, .ok 54 4560, .bad 59 389,
     .bad 47 293, .bad 31 2221, .bad 109 379, .ok 35 881, .ok 6 14457, .ok 11 1866, .bad 7 3643,
     .ok 30 2989, .ok 2 26013, .bad 11 1391, .ok 2 4593, .bad 197 233, .ok 50 21532, .bad 13 157,
     .bad 79 439, .ext 101 [46, 95], .ok 7 7293, .ok 7 1756, .bad 71 431, .bad 7 2623,
     .bad 13 4237, .bad 7 583, .bad 23 887, .ok 13 7546, .bad 7 1249, .ok 41 9893, .ok 35 6797,
     .ok 13 34537, .ok 11 20041, .bad 19 859, .bad 11 4451, .bad 7 4663, .bad 97 673, .ok 12 250,
     .ok 26 7941, .ok 2 1428, .ok 37 35162, .ok 22 5852, .bad 29 59, .ok 2 16248, .bad 17 503,
     .ok 7 18329, .bad 7 733, .bad 113 227, .ok 39 5564, .ok 10 41564, .bad 7 163, .ok 2 10833,
     .ok 2 2853, .bad 11 2591, .bad 11 311, .bad 7 9283, .bad 7 349, .bad 31 331, .bad 29 61,
     .ok 6 25657, .ok 14 177, .ok 14 34052, .bad 13 877, .bad 7 8143, .ok 51 3941, .bad 23 1487,
     .ok 11 16801, .ok 13 9484, .ok 22 644, .ext 151 [88, 5], .ok 23 3592, .bad 7 5863,
     .bad 7 1303, .bad 31 1471, .ok 23 21436, .bad 17 1073, .ok 41 4045, .ext 191 [10, 63],
     .ok 12 300, .bad 59 269, .bad 7 493, .bad 13 1327, .bad 19 109, .bad 47 1013, .bad 11 941,
     .bad 7 7393, .ok 2 3108, .ok 75 30712, .bad 31 601, .bad 11 5081, .ok 6 1157, .ok 11 25981,
     .bad 67 103, .ok 31 17838, .bad 41 101, .bad 127 163, .ok 31 11250, .bad 13 4777,
     .bad 7 5323, .bad 11 251, .bad 37 373, .bad 7 169, .bad 19 2179, .ok 14 19532, .ok 22 273,
     .bad 7 3943, .ok 28 8900, .ok 17 35086, .bad 61 181, .ok 56 14842, .bad 11 3011,
     .bad 71 311, .bad 13 3397, .bad 13 67, .bad 23 1097, .bad 19 229, .ok 7 9329, .bad 7 373,
     .bad 31 421, .bad 41 191, .bad 7 799, .bad 13 139, .ok 21 933, .ok 13 31066, .bad 7 1243,
     .bad 41 1061, .bad 23 227, .bad 43 607, .ok 38 6220, .bad 11 4271, .ext 59 [36, 46],
     .ok 21 6650, .bad 53 197, .ok 23 40876, .ok 63 21938, .ok 13 1084, .bad 13 2677,
     .bad 7 2983, .ok 33 8470, .ok 38 1137, .bad 11 2531, .ok 17 45872, .bad 7 19, .bad 11 2621,
     .ok 10 4196, .ok 38 14111, .ok 34 937, .bad 7 1993, .bad 11 761, .ok 22 5729, .ok 3 16744,
     .ok 2 933, .bad 23 109, .bad 71 131, .bad 7 949, .ok 18 5289, .ok 2 13953, .ok 10 15077,
     .ok 13 23192, .ext 61 [31, 4], .bad 11 1691, .ok 7 3196, .bad 41 1361, .bad 7 4783,
     .bad 7 1063, .ok 7 10636, .bad 13 1717, .bad 23 647, .ok 58 42390, .ok 23 1317, .bad 11 101,
     .bad 67 613, .bad 7 793, .ok 3 18504, .ok 39 1491, .ok 2 8328, .bad 97 103, .bad 11 4541,
     .bad 17 1763, .ok 10 2009, .bad 17 653, .ok 6 46257, .ok 6 5557, .ok 2 16653, .bad 13 1537,
     .ok 33 3532, .ext 149 [15, 35], .bad 7 1903, .bad 89 449, .bad 83 107, .bad 7 6343,
     .ok 7 3813, .ok 77 769, .ok 55 3930, .ok 7 10156, .ok 3 824, .bad 29 1739, .ok 3 4104,
     .bad 7 4393, .ok 2 1848, .ok 11 13430, .ok 3 7384, .ok 7 23729, .ok 2 16608, .bad 23 107,
     .ok 2 6153, .bad 11 61, .ok 2 18453, .bad 7 3163, .bad 7 703, .bad 73 337, .bad 29 509,
     .ok 7 6333, .bad 13 757, .ok 14 38672, .bad 53 557, .ok 11 8957, .bad 7 5623, .ok 2 648,
     .bad 13 4267, .ok 26 4244, .ok 22 1488, .bad 7 79, .bad 37 523, .bad 17 683, .bad 61 571,
     .bad 29 89, .bad 7 1843, .ok 11 2826, .bad 13 229, .bad 11 2111, .bad 13 397, .ok 61 13173,
     .bad 113 137, .ok 14 29869, .ok 7 2956, .bad 11 4691, .bad 7 4423, .ok 7 11802,
     .ok 47 22005, .bad 17 83, .bad 11 641, .ok 13 21706, .ok 33 1828, .bad 13 1627, .bad 7 37,
     .bad 11 3461, .bad 7 403, .bad 59 239, .ok 6 7057, .bad 7 6043, .bad 17 1493, .ok 28 3050,
     .ok 11 10266, .ok 29 1196, .bad 23 2207, .bad 29 389, .bad 43 787, .bad 7 3223, .ok 7 6453,
     .bad 37 43, .ok 6 6632, .bad 127 313, .bad 13 367, .bad 17 1403, .bad 11 1301, .bad 7 6133,
     .ok 30 3105, .ok 38 12173, .bad 7 1363, .ok 2 23853, .ok 13 17626, .ok 31 1057, .bad 7 649,
     .ok 85 6595, .ok 51 11026, .bad 31 1231, .bad 13 1957, .bad 17 2993, .bad 7 253,
     .bad 53 167, .bad 17 2603, .bad 47 113, .bad 7 3793, .bad 89 179, .ok 30 46228, .ok 38 2554,
     .bad 31 571, .bad 13 817, .ok 2 26553, .bad 151 211, .bad 73 97, .ok 53 12076, .bad 11 1931,
     .bad 7 289, .bad 23 1847, .bad 127 223, .ok 3 1224, .ok 3 6104, .ok 3 30504, .bad 17 19,
     .bad 97 283, .bad 7 2353, .ok 56 46820, .bad 7 523, .ok 10 16481, .bad 79 139, .ok 2 16473,
     .ok 7 1053, .bad 17 2153, .ok 41 5933, .ext 11 [4, 5, 8, 2], .bad 167 263, .bad 7 4183,
     .ok 17 1200, .bad 19 529, .bad 31 1621, .bad 37 163, .bad 11 2741, .bad 79 229, .ok 2 2013,
     .ok 50 19749, .bad 7 1723, .bad 97 373, .bad 11 731, .bad 7 5743, .ok 13 3724, .bad 13 1237,
     .bad 19 2539, .bad 29 1109, .ok 2 1068, .ok 11 6789, .bad 11 4841, .bad 7 913, .bad 89 359,
     .bad 19 1009, .ok 2 2133, .bad 7 3043, .ok 30 12385, .bad 23 1667, .ok 62 5422,
     .bad 13 3277, .ok 22 17450, .ok 22 3895, .bad 7 7303, .bad 173 197, .bad 7 313, .bad 47 233,
     .ok 11 4790, .bad 7 4693, .bad 23 857, .bad 13 337, .bad 11 181, .bad 17 773, .bad 79 499,
     .ok 23 4594, .ok 31 22638, .bad 41 641, .bad 7 2503, .ok 21 27553, .bad 67 523, .ok 22 992,
     .bad 7 1693, .bad 13 547, .bad 73 487, .bad 83 257, .bad 11 431, .bad 137 173, .ok 2 7113,
     .bad 37 1153, .bad 19 499, .bad 107 443, .bad 7 4063, .bad 67 283, .bad 13 2917, .bad 47 53,
     .ok 14 9797, .bad 31 241, .bad 41 911, .bad 73 307, .bad 17 293, .bad 37 673, .bad 67 223,
     .bad 7 6403, .bad 7 1423, .ok 41 3685, .ok 7 17082, .bad 11 1811, .ok 77 6286, .ok 7 1915,
     .bad 13 79, .ok 26 5264, .bad 11 331, .bad 7 3433, .bad 7 109, .ok 38 2146, .bad 37 433,
     .bad 13 3697, .bad 11 971, .ext 179 [149, 49], .bad 41 521, .bad 7 6103, .bad 41 71,
     .ok 3 9704, .ok 2 4368, .ok 2 21828, .bad 11 2381, .ok 10 5249, .ok 10 26201, .bad 19 919,
     .bad 7 1069, .bad 7 1663, .bad 47 743, .bad 31 751, .bad 101 461, .bad 7 433, .bad 109 139,
     .ok 19 976, .bad 7 6493, .ok 38 2191, .bad 11 551, .bad 157 193, .ok 2 9093, .bad 17 713,
     .bad 13 2797, .bad 7 3463, .ok 41 33150, .bad 11 281, .ok 34 4124, .bad 73 127, .ok 7 33115,
     .bad 7 3973, .bad 7 883, .bad 13 2377, .ok 33 11270, .bad 47 263, .bad 11 3371, .bad 59 419,
     .bad 7 1009, .bad 13 19, .bad 7 2293, .ok 6 8032, .bad 179 269, .bad 167 173, .ok 17 2661,
     .bad 47 683, .bad 11 1751, .ok 51 3576, .bad 7 5503, .bad 61 421, .ok 37 30576, .ok 24 2341,
     .bad 83 197, .ok 18 9284, .bad 181 271, .bad 19 1549, .bad 31 211, .bad 53 617, .bad 7 2803,
     .bad 103 127, .ok 7 5613, .ok 41 17269, .ok 17 21561, .ok 3 2264, .bad 11 1541, .bad 7 1453,
     .bad 211 241, .bad 13 2347, .ok 22 4029, .bad 7 4843, .ok 11 9257, .bad 71 191,
     .bad 17 2393, .bad 37 733, .bad 37 103, .ok 2 9528, .bad 7 1633, .bad 53 647, .ok 2 3813,
     .bad 7 5443, .ok 23 1017, .ok 11 12481, .bad 13 3517, .bad 11 2771, .ok 2 1968, .bad 43 457,
     .bad 13 907, .bad 7 5053, .bad 7 1123, .ok 22 30391, .ok 6 19657, .bad 79 199, .ok 17 30533,
     .bad 23 1367, .ok 17 1468, .ok 6 17132, .bad 11 1121, .bad 71 521, .ok 19 6942,
     .bad 23 1787, .bad 7 3523, .bad 41 401, .bad 31 1591, .bad 131 251, .bad 43 97, .bad 29 719,
     .ok 3 8344, .bad 13 2887, .bad 19 439, .bad 11 3791, .bad 131 191, .bad 7 2383,
     .bad 163 307, .bad 73 457, .bad 17 263, .bad 7 3193, .ok 14 972, .ok 3 26824, .ok 89 1395,
     .ok 19 37662, .ok 2 13413, .ok 7 5116, .bad 11 3251, .bad 23 197, .ok 14 1632, .ok 7 9715,
     .ok 17 24000, .bad 13 697, .bad 89 509, .bad 7 3883, .ok 31 11722, .ok 34 24550, .bad 7 673,
     .bad 11 2141, .bad 13 1087, .ok 17 12485, .ok 18 2635, .bad 19 2479, .bad 59 479,
     .bad 83 227, .bad 7 769, .bad 67 73, .bad 7 499, .bad 17 863, .bad 11 4001, .ok 19 2593,
     .bad 79 619, .bad 13 2257, .bad 31 631, .bad 19 2059, .ok 12 2100, .bad 13 1927,
     .ok 14 3235, .bad 67 673, .bad 11 911, .ok 2 25053, .bad 23 1307, .bad 7 409, .bad 149 269,
     .bad 29 179, .ok 3 17304, .bad 23 677, .bad 7 6673, .bad 7 1483, .bad 11 2831, .bad 13 1597,
     .ok 41 24346, .bad 41 131, .bad 11 2441, .ok 7 11515, .bad 17 2843, .bad 23 467,
     .bad 7 4603, .ok 35 2490, .ok 19 20369, .ok 41 3750, .bad 19 1429, .bad 11 1481,
     .ok 37 40983, .ok 10 9785, .bad 31 1051, .bad 7 3103, .ok 11 19757, .bad 11 521,
     .bad 7 4093, .ok 41 7169, .bad 73 157, .ok 18 32489, .ok 21 2204, .ok 7 26202, .ok 7 2489,
     .bad 13 2227, .bad 29 599, .bad 37 313, .bad 7 709, .bad 19 1219, .bad 11 4211, .bad 23 257,
     .bad 29 1019, .bad 7 2533, .ok 2 5913, .ok 18 33509, .bad 47 503, .bad 13 3637, .bad 7 853,
     .ok 2 14928, .ok 3 11944, .ok 13 10117, .bad 113 317, .bad 11 2171, .bad 7 6823,
     .bad 13 487, .bad 31 1021, .bad 7 2713, .bad 11 1151, .bad 19 1999, .ok 22 1173,
     .bad 89 569, .ok 15 6260, .bad 11 3041, .ok 14 4315, .ok 18 3735, .bad 137 293, .bad 7 3823,
     .bad 7 139, .bad 17 2003, .ok 3 13624, .bad 53 257, .bad 29 1409, .ok 29 24452, .ok 15 6428,
     .ok 3 22904, .ok 15 19252, .bad 7 1963, .ok 24 18917, .ok 46 17371, .ok 33 4270,
     .bad 7 4993, .bad 67 313, .bad 11 1271, .ok 2 20973, .ok 19 16207, .bad 71 101,
     .ok 37 18447, .bad 7 439, .ok 13 6632, .bad 11 3911, .bad 23 1247, .bad 7 1033, .ok 11 6584,
     .bad 109 199, .ok 13 5575, .bad 13 3337, .ok 23 20142, .bad 17 443, .bad 23 1637,
     .bad 19 1189, .ok 2 7533, .ok 13 6964, .bad 7 4303, .bad 11 701, .bad 19 2029, .ok 17 4099,
     .bad 7 2203, .ok 47 17764, .ok 37 20042, .bad 13 607, .ok 2 19728, .ok 26 6399, .bad 43 367,
     .bad 7 6763, .bad 37 853, .bad 7 1153, .ok 30 39036, .bad 11 2201, .ok 6 13457,
     .bad 41 1181, .bad 19 1699, .bad 47 173, .bad 13 3127, .ok 3 16264, .bad 7 2323,
     .ok 24 22382, .bad 17 1913, .ok 3 5544, .bad 37 1123, .bad 107 233, .bad 11 1511,
     .bad 7 7123, .bad 13 2557, .ok 13 7147, .bad 61 691, .bad 7 3613, .bad 13 1297, .ok 2 25293,
     .ok 11 27601, .bad 7 1213, .ok 14 27304, .ok 12 10625, .ok 11 6186, .bad 11 421,
     .ok 19 12531, .bad 59 149, .ok 17 36212, .ok 48 2795, .ok 13 6775, .bad 7 5023, .bad 61 151,
     .ok 10 41456, .ok 12 11525, .bad 13 109, .bad 7 5263, .bad 7 1333, .bad 11 4241,
     .bad 23 1217, .ok 30 18069, .ok 61 30652, .ok 24 6676, .bad 29 1619, .bad 11 2561,
     .bad 7 2683, .ok 11 10255, .ok 12 3975, .bad 7 6793, .bad 103 277, .bad 23 827,
     .bad 109 349, .ok 10 8948, .bad 7 7093, .ext 31 [12, 13, 26], .ok 14 4270, .bad 11 3611,
     .ok 31 1988, .ok 3 33704, .bad 7 619, .bad 73 277, .bad 37 1093, .bad 29 359, .ok 7 22315,
     .bad 47 443, .ok 13 19232, .bad 37 283, .bad 101 311, .bad 43 487, .bad 7 5983, .bad 7 1513,
     .ok 34 8444, .bad 59 359, .bad 11 3851, .ok 17 3185, .bad 79 409, .bad 13 1657, .bad 67 643,
     .bad 7 1573, .bad 17 1943, .bad 19 61, .ok 22 30050, .bad 19 31, .bad 59 569, .ok 19 1197,
     .bad 17 2633, .bad 83 137, .bad 7 4873, .ok 10 20477, .ok 17 37472, .ok 12 4800,
     .ok 33 27192, .bad 7 67, .bad 19 2419, .bad 11 1061, .bad 157 223, .bad 17 1373,
     .ok 11 16986, .bad 43 277, .ok 52 25476, .bad 7 3403, .bad 11 4331, .bad 53 227,
     .bad 11 3281, .ok 10 21665, .ok 26 38893, .bad 7 1753, .bad 131 281, .bad 11 2231,
     .ok 26 28342, .bad 13 967, .bad 43 877, .bad 31 811, .bad 7 7183, .bad 17 743, .bad 7 5413,
     .ok 34 777, .bad 19 2659, .bad 67 193, .ok 30 37528, .bad 11 2351, .bad 11 1181,
     .ok 11 21268, .ok 13 21997, .ok 35 7185, .ok 3 26344, .bad 7 3763, .ok 2 6648, .bad 13 3067,
     .bad 19 1399, .bad 19 709, .bad 7 5773, .bad 29 929, .ok 6 11432, .ok 10 37028,
     .bad 17 1613, .ok 31 2708, .ok 29 15767, .bad 139 199, .bad 29 479, .bad 7 5953,
     .bad 13 2137, .ok 2 7008, .bad 11 3821, .bad 7 4003, .bad 7 2053, .bad 19 2269, .bad 41 701,
     .bad 19 769, .bad 53 827, .ok 2 14613, .ok 40 10720, .bad 7 6313, .bad 17 1733,
     .bad 11 1361, .bad 97 463, .bad 79 379, .ok 2 7548, .bad 17 2663, .ok 2 15093, .ok 41 10470,
     .bad 61 751, .bad 7 4363, .bad 7 319, .bad 13 3607, .bad 43 727, .bad 13 1207, .bad 103 457,
     .bad 7 4483, .ok 3 10824, .bad 23 2117, .bad 11 2951, .ok 37 10682, .bad 7 7033,
     .bad 23 1427, .bad 17 983, .ok 11 36470, .bad 19 1759, .bad 7 2413, .bad 11 3071,
     .bad 43 397, .ok 6 28457, .bad 37 463, .ok 2 17133, .bad 7 2473, .bad 89 389, .bad 11 1601,
     .ok 6 29357, .ok 14 6368, .bad 7 5083, .ok 77 13847, .bad 127 283, .bad 13 1387,
     .ok 29 2516, .ok 10 16400, .bad 7 5203, .bad 53 347, .ok 2 18393, .bad 107 173, .ok 6 30857,
     .bad 7 379, .bad 13 2857, .bad 11 1721, .ok 10 34085, .ok 6 16032, .ok 13 32557,
     .bad 101 191, .bad 41 941, .bad 7 2773, .ok 2 19413, .bad 11 1781, .ok 14 8410,
     .bad 17 1163, .ok 19 18749, .bad 7 2833, .bad 17 2333, .bad 61 331, .bad 11 3671,
     .bad 19 1069, .bad 7 829, .bad 31 661, .bad 107 383, .ok 2 10368, .bad 7 5923, .ok 12 8775,
     .ok 10 37865, .bad 89 239, .bad 19 2239, .bad 11 1961, .bad 7 6163, .bad 17 1283,
     .bad 181 241, .ok 3 14664, .bad 7 6283, .ok 2 11088, .bad 11 4031, .ok 10 20072,
     .bad 109 409, .ok 2 11268, .ok 47 3882, .bad 13 1747, .bad 53 857, .bad 17 79, .bad 7 6523,
     .ok 3 15384, .ok 30 44633, .bad 7 3313, .ok 18 28362, .bad 7 3373, .ok 6 39357,
     .ok 58 11189, .bad 17 2813, .bad 13 1867, .ok 2 24273, .bad 29 839, .ok 54 20780,
     .ok 33 3765, .ok 2 24633, .ok 28 15019, .bad 19 2599, .bad 43 577, .bad 11 4511,
     .bad 7 3553, .ok 2 24873, .ok 12 10500, .ok 2 25173, .bad 157 163, .bad 7 3673, .ok 2 12888,
     .bad 17 1523, .bad 83 317, .ok 13 12212, .bad 59 449, .bad 13 2047, .ok 53 6214,
     .bad 151 181, .bad 79 349, .bad 47 593, .ok 3 18744, .bad 7 4033, .ok 10 25580, .ok 3 19064,
     .bad 67 433, .ok 10 26228, .ok 6 24432, .bad 7 4213, .bad 13 2287, .bad 7 4273, .ok 17 5359,
     .ok 12 12675, .bad 19 1609, .ok 66 21879, .ok 2 15468, .bad 17 1823, .bad 7 4453,
     .bad 11 2861, .ok 10 28388, .bad 139 229, .ok 10 28712, .bad 13 2467, .ok 15 30452,
     .bad 71 461, .bad 11 271, .ok 3 21944, .ok 29 16004, .bad 7 97, .bad 23 1457, .bad 7 4813,
     .ok 33 5165, .bad 7 4933, .ok 3 23064, .bad 23 1517, .bad 19 1849, .bad 11 3221,
     .bad 149 239, .bad 7 5113, .bad 137 263, .bad 151 241, .bad 29 1259, .ok 22 15032,
     .ok 37 34915, .ok 2 18468, .bad 17 2183, .bad 7 5353, .bad 107 353, .bad 7 5473,
     .ok 38 17204, .bad 61 631, .ok 21 3704, .bad 7 5533, .bad 167 233, .bad 23 1697,
     .bad 13 3007, .bad 113 347, .bad 7 5653, .ok 3 26424, .bad 41 971, .bad 7 5833,
     .ok 10 36920, .bad 17 2423, .bad 13 3187, .bad 19 2209, .bad 41 1031, .bad 11 3881,
     .bad 31 1381, .bad 43 997, .bad 13 3307, .bad 23 1877, .ok 10 39080, .bad 101 431,
     .ok 17 28223, .bad 7 6253, .ok 2 22068, .bad 157 283, .ok 57 8643, .bad 7 6373,
     .bad 11 4061, .bad 47 953, .ok 21 4304, .bad 11 4121, .ok 15 42660, .bad 23 1997,
     .bad 7 6613, .ok 15 43388, .ok 34 4145, .ok 26 16216, .bad 53 887, .bad 7 6733,
     .bad 127 373, .ok 2 23748, .ok 3 31944, .bad 43 1117, .bad 37 1303, .ok 11 30729,
     .bad 7 6913, .ok 2 24288, .bad 11 4421, .bad 7 6973, .bad 67 733, .ok 17 32183, .ok 2 24948,
     .bad 13 3847, .bad 7 7153])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 638 certificates in this subtree in one reduction.
private theorem block4_2_3_7_from_11 :
    (search [2, 3, 7] 1 (table.drop 4)).All Good := by
  apply certify (w :=
    [.ok 11 432, .bad 13 391, .ok 11 50832, .bad 5 647, .bad 5 1423, .ok 31 17558, .bad 19 73,
     .bad 79 193, .bad 31 313, .ok 3 2776, .bad 53 863, .bad 13 2239, .bad 5 499, .ok 103 1193,
     .bad 5 37, .bad 5 2033, .ok 38 3613, .bad 19 2383, .bad 47 59, .ok 45 5466, .bad 5 3881,
     .ok 26 2905, .bad 23 2531, .bad 61 409, .ext 43 [10, 35], .bad 29 701, .bad 17 761,
     .bad 5 1109, .ext 197 [17, 116], .ok 15 8886, .bad 41 1217, .ok 20 1314, .bad 109 373,
     .ok 43 6060, .bad 13 853, .bad 5 6653, .ok 10 2228, .bad 5 10349, .bad 67 331, .bad 5 2957,
     .bad 17 2609, .ok 29 8186, .bad 13 4549, .ok 17 371, .bad 31 229, .ok 24 2732, .bad 11 4517,
     .bad 5 5351, .bad 11 149, .bad 5 4259, .ok 18 10848, .bad 5 983, .bad 41 839, .bad 23 641,
     .bad 47 941, .ok 15 598, .ok 35 10987, .bad 5 1529, .bad 73 733, .bad 29 113, .ok 2 21297,
     .bad 17 1349, .ok 44 6969, .bad 5 5897, .bad 5 437, .ok 15 15158, .ok 11 1401, .ok 23 3442,
     .bad 5 9173, .bad 11 1787, .bad 17 257, .ok 5 12236, .bad 5 2621, .ok 19 18641, .ok 5 3500,
     .ok 149 1908, .bad 101 173, .bad 23 2279, .bad 5 6989, .bad 5 143, .bad 61 199, .ok 3 3336,
     .bad 59 593, .ok 6 1792, .bad 5 7283, .bad 5 2999, .ok 3 4288, .ok 7 38564, .bad 13 1483,
     .ok 24 679, .bad 11 2207, .bad 13 769, .bad 5 857, .ok 30 11026, .ok 15 6870, .ok 14 35817,
     .ok 45 172, .bad 23 2111, .ok 10 6008, .bad 11 779, .bad 5 5141, .bad 29 197, .bad 5 7997,
     .ok 29 8893, .bad 5 457, .ok 11 12474, .bad 73 313, .ok 10 31998, .bad 17 47, .bad 59 257,
     .bad 37 151, .ok 34 12685, .bad 5 479, .bad 13 3499, .ok 3 11176, .bad 11 653, .bad 29 743,
     .ok 11 737, .bad 5 1213, .ok 5 6709, .ok 2 2397, .bad 11 277, .bad 5 2873, .ok 5 25861,
     .bad 31 103, .bad 5 4469, .bad 61 157, .ok 74 5121, .bad 5 1277, .bad 23 1943, .bad 107 179,
     .ext 113 [27, 98], .bad 5 7661, .ok 10 17886, .ok 19 528, .bad 17 1307, .ok 3 4512,
     .bad 13 223, .ok 22 6477, .bad 5 1739, .ok 22 5950, .ok 15 1046, .bad 37 1201, .bad 5 541,
     .bad 11 527, .bad 13 3121, .ok 2 8697, .bad 5 773, .bad 11 2459, .ok 5 6961, .bad 83 419,
     .bad 59 131, .bad 5 4637, .bad 13 1189, .bad 89 521, .bad 19 1627, .bad 23 53, .ok 22 8050,
     .ok 34 1288, .bad 5 731, .ok 32 23213, .bad 19 577, .ok 24 23319, .ok 5 980, .ok 6 14217,
     .ok 10 741, .bad 5 877, .bad 11 443, .bad 5 6821, .bad 47 311, .bad 13 3373, .bad 5 1949,
     .bad 23 1271, .ok 26 14268, .ok 10 27294, .ok 34 149, .bad 181 223, .bad 5 1823, .ok 5 1568,
     .bad 37 739, .ok 6 9772, .bad 5 7031, .bad 5 521, .ok 10 1833, .bad 13 601, .bad 23 1019,
     .ok 23 476, .ok 70 14132, .ext 5 [2, 1, 2, 0, 4, 0], .bad 11 947, .ok 51 6791, .bad 83 251,
     .bad 5 8333, .bad 5 311, .bad 11 989, .ok 6 3892, .bad 5 6527, .bad 71 197, .ok 6 34972,
     .ok 11 859, .ok 5 8708, .bad 5 373, .bad 11 2543, .ok 10 4362, .bad 53 821, .bad 17 1097,
     .ok 78 875, .bad 13 2869, .bad 5 4973, .ok 3 1152, .bad 5 2411, .ok 40 2236, .bad 29 43,
     .bad 11 1409, .bad 5 689, .ok 2 12057, .ok 22 8946, .bad 139 223, .ext 83 [78, 59],
     .bad 5 4133, .bad 23 599, .bad 37 1117, .bad 59 467, .bad 13 139, .bad 47 269, .ok 43 5336,
     .bad 17 2231, .bad 5 3251, .ok 18 2226, .bad 5 5057, .ok 20 3813, .bad 19 1711, .bad 5 289,
     .ok 26 15864, .ok 31 4692, .bad 11 2627, .bad 5 79, .bad 13 1063, .ok 11 1088, .bad 5 8291,
     .bad 109 163, .bad 11 359, .bad 29 953, .bad 5 2369, .ok 18 33577, .bad 53 149,
     .ok 61 11323, .bad 17 929, .bad 5 6317, .bad 17 131, .ok 41 10303, .ok 7 5732, .bad 5 4007,
     .bad 61 73, .bad 5 6233, .bad 19 37, .bad 17 2357, .bad 5 1781, .ok 10 8024, .bad 11 1619,
     .ok 41 20890, .bad 37 67, .bad 11 1577, .bad 5 1487, .ok 31 7945, .ok 35 3859, .ok 33 24213,
     .ok 2 7437, .bad 23 431, .bad 131 227, .bad 5 793, .bad 31 1279, .bad 11 233, .bad 5 3587,
     .ok 11 4204, .ok 12 9620, .bad 5 41, .ok 58 31598, .ok 32 13003, .bad 37 277, .bad 5 6149,
     .bad 103 199, .ok 15 21878, .bad 5 563, .ok 10 1980, .ok 17 1507, .bad 19 1333, .bad 13 433,
     .ok 19 35269, .bad 5 3377, .ok 30 6409, .ok 11 3081, .bad 47 479, .bad 19 157, .bad 5 167,
     .bad 23 389, .ok 3 17896, .bad 5 1193, .bad 29 617, .bad 79 151, .bad 5 7157, .ok 20 8370,
     .ok 28 1452, .bad 13 127, .ok 3 6136, .bad 5 5519, .ok 18 3766, .ok 14 17097, .bad 5 2453,
     .ok 17 21660, .bad 19 1291, .ok 6 2772, .ok 12 9690, .bad 5 1991, .ok 13 13796, .ok 5 2660,
     .bad 43 463, .bad 13 1021, .bad 29 1373, .bad 5 5309, .bad 11 317, .bad 23 1061,
     .ok 10 1056, .bad 5 251, .bad 19 367, .bad 13 1609, .bad 5 2789, .ext 167 [24, 61],
     .ok 15 2757, .bad 137 191, .bad 5 2243, .bad 17 1979, .ok 6 6237, .bad 11 2039, .bad 19 787,
     .bad 5 5981, .bad 5 163, .bad 19 79, .bad 17 719, .bad 37 991, .bad 29 281, .bad 5 4889,
     .bad 43 379, .bad 11 2963, .ok 30 3283, .bad 5 5939, .bad 11 1157, .bad 73 523, .bad 5 1697,
     .ok 14 23649, .bad 71 239, .ok 10 23766, .ok 7 3716, .bad 11 2753, .ok 12 5420, .bad 5 7787,
     .bad 17 509, .bad 101 257, .bad 5 3461, .bad 53 653, .bad 5 899, .bad 163 193, .bad 97 139,
     .bad 11 3677, .bad 89 101, .bad 5 5393, .ok 47 812, .bad 157 229, .bad 19 241, .bad 73 439,
     .bad 5 2747, .ok 19 501, .bad 13 2113, .ok 37 9441, .bad 5 293, .bad 47 101, .ok 10 9977,
     .bad 29 491, .bad 11 863, .ok 14 26457, .bad 5 3797, .bad 43 883, .bad 5 1067, .ok 10 3744,
     .bad 13 1231, .bad 47 227, .bad 5 6401, .bad 19 1123, .ok 20 3597, .bad 5 7703, .bad 17 971,
     .bad 5 2201, .ok 13 5092, .bad 13 1693, .bad 5 1151, .bad 47 857, .bad 61 283, .bad 17 677,
     .bad 5 1381, .ok 26 9764, .ok 6 4872, .bad 5 3503, .ok 11 9565, .bad 23 1523, .bad 11 193,
     .bad 11 569, .bad 5 751, .ok 6 10437, .ok 2 18777, .ok 19 22417, .ok 7 5444, .bad 53 359,
     .bad 5 2537, .ok 5 22837, .bad 23 1103, .bad 5 1319, .bad 73 271, .bad 11 109, .bad 5 7913,
     .bad 13 2029, .bad 41 167, .bad 19 1081, .ok 15 7318, .bad 5 5477, .bad 5 1403,
     .bad 11 1913, .ok 14 13041, .ok 5 11228, .bad 13 43, .ok 19 3461, .ok 23 5078, .bad 5 5813,
     .bad 73 103, .bad 5 4511, .bad 11 1367, .bad 17 1769, .ok 3 5072, .ok 19 9622, .bad 5 3041,
     .bad 47 647, .bad 71 113, .bad 41 587, .bad 5 3209, .ok 22 7315, .bad 11 67, .bad 83 293,
     .bad 31 523, .bad 5 1297, .bad 5 331, .bad 103 241, .bad 13 1273, .bad 23 1439, .bad 13 643,
     .bad 5 1003, .bad 73 229, .bad 67 499, .ok 5 5323, .bad 11 2417, .bad 5 709, .ok 107 3420,
     .bad 17 551, .ok 2 14052, .bad 11 1703, .bad 5 7493, .bad 5 1907, .ok 18 27032, .ok 32 6587,
     .bad 11 3467, .ok 2 4812, .bad 5 5771, .ok 20 6753, .bad 79 487, .ok 12 4090, .bad 11 2669,
     .bad 23 37, .bad 5 7829, .ok 28 4689, .bad 5 6023, .bad 17 1181, .bad 53 191, .ok 5 12152,
     .bad 5 4049, .bad 13 811, .ok 3 21088, .bad 5 4217, .bad 5 2159, .bad 13 2491, .ok 2 10797,
     .ok 14 10272, .bad 31 1069, .ok 6 18417, .ok 10 1140, .bad 5 6779, .bad 59 383, .ok 7 9764,
     .ok 74 30068, .bad 5 4553, .bad 5 2327, .bad 11 3173, .ok 14 21621, .bad 11 1073,
     .ok 7 30356, .bad 5 4721, .ok 10 8331, .bad 13 211, .ok 11 10817, .bad 31 397, .ok 3 24616,
     .bad 151 163, .bad 5 2579, .bad 101 383, .bad 17 1517, .ok 33 7950, .bad 149 263,
     .bad 5 209, .ok 48 7991, .ok 3 26296, .ok 47 3963, .bad 5 2663, .bad 31 859, .ok 12 5805,
     .bad 5 5561, .bad 5 2831, .ok 6 23597, .bad 5 583, .bad 103 283, .bad 107 137, .bad 19 1543,
     .ok 12 6190, .bad 13 2281, .bad 17 887, .bad 53 569, .bad 5 3083, .ok 2 15417, .ok 17 4625,
     .ok 14 29109, .ok 6 13272, .bad 13 2449, .ok 12 6715, .ok 5 19309, .ok 10 1644, .bad 41 797,
     .bad 5 667, .ok 2 16677, .ok 3 11232, .bad 5 6737, .bad 41 419, .bad 17 2021, .ok 12 7345,
     .bad 61 577, .ok 20 11514, .bad 5 7073, .bad 43 421, .bad 5 7241, .bad 13 1399, .ok 11 9931,
     .ok 3 12296, .ok 22 21813, .bad 23 809, .bad 11 3383, .ok 11 3440, .ok 18 10495,
     .bad 5 3839, .bad 13 2953, .bad 17 67, .bad 5 1549, .ok 5 7784, .bad 19 2047, .bad 5 3923,
     .ok 2 19617, .bad 11 1829, .bad 5 4091, .bad 41 503, .ok 7 17972, .bad 37 571, .ok 2 10692,
     .bad 79 277, .bad 11 1997, .bad 31 733, .bad 5 919, .bad 5 4679, .bad 13 1819, .ok 17 8452,
     .bad 29 827, .bad 5 4847, .bad 5 4931, .ok 18 15239, .bad 139 181, .ok 3 16832, .bad 5 5099,
     .ok 5 10304, .bad 5 5183, .ok 7 22292, .bad 17 1559, .bad 13 2071, .bad 113 239,
     .bad 5 1087, .ok 26 9520, .bad 89 311, .ok 3 18512, .bad 23 1229, .bad 5 5687, .ok 23 23721,
     .ok 10 8717, .ok 13 15867, .bad 97 307, .bad 13 2323, .bad 5 6107, .bad 17 1811,
     .ok 7 26612, .bad 11 2837, .ok 24 22367, .bad 5 6359, .ok 18 19551, .ok 12 13470,
     .ok 3 21648, .bad 5 6611, .bad 5 1339, .bad 11 3089, .bad 23 1481, .ok 30 26467,
     .bad 13 2659, .bad 5 6947, .ok 17 22547, .bad 131 269, .bad 11 3257, .bad 5 7199,
     .bad 109 331, .bad 67 541, .bad 5 7367, .ok 3 24672, .ok 24 26294, .bad 5 7451, .bad 5 7619,
     .bad 83 461, .bad 11 29, .ok 2 19512, .bad 5 7871])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 297 certificates in this subtree in one reduction.
private theorem block4_2_3_11_from_13 :
    (search [2, 3, 11] 1 (table.drop 5)).All Good := by
  apply certify (w :=
    [.ok 2 432, .bad 5 2231, .ok 42 5211, .bad 5 103, .bad 109 307, .bad 5 5663, .ok 3 5152,
     .ok 5 9272, .bad 17 101, .bad 7 3187, .bad 43 439, .bad 19 271, .bad 5 3089, .ok 53 2061,
     .bad 19 1987, .bad 7 1471, .bad 17 1817, .bad 5 1373, .ok 7 2949, .ok 41 2385, .bad 5 8237,
     .ok 21 2636, .ok 3 752, .bad 5 763, .ok 7 5297, .bad 7 481, .bad 61 607, .ok 2 5052,
     .bad 5 6059, .bad 5 449, .ok 50 813, .bad 5 4937, .ok 18 6377, .bad 19 1063,
     .ext 67 [26, 10], .bad 5 2693, .bad 31 1303, .bad 47 191, .bad 7 3847, .bad 13 1381,
     .bad 5 7181, .bad 5 251, .ok 30 13532, .bad 5 2759, .bad 53 71, .ok 5 4520, .bad 7 691,
     .bad 13 193, .bad 47 587, .bad 5 301, .ok 6 18817, .bad 29 173, .bad 101 149, .bad 79 127,
     .ok 10 21078, .bad 5 4013, .bad 7 31, .bad 5 6983, .ok 12 6970, .bad 5 911, .bad 13 1051,
     .ok 22 2921, .bad 7 4771, .ok 10 921, .bad 5 1093, .ok 10 1832, .ok 10 12762, .bad 5 2429,
     .ok 7 20826, .bad 107 227, .bad 5 383, .bad 5 4211, .ok 10 1733, .bad 7 2461, .bad 7 547,
     .bad 5 2297, .bad 131 263, .bad 13 589, .bad 103 223, .ok 35 14473, .bad 5 49, .bad 23 89,
     .bad 71 317, .bad 7 877, .bad 5 3683, .ok 5 2461, .ok 5 4916, .bad 5 1637, .bad 43 571,
     .ok 19 14665, .bad 19 1723, .bad 7 349, .ok 19 18399, .bad 17 431, .bad 31 709, .bad 5 977,
     .ok 24 6740, .ok 68 499, .bad 5 5861, .bad 7 2791, .ok 35 2510, .bad 17 103, .bad 23 353,
     .bad 5 4871, .ok 5 3253, .bad 13 1249, .bad 5 433, .bad 7 4639, .ok 21 11361, .bad 17 167,
     .ok 13 4816, .bad 5 1703, .bad 7 3649, .bad 7 811, .ok 22 16277, .ok 20 1723, .ok 17 28064,
     .bad 5 4541, .bad 29 107, .ok 13 18387, .bad 41 227, .ok 24 19800, .bad 5 1241, .bad 7 2659,
     .ok 19 5897, .bad 13 1909, .ok 2 1752, .bad 5 2099, .bad 19 1657, .ok 18 4294, .bad 139 151,
     .bad 7 1999, .bad 5 5597, .bad 5 779, .bad 7 1669, .ok 2 3897, .bad 5 4673, .bad 37 421,
     .ok 10 9356, .ok 3 2688, .bad 47 257, .ok 17 3333, .bad 7 493, .bad 5 3221, .bad 31 1039,
     .ok 10 1337, .ok 3 8848, .bad 5 1769, .bad 13 157, .bad 7 361, .bad 43 109, .bad 17 827,
     .bad 7 1339, .bad 31 907, .bad 5 3749, .bad 61 79, .bad 5 2891, .bad 23 419, .ok 2 14457,
     .ok 13 16321, .bad 5 1043, .ok 19 2489, .ok 28 5615, .bad 5 6257, .ok 19 4410, .ok 3 3656,
     .bad 5 3287, .ok 5 4388, .ok 50 13855, .bad 17 1289, .bad 5 47, .ok 13 10858, .bad 31 379,
     .ok 7 13434, .bad 19 337, .ok 21 7338, .bad 5 2561, .ok 14 16477, .bad 59 113, .bad 7 2857,
     .bad 67 199, .bad 5 5333, .bad 13 523, .bad 5 4079, .ok 21 1316, .bad 71 383, .bad 7 1009,
     .ok 21 11119, .bad 5 113, .bad 13 2173, .bad 5 1439, .bad 113 191, .ok 2 7197, .bad 7 4111,
     .ok 34 2886, .bad 5 179, .bad 7 2131, .ok 29 11345, .bad 83 101, .ok 5 10064, .bad 5 3353,
     .ok 7 4797, .ok 6 7212, .ok 23 15812, .ok 18 10586, .ok 43 6983, .ok 5 10856, .bad 5 3617,
     .bad 5 367, .bad 17 1619, .bad 59 311, .bad 5 1967, .bad 163 181, .bad 13 1513, .ok 5 3992,
     .bad 29 1031, .bad 31 643, .bad 43 241, .bad 7 4441, .bad 5 829, .bad 7 1537, .bad 5 1291,
     .ok 15 2884, .bad 73 151, .bad 43 769, .bad 5 4409, .bad 19 601, .bad 41 557, .bad 5 2363,
     .ok 2 11817, .bad 13 919, .ok 18 6655, .bad 7 1801, .bad 19 1327, .ok 2 6372, .bad 73 349,
     .ok 11 11832, .bad 5 5201, .bad 5 2627, .bad 109 241, .bad 19 733, .bad 7 3979, .bad 41 359,
     .ok 20 10323, .ok 52 10713, .bad 5 5993, .bad 5 3023, .bad 19 1591, .bad 7 2197,
     .ok 6 25637, .bad 5 631, .bad 7 4507, .ok 12 6640, .bad 29 1097, .ok 12 6915, .bad 17 1949,
     .ok 20 11046, .ok 3 11576, .bad 5 3551, .bad 31 577, .bad 47 389, .bad 17 1091,
     .ok 13 10071, .bad 83 233, .bad 23 881, .bad 13 1579, .bad 73 283, .bad 7 61, .bad 7 3121,
     .bad 13 1711, .bad 37 619, .bad 5 4607, .bad 23 1013, .bad 5 4739, .ok 5 14539, .bad 7 3517,
     .bad 5 5003, .bad 17 1487, .bad 5 1027, .ok 3 17472, .bad 7 3781, .bad 5 5399, .bad 5 5531,
     .bad 37 751, .ok 12 11865, .ok 2 14292, .bad 5 1159, .bad 7 4177, .bad 5 5927, .bad 7 4309,
     .ok 5 12176, .ok 7 21835, .bad 13 2371, .bad 5 6323, .ok 6 26792, .bad 23 1409, .bad 5 6587])
  decide +kernel

private theorem block4_2_3_13_from_17 :
    (search [2, 3, 13] 1 (table.drop 6)).All Good := by
  apply certify (w :=
    [.ok 10 939, .ok 6 18792, .ok 6 14372, .bad 23 173, .bad 5 2387, .ok 14 28145, .bad 7 379,
     .bad 23 1499, .bad 73 109, .ok 2 11937, .bad 5 1061, .ok 5 9553, .ext 103 [58, 102],
     .bad 5 1273, .bad 7 433, .ok 18 430, .bad 29 971, .ok 21 1856, .ok 6 3712, .ok 2 6672,
     .bad 5 593, .ok 15 4758, .bad 7 3811, .bad 7 121, .bad 5 3557, .bad 71 167, .ok 44 25104,
     .bad 23 1031, .bad 5 359, .bad 83 281, .bad 7 769, .bad 67 241, .bad 37 97, .bad 5 2153,
     .bad 43 751, .ok 10 5034, .ok 29 15619, .bad 31 463, .bad 5 5741, .bad 31 73, .bad 7 4201,
     .bad 11 617, .ok 11 11116, .bad 5 181, .bad 7 277, .ok 35 2879, .bad 5 5429, .ok 5 7244,
     .bad 41 59, .bad 5 6287, .bad 5 1451, .bad 7 3109, .bad 7 691, .bad 11 1319, .bad 17 569,
     .ok 10 20322, .bad 5 3869, .ok 6 2412, .bad 7 1237, .bad 5 1039, .bad 23 251, .ok 18 16373,
     .bad 5 2309, .bad 11 2099, .bad 7 457, .bad 5 1919, .bad 107 269, .ok 33 3910, .bad 31 619,
     .bad 11 1163, .bad 5 5117, .bad 5 671, .bad 29 347, .ok 30 17136, .ok 18 4118, .bad 5 161,
     .ok 5 5372, .ok 5 16105, .bad 19 193, .bad 17 647, .bad 5 6599, .ok 6 6117, .ok 19 4650,
     .bad 5 2933, .bad 139 211, .bad 5 827, .bad 79 157, .ok 2 4137, .bad 5 4961, .bad 23 719,
     .ok 5 19849, .ok 11 848, .ok 29 9075, .bad 5 1841, .bad 53 521, .bad 41 449, .ok 21 1834,
     .bad 5 571, .bad 31 307, .ok 2 14277, .bad 7 2719, .ok 14 4121, .ok 41 4630, .ok 45 8872,
     .ok 18 29633, .bad 5 4181, .bad 29 191, .bad 5 3323, .bad 11 1007, .ok 7 12666, .bad 5 1139,
     .bad 11 1553, .bad 7 1627, .ok 7 3261, .ok 3 4112, .bad 7 2641, .bad 5 493,
     .ext 157 [114, 95], .bad 5 259, .ok 5 11659, .bad 23 563, .bad 19 1363, .bad 53 131,
     .bad 59 353, .bad 5 2777, .bad 7 3967, .bad 7 1081, .ok 34 14054, .bad 37 409, .bad 5 6053,
     .ok 14 2828, .bad 5 4727, .bad 7 2251, .ok 10 9464, .bad 5 1607, .ok 5 14467, .ok 2 8037,
     .bad 7 4591, .bad 17 491, .bad 7 73, .ok 11 13669, .bad 11 773, .bad 23 1109, .bad 5 3401,
     .bad 5 1763, .bad 31 853, .bad 17 61, .ok 3 6608, .bad 113 263, .ok 18 12126, .bad 11 929,
     .bad 5 6131, .bad 107 191, .ok 12 4465, .ok 2 16032, .bad 11 1943, .bad 7 1549, .bad 5 4337,
     .bad 59 197, .bad 5 4649, .ok 2 5892, .ok 24 10821, .bad 37 331, .bad 7 3499, .bad 5 2543,
     .bad 59 431, .bad 7 1861, .ok 18 7255, .bad 5 2699, .bad 137 197, .ok 12 5830, .bad 5 1117,
     .bad 7 2017, .bad 11 2567, .bad 47 317, .bad 83 359, .bad 5 3011, .ok 18 18418, .bad 11 127,
     .bad 73 421, .bad 19 43, .bad 5 6209, .bad 109 151, .bad 5 3479, .ok 3 11808, .ok 10 5369,
     .bad 5 727, .bad 103 181, .bad 11 1709, .bad 7 2797, .ok 10 14043, .bad 5 4103, .ok 7 14995,
     .ok 2 10572, .bad 17 1271, .bad 23 953, .bad 5 883, .bad 5 4571, .bad 7 3421, .bad 17 1427,
     .bad 5 4883, .bad 79 313, .ok 15 18949, .bad 97 271, .ok 3 18048, .bad 7 3889, .bad 5 5507,
     .bad 41 683, .ok 11 5216, .bad 5 5819, .bad 17 1739, .bad 5 239, .bad 19 1597, .bad 173 179,
     .bad 31 1009])
  decide +kernel

private theorem block4_2_3_17_from_19 :
    (search [2, 3, 17] 1 (table.drop 7)).All Good := by
  apply certify (w :=
    [.bad 7 277, .bad 47 701, .bad 5 1163, .ok 3 11632, .ok 24 1801, .bad 29 401, .bad 5 6977,
     .ok 39 1033, .bad 13 1789, .bad 5 3101, .bad 11 2819, .ok 5 944, .ok 3 4696, .bad 5 4223,
     .bad 13 361, .bad 7 2011, .bad 5 1877, .bad 47 599, .ext 137 [24, 129], .bad 11 269,
     .bad 5 71, .bad 79 337, .bad 61 97, .ok 6 14797, .ok 91 3992, .bad 5 4733, .ok 18 1951,
     .bad 53 179, .bad 149 191, .bad 5 253, .ok 5 11389, .bad 7 1807, .bad 41 617, .bad 5 151,
     .bad 13 67, .ok 2 3777, .bad 5 4529, .bad 31 487, .bad 109 277, .bad 47 89, .ok 20 10685,
     .bad 5 1673, .bad 23 1091, .ok 13 9021, .bad 41 107, .ok 3 8776, .bad 31 283, .ok 13 10135,
     .bad 5 3509, .bad 5 959, .bad 19 757, .bad 43 223, .bad 5 5753, .bad 127 151, .ok 55 4184,
     .bad 7 331, .bad 11 983, .bad 5 173, .bad 13 463, .bad 5 3611, .ok 18 7374, .bad 7 3439,
     .bad 7 127, .bad 11 1697, .bad 5 2489, .ok 11 6799, .bad 5 1367, .bad 7 2929, .ok 6 11397,
     .ok 22 6235, .ok 3 4832, .ok 40 9274, .bad 5 2897, .bad 59 491, .bad 11 677, .bad 89 251,
     .bad 53 281, .bad 5 5957, .ok 10 816, .bad 5 967, .bad 71 227, .ok 18 2370, .bad 11 2309,
     .bad 7 2419, .bad 7 1297, .bad 5 5447, .bad 67 271, .bad 5 1979, .ok 11 5408, .bad 7 2827,
     .ok 19 8153, .bad 5 4121, .bad 7 1501, .ok 5 12613, .bad 5 2183, .bad 83 263, .ok 21 1080,
     .bad 37 601, .ok 5 4616, .ok 18 14106, .bad 5 2591, .bad 13 1993, .bad 7 1909, .bad 5 1069,
     .bad 5 559, .bad 19 1471, .bad 11 1289, .bad 7 4051, .ok 13 7028, .bad 113 269, .bad 73 211,
     .bad 5 3203, .bad 13 1279, .bad 5 3407, .bad 7 2521, .bad 19 961, .bad 37 499, .ok 3 12992,
     .ok 26 3812, .bad 5 4019, .bad 53 383, .ok 5 12919, .bad 23 43, .bad 5 4631, .bad 7 3337,
     .ok 5 9512, .ok 2 12192, .bad 13 1891, .ok 3 17072, .bad 5 5243, .bad 139 193, .bad 23 1193,
     .bad 7 3949, .bad 5 5651, .ok 12 11955, .ok 3 19248, .bad 11 247])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 357 certificates in this subtree in one reduction.
private theorem block4_2_3_from_19 :
    (search [2, 3] 2 (table.drop 7)).All Good := by
  apply certify (w :=
    [.bad 43 61, .ok 19 7472, .ok 3 15736, .bad 5 1049, .ok 29 14677, .bad 17 617, .bad 5 6293,
     .bad 11 1907, .ok 3 2208, .bad 7 1417, .bad 5 5951, .bad 17 389, .bad 83 239, .bad 5 529,
     .ok 7 7564, .bad 5 707, .bad 23 461, .bad 17 1871, .ok 2 3537, .bad 5 4241, .bad 67 211,
     .bad 7 577, .ok 2 2112, .bad 5 2531, .bad 11 767, .ok 14 9053, .bad 47 359, .bad 5 187,
     .bad 37 379, .ok 2 4677, .bad 5 5609, .bad 7 2671, .ok 17 3478, .bad 7 2101, .bad 5 1961,
     .bad 67 439, .ok 13 7555, .bad 23 233, .bad 5 643, .bad 7 1531, .ok 21 8186, .ok 5 3631,
     .ok 7 12955, .bad 5 2417, .ok 14 19004, .bad 7 961, .bad 17 1187, .bad 11 1223, .bad 5 5381,
     .bad 5 1391, .bad 31 673, .bad 7 1987, .ok 5 11132, .ok 7 3281, .bad 5 4583, .ok 6 12737,
     .ok 5 18337, .bad 5 1619, .bad 7 3469, .ok 11 5898, .bad 7 1189, .ok 75 15721, .bad 5 3329,
     .ok 12 3765, .bad 41 659, .ok 11 14749, .ok 6 7892, .ok 22 3893, .bad 5 757, .bad 73 139,
     .bad 7 2899, .ok 11 8054, .bad 17 1301, .bad 5 2303, .ok 10 2313, .ok 7 8395, .bad 5 4697,
     .bad 11 1109, .bad 31 787, .bad 17 43, .bad 29 857, .bad 13 991, .bad 5 5153, .ok 3 9656,
     .bad 23 1259, .bad 5 2987, .bad 7 4267, .ok 10 1572, .bad 13 1219, .ok 3 11328, .bad 5 3443,
     .bad 7 2557, .ok 6 15492, .bad 79 241, .bad 11 163, .ok 5 8168, .bad 5 4127, .bad 5 871,
     .ok 5 13207, .bad 37 607, .bad 7 463, .bad 5 4811, .ok 12 10605, .bad 7 3697, .ok 28 4690,
     .bad 101 263, .bad 11 2477, .bad 5 1099, .bad 5 5723, .bad 83 353, .ok 22 204, .ok 13 7402,
     .bad 5 1601, .bad 11 2183, .bad 7 2287, .bad 11 389, .bad 5 2567, .bad 43 199, .bad 7 3667,
     .bad 109 157, .ok 12 2140, .ok 3 10216, .bad 7 1459, .ok 17 19841, .bad 5 817, .ok 14 3652,
     .bad 5 679, .ok 15 1524, .bad 13 1741, .bad 5 1187, .bad 19 937, .bad 11 1079, .bad 7 3391,
     .bad 13 499, .bad 11 1769, .ok 46 12737, .bad 5 5189, .bad 5 1463, .ok 5 13171, .ok 2 7317,
     .bad 17 1721, .bad 17 479, .bad 13 1879, .bad 5 3257, .ok 53 3230, .bad 5 5051,
     .bad 113 149, .bad 7 1321, .ok 10 2784, .ok 15 9878, .bad 41 239, .bad 5 5879, .ok 15 2628,
     .bad 5 403, .ok 2 10077, .ok 5 6547, .bad 5 4361, .bad 5 2291, .bad 31 739, .bad 71 173,
     .bad 5 4913, .bad 11 1217, .bad 41 653, .bad 53 263, .bad 61 457, .bad 5 2843, .ok 2 14217,
     .ok 6 12312, .bad 7 307, .bad 5 3119, .bad 17 1031, .bad 101 179, .bad 7 2701, .ok 12 8005,
     .ok 11 14966, .bad 7 2977, .bad 47 461, .bad 5 4499, .bad 19 1213, .bad 5 191, .bad 7 3529,
     .ok 2 12492, .bad 43 613, .bad 5 5327, .bad 31 877, .bad 29 947, .bad 5 1079, .ok 45 2922,
     .ok 22 8359, .ok 10 15114, .bad 47 137, .bad 5 3863, .bad 79 163, .bad 7 3679, .bad 5 1427,
     .bad 17 1259, .bad 19 751, .ok 7 16314, .bad 7 1069, .ok 5 8984, .bad 5 2993, .ok 2 4092,
     .bad 5 4907, .bad 11 1487, .bad 23 401, .bad 73 379, .bad 5 3689, .ok 18 2870, .ok 11 5611,
     .bad 5 2123, .bad 13 1633, .bad 89 131, .bad 7 3331, .bad 5 2471, .ok 2 12357, .ok 11 6940,
     .bad 5 5081, .bad 59 233, .bad 19 1447, .bad 11 1313, .bad 17 911, .ok 3 11256, .bad 5 703,
     .ok 17 10560, .bad 43 433, .bad 13 1459, .bad 7 2809, .bad 7 451, .bad 5 4559, .bad 31 769,
     .bad 19 67, .bad 11 2357, .bad 5 1051, .bad 17 1607, .bad 113 251, .ok 23 5709,
     .bad 11 1877, .bad 5 2753, .ok 7 15738, .bad 29 263, .bad 137 167, .bad 7 2179, .bad 19 421,
     .bad 5 4799, .bad 17 941, .bad 7 1249, .ok 3 17488, .bad 5 3497, .ok 2 4932, .ok 15 2644,
     .bad 5 439, .bad 47 467, .bad 7 1621, .bad 11 2063, .bad 11 103, .bad 5 997, .bad 47 281,
     .bad 61 433, .bad 37 367, .bad 13 2089, .bad 5 2939, .ok 6 12872, .bad 5 3311, .ok 17 14876,
     .ok 3 12528, .bad 7 391, .bad 13 1531, .bad 5 811, .ok 2 10512, .ok 12 9855, .bad 7 3481,
     .bad 17 1499, .bad 5 5171, .bad 5 5543, .ok 13 23779, .ok 6 7592, .bad 7 3901, .bad 5 3641,
     .ok 3 6368, .bad 13 2203, .bad 61 313, .bad 5 2087, .bad 41 509, .bad 7 1681, .bad 101 233,
     .ok 10 1320, .bad 17 1541, .bad 29 467, .bad 5 5417, .bad 5 119, .bad 11 1433, .bad 19 853,
     .ok 11 3200, .ok 5 7376, .ok 3 13176, .bad 5 4307, .bad 17 1319, .bad 13 1759, .bad 5 4751,
     .bad 7 3457, .ok 5 10040, .bad 71 149, .ok 21 2036, .bad 31 373, .bad 5 37, .bad 13 1003,
     .bad 89 293, .bad 5 2903, .bad 43 349, .bad 53 311, .ok 5 6992, .ok 7 12835, .bad 5 3887,
     .bad 7 2917, .bad 5 4379, .bad 7 487, .ok 7 17755, .ok 15 18597, .bad 11 2393, .bad 5 5363,
     .bad 67 181, .bad 79 307, .bad 5 547, .bad 7 3907, .bad 13 1171, .ok 2 7872, .bad 59 293,
     .bad 7 2617, .bad 5 3767, .bad 11 1853, .bad 5 4283, .ok 3 15312, .bad 29 863, .bad 11 2369,
     .bad 5 1063, .ok 11 8164, .bad 7 2377, .ok 3 11472, .bad 5 3779, .ok 73 18176, .bad 7 2941,
     .ok 3 14856, .bad 89 263, .bad 19 1321, .bad 29 647, .bad 19 1021, .bad 11 1937,
     .bad 67 337, .bad 5 4643, .bad 7 3589, .bad 5 5279, .bad 5 4319, .ok 15 17409, .bad 5 5027,
     .bad 43 601, .bad 137 179, .bad 13 1999])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 334 certificates in this subtree in one reduction.
private theorem block4_2_5_from_7 :
    (search [2, 5] 2 (table.drop 3)).All Good := by
  apply certify (w :=
    [.bad 3 257, .bad 43 197, .bad 3 599, .bad 211 281, .bad 3 12577, .ok 8 2415, .bad 3 14117,
     .ok 7 23108, .bad 3 713, .bad 23 67, .bad 3 5647, .ok 12 6301, .bad 3 2567, .bad 3 5989,
     .ok 2 19253, .bad 3 1027, .bad 17 1993, .bad 3 7187, .ok 6 2573, .bad 61 101, .bad 13 3317,
     .bad 3 10267, .bad 3 1369, .bad 41 601, .bad 3 16427, .ok 34 168, .ok 31 6519, .bad 23 277,
     .bad 17 2623, .bad 3 1517, .bad 3 3539, .ok 22 7261, .bad 3 607, .bad 3 2629, .bad 3 4247,
     .bad 19 479, .bad 3 15167, .bad 11 331, .bad 79 599, .bad 83 307, .bad 3 6067, .bad 3 809,
     .bad 3 16987, .bad 89 409, .ok 15 3898, .bad 3 9707, .bad 3 397, .ok 61 10674, .bad 3 2777,
     .bad 11 541, .ok 2 20828, .bad 3 9917, .ok 27 1438, .bad 3 13487, .ok 10 15005, .bad 3 3967,
     .bad 3 529, .bad 3 11107, .ok 3 7937, .ok 3 3177, .bad 3 1763, .bad 3 6347, .bad 113 337,
     .ext 11 [8, 9, 10], .bad 37 683, .ok 11 1704, .bad 3 739, .bad 41 811, .bad 3 887,
     .bad 3 2069, .bad 47 283, .bad 17 313, .bad 167 223, .bad 3 8867, .bad 3 3547, .bad 13 1637,
     .bad 3 4729, .bad 3 179, .bad 3 3757, .bad 83 97, .ok 50 1274, .ok 11 10257, .bad 3 1789,
     .bad 3 2147, .bad 13 2477, .bad 11 1171, .bad 3 8587, .bad 3 677, .bad 3 1579, .ok 7 8708,
     .bad 31 131, .bad 97 293, .bad 3 6767, .bad 3 2707, .bad 109 149, .bad 13 167, .bad 11 1381,
     .bad 3 3617, .bad 3 1447, .bad 3 10127, .ok 2 10853, .ok 37 1914, .bad 3 643, .ok 31 1034,
     .ok 19 14333, .bad 3 1439, .bad 3 1727, .bad 59 439, .bad 13 797, .bad 3 6907, .bad 3 319,
     .bad 3 6697, .bad 113 127, .ok 27 4067, .bad 3 3827, .ok 6 3833, .ok 10 2720, .bad 19 1109,
     .bad 3 5017, .bad 3 223, .ok 3 4017, .bad 3 8027, .bad 3 1097, .bad 3 853, .ok 23 13613,
     .ok 33 1429, .bad 3 4387, .ok 27 6851, .bad 3 1237, .bad 13 1427, .bad 41 181, .bad 3 1649,
     .bad 3 17, .bad 107 193, .bad 11 751, .bad 3 5507, .ok 7 3668, .bad 3 7117, .bad 3 949,
     .bad 19 899, .ok 10 4232, .bad 3 7817, .bad 3 3127, .bad 73 257, .bad 3 1657, .ok 2 4973,
     .bad 3 2209, .bad 19 269, .bad 3 3407, .ok 3 6817, .ok 17 4572, .bad 3 1229, .bad 11 2011,
     .bad 3 1937, .ok 8 4366, .bad 3 7747, .bad 3 2077, .bad 17 733, .ok 7 5828, .bad 3 503,
     .bad 3 2357, .bad 79 179, .ok 8 4515, .bad 3 4807, .bad 3 2497, .bad 71 211, .bad 13 587,
     .bad 3 5087, .bad 3 293, .bad 13 1217, .bad 17 523, .bad 3 5927, .bad 3 1019, .ok 12 10711,
     .bad 3 3197, .ok 23 857, .bad 37 263, .bad 3 6487, .bad 3 1159, .bad 23 907, .bad 11 961,
     .bad 3 29, .bad 29 379, .bad 3 7327, .ok 30 7257, .bad 3 433, .bad 3 4037, .bad 3 4177,
     .ok 14 11780, .bad 3 4457, .bad 59 229, .bad 3 4597, .ok 2 6968, .ok 8 9240, .bad 67 233,
     .bad 3 5297, .bad 17 943, .bad 3 5437, .bad 3 1859, .ok 17 11926, .bad 3 5857, .bad 3 1999,
     .bad 3 6137, .bad 3 6277, .bad 61 311, .ok 14 18020, .bad 3 6557, .bad 11 1801, .bad 3 2279,
     .bad 3 53, .bad 3 6197, .ok 2 7868, .ok 7 5115, .ok 2 1433, .bad 3 1589, .bad 3 1907,
     .bad 17 673, .bad 3 7627, .ok 41 543, .bad 3 6857, .bad 3 1039, .bad 3 1247, .ok 2 9353,
     .ok 6 1253, .bad 3 4987, .bad 3 697, .bad 7 1493, .bad 37 113, .bad 3 929, .bad 23 727,
     .ok 2 1268, .bad 3 4217, .bad 3 1687, .bad 29 349, .ok 11 2912, .bad 3 5317, .bad 3 709,
     .bad 7 1823, .bad 3 379, .bad 19 359, .bad 3 4547, .bad 3 1357, .bad 7 1163, .bad 13 347,
     .bad 3 3007, .bad 3 1577, .ok 10 8525, .ok 8 3240, .bad 3 383, .bad 7 17, .bad 3 3887,
     .ok 2 3248, .bad 3 4327, .bad 3 2237, .ok 14 2890, .bad 3 91, .bad 73 107, .bad 3 2677,
     .bad 3 2897, .bad 23 397, .ok 37 2154, .bad 3 3557, .bad 41 271, .bad 3 1259, .bad 79 149,
     .bad 3 3997, .bad 31 401, .bad 3 737, .bad 43 257, .ok 10 3989, .bad 3 2947, .ok 3 5897,
     .bad 7 353, .bad 3 4117, .bad 3 61, .bad 41 241, .bad 3 997, .ok 38 11448, .ok 12 3501,
     .bad 3 443, .bad 3 419, .ok 2 3773, .bad 29 139, .bad 3 2687, .bad 17 283, .bad 3 1069,
     .bad 3 1777, .bad 7 1523, .ok 41 4132, .bad 3 3727, .bad 3 679, .bad 11 101, .bad 3 2297,
     .bad 3 2557, .bad 7 1133, .bad 31 281, .bad 3 3077, .ok 8 5940, .ok 7 4409, .bad 3 1199,
     .bad 3 3857, .bad 3 359, .bad 7 923, .bad 3 4307, .ok 23 3764, .bad 3 869, .ok 6 828,
     .bad 3 3287, .bad 3 1757, .bad 83 127, .bad 3 233, .ok 2 3488, .bad 3 2437, .bad 61 131,
     .ok 2 4508, .bad 7 1433, .bad 3 3457, .bad 3 1457, .ok 2 4373, .bad 3 1837, .bad 103 107,
     .bad 43 137, .bad 3 1309, .bad 79 89, .bad 3 2597, .ok 2 4088, .bad 3 2977, .bad 3 373,
     .bad 7 953, .bad 3 2377, .bad 3 2837, .ok 7 4049, .bad 3 1099, .bad 3 37])
  decide +kernel

private theorem block4_2_from_7 :
    (search [2] 3 (table.drop 3)).All Good := by
  apply certify (w :=
    [.ok 24 1109, .bad 5 2803, .bad 3 445, .ok 38 3621, .bad 3 97, .ok 5 2100, .bad 3 3491,
     .ok 13 1364, .bad 3 1951, .bad 5 2341, .bad 3 1181, .bad 5 1417, .bad 3 1489, .ok 8 3358,
     .bad 5 191, .bad 3 1061, .bad 41 139, .bad 3 2105, .bad 37 179, .bad 3 2413, .bad 3 907,
     .bad 3 3029, .bad 5 619, .bad 3 2063, .bad 3 1153, .ok 14 6437, .bad 53 79, .bad 3 2791,
     .ok 7 4532, .bad 3 209, .bad 3 2245, .bad 17 439, .bad 3 2609, .bad 5 1711, .ok 15 3935,
     .bad 3 335, .bad 3 1825, .bad 3 767, .bad 47 157, .bad 29 211, .bad 5 1543, .bad 3 1621,
     .bad 5 1087, .bad 3 731])
  decide +kernel

private theorem block4_from_3 :
    (search [] 4 (table.drop 1)).All Good := by
  apply certify (w :=
    [.bad 2 289, .bad 2 6353, .bad 2 4043, .bad 2 14149, .bad 2 361, .bad 2 20213, .bad 2 7219,
     .bad 2 1733, .bad 2 9529, .bad 2 379, .bad 2 8663, .bad 2 2599, .bad 2 6497, .bad 2 15593,
     .bad 2 683, .bad 2 8873, .bad 2 2389, .bad 2 3413, .bad 2 1493, .bad 2 17063,
     .ext 2 [1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0], .bad 2 13309, .bad 2 14333, .bad 2 5119,
     .bad 2 6143, .bad 2 4607, .bad 2 893, .bad 2 15173, .bad 2 781, .bad 2 4463, .bad 2 22313,
     .bad 2 1339, .bad 2 18743, .bad 2 3347, .bad 2 8033, .bad 2 499, .bad 2 18953, .bad 2 6983,
     .bad 2 1247, .bad 2 2993, .bad 2 5237, .bad 2 14963, .bad 2 4489, .bad 2 151, .bad 2 8453,
     .bad 2 3019, .bad 2 3623, .bad 2 18113, .bad 2 2717, .bad 2 1523, .bad 2 5329, .bad 2 7613,
     .bad 2 571, .bad 2 13703, .bad 2 407, .bad 2 11393, .bad 2 4069, .bad 2 4883, .bad 2 1831,
     .bad 2 1943, .bad 2 6799, .bad 2 9713, .bad 2 1457, .bad 2 2153, .bad 2 10763, .bad 2 3229,
     .bad 2 1129, .bad 2 1411, .bad 2 6773, .bad 2 617, .bad 2 6169, .bad 2 7403, .bad 2 2783,
     .bad 2 2087, .bad 2 1549, .bad 2 9293, .bad 2 3203, .bad 2 1201, .bad 2 1759, .bad 2 10553,
     .bad 2 233, .bad 2 11183, .bad 2 3833, .bad 2 5749, .bad 2 1037, .bad 2 2179, .bad 2 4673,
     .bad 2 5093, .bad 2 5303, .bad 2 169, .bad 2 2809, .bad 2 5723, .bad 2 5933, .bad 2 1667,
     .bad 2 3439, .bad 2 7193, .bad 2 3649, .bad 2 7823, .bad 2 991, .bad 2 8243, .bad 2 4279,
     .bad 2 137, .bad 2 9083, .bad 2 4699, .bad 2 9503, .bad 2 2507, .bad 2 10133, .bad 2 10343,
     .bad 2 653, .bad 2 1073, .bad 2 13943, .bad 2 5899, .bad 2 5363, .bad 2 1609, .bad 2 9653,
     .bad 2 1403, .bad 2 7013, .bad 2 263, .bad 2 49, .bad 2 3919, .bad 2 4703, .bad 2 949,
     .bad 2 5693, .bad 2 2393, .bad 2 3589, .bad 2 1279, .bad 2 7673, .bad 2 3053, .bad 2 3383,
     .bad 2 887, .bad 2 1939, .bad 2 4373, .bad 2 1217, .bad 2 5033, .bad 2 691, .bad 2 2929,
     .bad 2 6023, .bad 2 3259, .bad 2 107, .bad 2 829, .bad 2 259, .bad 2 4973, .bad 2 1853,
     .bad 2 2779, .bad 2 2243, .bad 2 841, .bad 2 707, .bad 2 3023, .bad 2 451, .bad 2 1999,
     .bad 2 4193, .bad 2 4583, .bad 2 323, .bad 2 5753, .bad 2 1487, .bad 2 2423, .bad 2 1817,
     .bad 2 2933, .bad 2 1849, .bad 2 3953, .bad 2 2359, .bad 2 1307, .bad 2 5483, .bad 2 1639,
     .bad 2 4133, .bad 2 2209, .bad 2 5273, .bad 2 5003, .bad 2 1337, .bad 2 751, .bad 2 4505,
     .bad 2 491, .bad 2 5891, .bad 2 2195, .bad 2 2657, .bad 2 1675, .bad 2 3581, .bad 2 2137,
     .bad 2 37, .bad 2 2321, .bad 2 1297, .bad 2 785, .bad 2 3959, .bad 2 529, .bad 2 53,
     .bad 2 2053, .bad 2 3647, .bad 2 2503, .bad 2 3273, .bad 2 1829, .bad 2 1107, .bad 2 967,
     .bad 2 4323])
  decide +kernel

private theorem count4 : (search [] 4 (table.drop 0)).All Good := by
  refine join (p := 2) rfl (by decide +kernel) ?_ ?_
  · refine join (p := 3) rfl (by decide +kernel) ?_ ?_
    · refine join (p := 5) rfl (by decide +kernel) ?_ ?_
      · exact block4_2_3_5_from_7
      · refine join (p := 7) rfl (by decide +kernel) ?_ ?_
        · exact block4_2_3_7_from_11
        · refine join (p := 11) rfl (by decide +kernel) ?_ ?_
          · exact block4_2_3_11_from_13
          · refine join (p := 13) rfl (by decide +kernel) ?_ ?_
            · exact block4_2_3_13_from_17
            · refine join (p := 17) rfl (by decide +kernel) ?_ ?_
              · exact block4_2_3_17_from_19
              · exact block4_2_3_from_19
    · refine join (p := 5) rfl (by decide +kernel) ?_ ?_
      · exact block4_2_5_from_7
      · exact block4_2_from_7
  · exact block4_from_3

-- 5 distinct prime factors
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 1470 certificates in this subtree in one reduction.
private theorem block5_2_3_5_7_from_11 :
    (search [2, 3, 5, 7] 1 (table.drop 4)).All Good := by
  apply certify (w :=
    [.ok 51 1637, .ok 71 21903, .ok 34 189115, .bad 103 157, .bad 17 10463, .bad 13 8707,
     .bad 257 3083, .ok 11 10512, .ok 2 63528, .bad 233 347, .ok 13 547306, .bad 89 6359,
     .ok 55 56756, .ok 59 323068, .ok 12 168450, .ok 3 192504, .bad 29 239, .ok 6 63532,
     .bad 37 22663, .bad 139 349, .bad 13 41047, .bad 43 7897, .ok 38 21011, .bad 563 677,
     .ok 11 220512, .bad 13 13327, .bad 137 6323, .bad 17 1223, .bad 71 3221, .ok 26 128765,
     .ok 24 73656, .bad 17 42803, .bad 307 1693, .bad 97 643, .bad 19 36109, .ok 3 291064,
     .bad 197 1583, .ok 117 113663, .bad 43 21757, .bad 41 13691, .ok 40 2235, .ok 2 25413,
     .bad 239 2339, .ok 2 16173, .bad 23 15467, .ok 18 138362, .bad 13 1777, .bad 103 2467,
     .bad 101 1601, .bad 19 6079, .bad 367 2203, .bad 271 2131, .bad 83 167, .ok 18 144009,
     .ok 2 48513, .bad 739 919, .bad 37 1873, .bad 401 1901, .ok 40 230463, .ok 72 168510,
     .bad 43 967, .ok 30 442165, .bad 19 15319, .bad 29 7169, .bad 79 1579, .bad 661 1321,
     .bad 13 47977, .bad 17 22013, .ok 61 364, .ok 38 45509, .bad 71 911, .bad 31 22951,
     .bad 17 26633, .bad 47 983, .bad 593 857, .bad 13 24877, .ok 17 135900, .bad 19 1459,
     .bad 73 4177, .bad 61 3181, .bad 17 8153, .bad 487 1423, .bad 13 6397, .bad 47 19463,
     .bad 37 15733, .ok 47 53128, .bad 23 10847, .ok 13 287875, .ok 39 3830, .bad 13 15637,
     .ok 53 75717, .bad 19 47659, .ok 43 77402, .bad 683 947, .bad 23 20087, .ok 38 1497,
     .bad 17 35873, .ok 39 49793, .bad 41 6761, .bad 59 2819, .bad 557 1493, .ok 17 88069,
     .bad 23 1607, .ok 34 370722, .ok 71 87526, .bad 181 1021, .bad 13 71077, .ok 69 56313,
     .ext 881 [297, 291], .bad 19 29179, .ok 19 122571, .bad 29 2549, .ok 51 318922,
     .bad 67 7723, .bad 139 2659, .bad 211 1051, .bad 577 1153, .bad 163 907, .ok 41 306539,
     .bad 13 34117, .bad 17 17393, .bad 23 38567, .ext 769 [708, 343], .ok 42 2708, .ok 38 972,
     .bad 353 1307, .bad 29 659, .ok 3 165624, .bad 11 12161, .bad 11 1241, .bad 29 211,
     .bad 19 5029, .ok 2 334428, .bad 131 521, .bad 17 28103, .bad 23 14837, .ok 33 3508,
     .bad 17 6263, .ok 17 40486, .bad 37 20143, .ok 78 396244, .bad 31 1321, .bad 269 1979,
     .ok 18 270744, .ok 6 170632, .ok 74 16344, .ok 15 298132, .bad 293 587, .bad 43 2857,
     .bad 379 2269, .bad 11 55841, .bad 11 6701, .bad 227 2273, .ok 7 315908, .bad 251 881,
     .bad 17 39023, .bad 43 127, .ok 14 65925, .bad 37 1033, .bad 113 4397, .ok 70 263789,
     .bad 23 1187, .bad 19 18679, .bad 41 4661, .ok 2 68253, .bad 317 2153, .ok 2 8193,
     .bad 73 2917, .ok 14 106485, .bad 17 47213, .ok 2 40953, .bad 29 19769, .bad 283 1447,
     .bad 157 313, .bad 41 15581, .bad 11 31271, .bad 17 14453, .bad 19 7759, .bad 47 15683,
     .bad 37 11953, .bad 67 163, .ok 74 97912, .ok 29 26388, .bad 109 4909, .ok 41 20017,
     .bad 17 41753, .bad 229 1669, .ok 46 243373, .ext 181 [54, 118], .bad 131 3251,
     .ok 71 25910, .bad 11 14891, .ok 41 219773, .bad 29 3389, .ok 88 179896,
     .ext 701 [344, 292], .bad 31 9511, .bad 11 80411, .ok 47 17241, .bad 11 25811, .bad 17 529,
     .ok 17 32135, .bad 11 69491, .ok 86 336575, .ok 29 58772, .ok 29 411224, .bad 19 24139,
     .bad 83 3947, .ok 11 89357, .ok 41 402750, .bad 11 361, .ok 79 258842, .ok 38 281660,
     .ok 33 92688, .ok 58 6836, .bad 23 28487, .ok 58 264398, .bad 199 439, .bad 73 8377,
     .ok 11 198557, .bad 137 1913, .ok 73 430890, .ok 99 162466, .bad 19 45979, .bad 11 47651,
     .bad 223 1567, .bad 127 5503, .ok 10 3224, .bad 137 443, .bad 67 373, .bad 11 3511,
     .ok 2 87468, .ok 67 8060, .bad 43 7057, .ok 3 83304, .bad 149 599, .bad 59 10589,
     .bad 13 34327, .ok 35 10440, .bad 163 1117, .bad 13 5767, .bad 23 22817, .ok 7 45908,
     .bad 19 19729, .bad 11 24341, .bad 11 2921, .ok 18 515884, .ok 6 187432, .ok 2 80328,
     .bad 41 2351, .ok 75 260971, .bad 29 16619, .ok 2 144588, .bad 37 193, .bad 13 9337,
     .bad 151 331, .bad 271 1291, .bad 19 1879, .bad 23 26387, .bad 269 929, .ok 37 82051,
     .bad 31 691, .ok 11 132426, .bad 11 13631, .ok 88 42685, .ok 90 741461, .bad 37 14473,
     .bad 179 359, .ok 10 404849, .ok 2 160653, .ok 11 157741, .bad 19 30439, .ok 38 4172,
     .bad 31 7831, .ok 74 77071, .bad 11 63611, .bad 11 6491, .ok 37 297216, .bad 79 4519,
     .ok 33 18208, .ok 93 368149, .ok 41 256037, .bad 13 16477, .ok 22 87650, .bad 157 4093,
     .bad 11 35051, .ext 13 [11, 5, 7, 1], .bad 127 3823, .ok 106 39713, .bad 61 2341,
     .bad 19 37579, .bad 47 1823, .bad 461 1301, .ok 38 78954, .bad 401 641, .ext 239 [200, 71],
     .bad 13 30757, .bad 89 3209, .bad 19 9019, .ok 106 325044, .bad 23 4967, .ok 31 460677,
     .bad 107 3203, .bad 11 20771, .bad 31 22111, .bad 43 10627, .bad 13 307, .bad 47 1613,
     .bad 17 1643, .bad 29 631, .ok 70 192788, .bad 71 281, .bad 89 4259, .bad 359 389,
     .bad 23 4337, .bad 11 45341, .ok 44 7934, .ok 17 133800, .ok 3 55864, .bad 11 53321,
     .bad 11 5441, .bad 13 2479, .bad 17 17603, .ok 12 14975, .ok 2 341148, .bad 41 6131,
     .bad 409 439, .bad 13 8287, .ok 12 224450, .bad 11 2671, .bad 23 347, .bad 31 4891,
     .bad 13 4297, .ok 14 363105, .ok 14 37065, .bad 11 25391, .ok 17 164312, .bad 89 269,
     .bad 11 41351, .bad 103 1627, .ok 18 113069, .ok 10 538661, .ok 2 35913, .bad 17 29573,
     .ok 2 179553, .ok 22 186102, .bad 29 22289, .bad 11 1451, .bad 71 4271, .ok 17 39448,
     .ok 41 58432, .bad 23 24287, .bad 31 12871, .ok 73 13847, .ok 11 152357, .bad 53 4517,
     .ext 379 [329, 95], .ok 118 230186, .bad 137 233, .bad 83 7307, .ok 17 65735, .bad 13 12277,
     .bad 17 5633, .ok 67 240182, .ok 52 64506, .ok 41 49089, .ok 91 14122, .ok 46 398353,
     .ok 46 90255, .bad 11 17411, .bad 13 44197, .ok 41 109037, .bad 17 2209, .ok 37 134619,
     .ok 23 33331, .bad 157 3253, .ok 3 3224, .ok 23 106284, .ok 23 32364, .bad 311 761,
     .ok 7 20708, .bad 13 42727, .bad 71 2381, .bad 17 7103, .bad 43 337, .ok 43 15544,
     .bad 11 9221, .bad 53 1367, .ok 7 434708, .bad 103 3517, .bad 29 1499, .bad 13 23407,
     .ok 7 186308, .ok 2 65208, .ok 7 335348, .ok 6 8057, .bad 43 5167, .bad 19 3559,
     .bad 11 43031, .bad 11 4391, .bad 199 1699, .bad 13 1429, .bad 73 397, .bad 17 11933,
     .bad 47 3083, .bad 227 383, .bad 19 22879, .bad 11 23711, .ext 139 [29, 65], .bad 431 1031,
     .ok 78 123182, .ok 79 6193, .bad 547 883, .bad 149 389, .bad 433 937, .bad 179 1619,
     .bad 41 4241, .ok 114 22993, .bad 17 2273, .bad 197 1373, .ok 11 70266, .bad 13 8917,
     .bad 11 52691, .bad 61 5701, .bad 109 709, .ok 38 156632, .ok 13 178352, .ok 53 170653,
     .bad 11 14051, .bad 29 15989, .ok 22 14073, .ok 33 4832, .ok 31 131065, .bad 89 479,
     .ok 31 57788, .bad 37 823, .bad 43 4957, .bad 11 13841, .bad 11 151, .bad 17 7523,
     .bad 13 7027, .bad 661 691, .bad 59 929, .bad 593 647, .bad 79 3469, .ok 6 137032,
     .ok 58 484844, .bad 13 937, .bad 11 32111, .bad 11 7751, .ok 6 50757, .ok 24 195412,
     .ok 11 27693, .ok 10 32897, .bad 31 8251, .ok 30 176641, .ok 10 98669, .bad 13 25297,
     .bad 17 1433, .bad 13 1009, .ext 349 [114, 106], .bad 107 683, .bad 173 2957, .bad 23 15887,
     .bad 11 19931, .bad 83 587, .ok 22 232550, .bad 47 5183, .ok 19 123102, .bad 17 25793,
     .ok 51 43995, .bad 11 44291, .bad 67 4363, .bad 53 3677, .ok 26 314833, .bad 17 383,
     .bad 29 6959, .bad 199 229, .bad 19 16789, .bad 43 757, .bad 13 17527, .ok 7 139508,
     .ok 42 19108, .ok 38 10831, .ok 2 48828, .bad 349 1399, .bad 13 4507, .bad 107 3833,
     .bad 23 12737, .bad 137 1283, .bad 29 449, .ok 2 201813, .ok 24 41797, .ok 18 39802,
     .ok 38 179920, .bad 11 29591, .bad 11 3551, .bad 71 3851, .bad 19 541, .bad 17 6893,
     .bad 419 839, .ok 17 9208, .bad 11 16571, .ok 13 20044, .ok 17 64352, .bad 29 13469,
     .ok 38 30875, .ok 22 7124, .bad 37 9853, .bad 109 2389, .ok 11 56826, .bad 11 42611,
     .ok 23 18138, .bad 13 1849, .bad 41 5081, .bad 373 1117, .bad 19 409, .ok 15 268340,
     .bad 109 499, .bad 13 29287, .ok 23 28739, .bad 151 1801, .bad 47 4133, .ok 3 15544,
     .ok 33 128592, .bad 29 4019, .ok 59 13097, .bad 317 1103, .bad 193 1087, .ok 50 12172,
     .bad 181 601, .bad 13 5977, .bad 17 22853, .bad 23 2027, .bad 307 1063, .bad 11 21191,
     .ok 6 116557, .bad 241 1741, .ok 44 21942, .ok 41 159232, .bad 19 8179, .ok 41 79637,
     .bad 13 21517, .bad 11 5651, .bad 89 4889, .ok 29 192940, .ok 57 16415, .bad 17 7313,
     .bad 31 12031, .ok 123 107261, .bad 79 109, .ok 10 317720, .ok 17 49652, .ok 115 124848,
     .ok 52 17438, .bad 31 9721, .bad 19 11329, .bad 13 1987, .ok 34 5352, .bad 11 11741,
     .ok 10 69752, .bad 163 2377, .bad 37 6283, .bad 17 1013, .bad 149 809, .bad 29 2969,
     .bad 151 2851, .bad 19 2719, .bad 13 27817, .bad 43 6007, .ok 30 149845, .bad 11 3131,
     .ext 491 [71, 429], .bad 23 7487, .bad 277 373, .bad 17 18233, .ok 44 36050, .bad 479 719,
     .ok 52 59660, .bad 13 10597, .bad 11 37571, .ok 101 79211, .bad 11 821, .bad 97 4003,
     .ok 43 61784, .bad 163 277, .ok 10 284456, .ok 7 193508, .ok 2 13548, .bad 13 14587,
     .bad 19 7129, .bad 67 1213, .bad 11 36941, .bad 479 509, .ok 18 5035, .ok 10 113789,
     .bad 73 1237, .ok 2 27093, .bad 251 1511, .bad 61 4441, .bad 23 7067, .bad 41 881,
     .bad 17 14873, .bad 313 577, .bad 11 9851, .ok 19 290881, .bad 13 5557, .ext 601 [456, 272],
     .bad 31 6991, .ok 22 19724, .bad 149 2909, .bad 101 2861, .ok 3 6584, .bad 11 571,
     .bad 17 2903, .ok 57 66723, .bad 443 557, .ok 33 20671, .bad 19 10909, .bad 23 6437,
     .bad 211 421, .ok 40 193246, .bad 19 1039, .ok 2 69093, .bad 89 1109, .ok 2 29613,
     .bad 257 1613, .bad 13 22777, .bad 11 16151, .bad 13 3037, .bad 43 6427, .bad 307 643,
     .bad 83 1427, .ok 65 240590, .ext 281 [210, 140], .bad 11 35891, .ok 117 16314,
     .bad 79 1999, .bad 131 2411, .ok 2 5568, .bad 17 4583, .bad 19 2929, .bad 23 16937,
     .bad 67 4153, .ok 24 23676, .bad 47 4973, .bad 73 2287, .bad 109 919, .ok 28 139551,
     .bad 113 197, .ok 10 140249, .ok 14 103365, .bad 11 6071, .bad 31 10771, .ok 10 180317,
     .ext 211 [66, 37], .bad 11 28331, .ok 23 125841, .bad 23 5807, .ok 33 242870, .ok 41 32617,
     .bad 17 15713, .bad 37 4813, .bad 13 27397, .ok 29 7720, .bad 43 2017, .bad 41 1511,
     .bad 13 23827, .ok 15 34708, .ok 24 184326, .bad 37 5023, .bad 19 5869, .bad 67 4993,
     .ok 2 12393, .bad 89 1949, .bad 23 5387, .bad 17 4373, .bad 11 33791, .bad 83 2687,
     .bad 29 1709, .bad 19 961, .bad 383 647, .bad 13 11437, .bad 11 9011, .bad 103 2887,
     .ok 19 41754, .bad 521 761, .bad 23 557, .ok 48 76642, .bad 13 379, .bad 41 7811,
     .ok 6 32032, .bad 367 733, .bad 17 11303, .bad 11 10481, .bad 157 2203, .ok 10 23069,
     .bad 19 9439, .bad 53 2417, .bad 101 761, .ok 2 192153, .bad 13 17737, .ok 26 41413,
     .ok 13 193149, .bad 11 23291, .bad 347 443, .ok 41 32535, .bad 23 13367, .bad 97 2113,
     .ok 59 536, .ok 28 45756, .ok 33 42670, .ok 92 80383, .bad 13 3247, .bad 11 26861,
     .ok 40 153052, .ok 13 68199, .bad 23 16517, .bad 107 263, .bad 281 701, .bad 11 12791,
     .ok 29 40784, .bad 463 547, .bad 23 2447, .bad 17 16553, .bad 109 1549, .bad 31 3631,
     .ok 31 174318, .bad 13 17317, .bad 13 1147, .bad 29 3599, .ok 11 54230, .ok 74 85706,
     .bad 41 1091, .bad 353 887, .bad 139 1609, .ok 14 124620, .bad 11 2711, .bad 13 16057,
     .ok 10 134201, .bad 137 653, .bad 349 769, .bad 19 3139, .ok 61 117386, .ok 13 82592,
     .bad 101 1181, .bad 11 32531, .bad 17 14033, .ok 26 1795, .bad 239 449, .ok 42 74868,
     .bad 11 34841, .bad 11 4181, .bad 23 13997, .bad 227 1013, .bad 281 491, .ok 17 9035,
     .bad 11 19511, .bad 83 1847, .bad 59 1559, .ok 61 36250, .bad 13 4717, .bad 257 1193,
     .bad 71 2591, .bad 29 4229, .bad 97 3793, .bad 61 4021, .bad 47 353, .ok 2 58068,
     .bad 11 7541, .bad 71 701, .bad 137 2543, .ok 31 88333, .bad 17 8783, .ok 13 12775,
     .bad 29 8009, .ok 6 138257, .bad 13 589, .ok 61 34329, .ok 38 61160, .ok 78 302102,
     .ok 17 35149, .ok 92 102518, .bad 11 24131, .ok 7 14948, .ok 2 61008, .ok 3 58104,
     .ok 42 51088, .ok 3 244024, .ok 67 245909, .bad 11 14261, .bad 71 491, .ok 10 219629,
     .bad 17 10253, .bad 23 4547, .ok 2 156873, .bad 113 617, .bad 11 2881, .bad 37 5653,
     .bad 19 7339, .ok 43 246496, .ok 18 5210, .bad 41 3191, .bad 113 827, .bad 47 1193,
     .ok 3 186904, .ok 15 157012, .bad 29 1289, .bad 53 4937, .bad 11 16991, .bad 127 883,
     .bad 23 14627, .ok 39 38378, .bad 101 3701, .bad 17 13193, .ok 53 93151, .bad 19 15739,
     .bad 13 1567, .ok 3 95064, .bad 179 569, .bad 23 2657, .ok 22 263907, .bad 19 9649,
     .bad 131 311, .bad 13 21937, .bad 31 6571, .bad 11 11111, .bad 43 8527, .bad 17 4793,
     .bad 29 8429, .bad 107 1523, .ok 23 28364, .ok 29 8806, .ok 3 98984, .bad 11 9641,
     .bad 17 3743, .bad 71 4481, .ok 12 79550, .bad 59 719, .ok 29 266252, .bad 113 1877,
     .ok 10 114545, .bad 37 2293, .bad 199 1279, .ok 113 162286, .bad 11 30851, .bad 97 223,
     .bad 13 11647, .bad 37 79, .ok 31 56549, .ok 2 162228, .ok 89 118204, .ok 2 21633,
     .bad 17 17813, .bad 163 1327, .bad 233 557, .bad 31 2791, .bad 113 2297, .bad 11 15731,
     .bad 23 15047, .bad 23 977, .ok 12 65550, .bad 283 397, .ok 2 33708, .bad 11 30641,
     .ok 7 173348, .bad 13 3457, .ok 66 138291, .bad 37 6073, .bad 29 4649, .bad 11 8171,
     .ok 26 217813, .bad 67 2683, .bad 263 1367, .bad 11 2081, .ok 14 148800, .ok 40 83017,
     .bad 43 1597, .bad 131 2621, .bad 13 1219, .bad 17 2693, .bad 67 4783, .ok 44 140506,
     .ok 82 122349, .bad 19 4819, .bad 11 24971, .bad 149 1229, .bad 19 1249, .bad 11 15101,
     .bad 13 9127, .ok 3 47464, .ok 17 209400, .bad 17 739, .bad 31 1531, .ok 54 178469,
     .ok 40 112758, .ok 23 12404, .bad 23 4127, .bad 163 1747, .bad 229 829, .bad 149 179,
     .bad 23 8117, .ok 3 88904, .bad 29 2759, .bad 11 21821, .bad 41 1301, .ok 2 133353,
     .bad 17 9413, .ok 61 40285, .ok 13 270817, .ok 19 190921, .bad 11 2501, .ok 11 35024,
     .bad 67 2053, .ok 28 38346, .ok 22 78801, .ok 73 5349, .bad 19 14479, .bad 13 12697,
     .bad 17 6473, .bad 11 30011, .bad 29 7589, .ok 2 14388, .bad 37 5443, .bad 97 1483,
     .ok 6 71932, .bad 73 3547, .bad 11 5231, .ok 29 109157, .bad 53 3257, .bad 157 733,
     .bad 13 26557, .bad 23 10007, .ok 24 20701, .ok 18 124887, .bad 13 11227, .bad 11 7961,
     .bad 29 9059, .bad 79 739, .ok 85 185528, .ok 2 87573, .bad 59 1979, .ok 29 36265,
     .bad 293 797, .bad 13 2407, .ok 28 101721, .bad 17 9203, .ok 38 76617, .bad 11 25601,
     .ok 2 31293, .bad 157 1993, .bad 197 953, .bad 47 2663, .bad 193 1297, .bad 19 1669,
     .bad 67 3313, .ok 23 144787, .ok 18 89864, .bad 43 6637, .ok 54 48207, .bad 17 18653,
     .ok 2 95133, .bad 11 11531, .ok 38 73472, .ok 11 23990, .bad 11 20981, .bad 353 467,
     .ok 41 67590, .ok 33 179870, .bad 23 2867, .bad 29 11369, .bad 13 15217, .bad 43 3067,
     .ok 31 161691, .ok 29 24817, .ok 2 119808, .bad 31 5521, .bad 103 997, .bad 239 1289,
     .bad 223 307, .bad 47 7283, .bad 11 18671, .bad 269 509, .bad 251 1091, .bad 17 2063,
     .bad 127 1933, .bad 11 15941, .ok 34 27884, .ok 23 150977, .ok 74 25666, .bad 13 26977,
     .ok 11 95657, .ok 31 22657, .ok 11 229561, .bad 47 773, .bad 23 11057, .bad 373 487,
     .ok 6 90832, .bad 19 17209, .ok 26 8410, .ok 2 108993, .bad 11 1201, .bad 13 22357,
     .ok 11 27350, .bad 11 23921, .ok 3 125304, .ok 2 56388, .bad 373 907, .ok 40 35751,
     .bad 41 5501, .bad 53 2837, .ok 31 271650, .ok 2 19008, .bad 13 20467, .ok 50 186300,
     .ok 11 20744, .bad 17 20123, .bad 11 6911, .ok 38 198091, .ok 26 87742, .ok 11 110586,
     .ok 22 23724, .ok 10 252704, .bad 13 15427, .ok 68 108012, .ok 23 27926, .bad 59 4079,
     .ok 17 66081, .bad 11 29171, .ok 17 26243, .bad 61 4651, .bad 191 1061, .ok 3 81064,
     .bad 103 787, .bad 19 12799, .bad 223 727, .bad 17 19073, .bad 11 3761, .bad 73 3967,
     .bad 61 3391, .bad 13 9547, .bad 97 853, .bad 89 2789, .bad 127 1303, .bad 19 17419,
     .bad 23 79, .ok 13 112525, .bad 223 937, .ok 91 37289, .bad 19 4399, .ok 26 86821,
     .bad 17 9833, .bad 13 25717, .bad 73 607, .bad 37 8383, .bad 11 1831, .bad 307 433,
     .bad 13 6817, .ok 61 231055, .ext 421 [143, 64], .ok 3 31224, .bad 11 29801, .bad 41 5711,
     .bad 13 10807, .bad 229 409, .bad 29 9689, .bad 19 9859, .bad 13 3667, .ok 10 300332,
     .bad 29 8219, .bad 11 13001, .bad 67 1423, .bad 229 1249, .bad 31 6151, .ok 18 29407,
     .ok 12 140275, .bad 83 2897, .ok 66 115920, .ok 30 93005, .bad 11 26231, .bad 13 14797,
     .bad 167 293, .bad 13 26347, .bad 11 22241, .bad 181 811, .ok 6 81557, .bad 173 1697,
     .bad 17 11513, .bad 53 947, .ok 35 243816, .ok 38 19850, .bad 37 2713, .ok 18 284429,
     .bad 11 18251, .bad 11 4601, .bad 59 4289, .bad 149 1019, .ok 6 84357, .bad 151 2011,
     .ok 29 76817, .ok 23 32108, .bad 17 15503, .bad 31 5101, .bad 47 2243, .bad 11 28751,
     .bad 23 9167, .bad 31 1741, .ok 18 164927, .ok 3 107944, .ok 6 89957, .bad 79 4099,
     .bad 59 3659, .bad 11 5021, .ok 14 256440, .bad 67 2473, .bad 13 8497, .bad 17 19493,
     .bad 173 1277, .bad 17 3323, .bad 13 21727, .ok 3 112984, .bad 11 10271, .bad 19 17839,
     .ok 22 10293, .ok 14 52860, .ok 14 264240, .bad 11 1411, .bad 43 2647, .ok 6 284557,
     .bad 233 977, .ok 23 43019, .bad 11 26441, .bad 47 79, .ok 18 32335, .ok 137 224326,
     .ok 12 24600, .bad 19 15529, .bad 23 7697, .bad 107 1103, .bad 13 18157, .bad 103 577,
     .ok 62 139052, .bad 131 1361, .ok 23 41366, .bad 11 21611, .bad 37 1663, .ok 42 300368,
     .bad 11 16781, .bad 109 1129, .ok 23 128434, .bad 11 5861, .ok 3 214904, .bad 269 719,
     .ok 2 64473, .bad 13 19837, .bad 241 271, .bad 251 1301, .ok 35 190368, .ok 2 65313,
     .ok 41 95617, .ok 10 59168, .ok 61 97040, .bad 31 6361, .bad 11 11951, .bad 467 563,
     .ok 12 27750, .ok 10 299576, .bad 41 4871, .bad 211 631, .ok 59 94837, .bad 13 5347,
     .bad 151 1381, .ok 2 69513, .ok 86 184369, .bad 17 4163, .bad 11 19301, .bad 59 2399,
     .bad 19 14899, .ok 13 11224, .ok 22 149075, .bad 17 8573, .ok 41 120899, .ok 11 39988,
     .ok 7 188468, .ok 2 73293, .bad 11 26651, .ok 86 948, .bad 13 17107, .bad 173 857,
     .bad 61 4861, .ok 24 53426, .bad 11 20561, .bad 131 1151, .bad 13 23197, .bad 37 2083,
     .bad 19 12169, .bad 13 11857, .bad 149 2069, .bad 11 7121, .bad 17 13823, .bad 41 3821,
     .ok 17 55309, .bad 19 4189, .bad 13 18367, .bad 11 14471, .bad 241 1321, .bad 13 6187,
     .ok 101 119552, .ok 18 98322, .ok 57 197605, .bad 151 541, .ok 35 238104, .bad 19 8599,
     .bad 23 14207, .bad 263 317, .bad 67 3733, .ok 43 38820, .bad 37 9013, .ok 35 81840,
     .bad 257 983, .bad 11 15311, .bad 181 1861, .bad 13 6607, .ok 13 138759, .bad 283 607,
     .ok 52 62661, .bad 23 499, .bad 13 13537, .ok 10 79580, .ok 28 123171, .bad 151 1171,
     .ok 6 75432, .bad 13 20887, .bad 157 1153, .ok 48 9520, .bad 53 5147, .bad 23 7907,
     .bad 11 8381, .bad 233 1187, .bad 47 3923, .bad 31 3001, .bad 19 14689, .bad 43 4327,
     .ok 2 47148, .bad 191 1481, .bad 17 11093, .ok 13 36925, .bad 13 22147, .bad 367 523,
     .bad 11 8801, .bad 359 809, .bad 37 5233, .ok 28 45171, .ok 2 145848, .bad 139 1399,
     .bad 101 971, .ok 34 129833, .bad 11 1621, .ok 6 83832, .bad 523 577, .bad 23 8747,
     .bad 13 7867, .bad 97 3163, .bad 137 1493, .bad 97 1063, .bad 11 28121, .ok 40 97995,
     .bad 43 2437, .bad 31 10141, .ok 13 128986, .bad 73 1447, .ok 2 158448, .bad 19 11119,
     .bad 139 769, .bad 13 24667, .bad 71 3011, .bad 23 4757, .bad 383 857, .bad 127 1723,
     .ok 3 73224, .bad 167 1973, .bad 13 16897, .bad 17 6683, .bad 19 11959, .bad 313 367,
     .bad 31 7411, .bad 53 2207, .ok 59 194349, .bad 137 863, .ok 2 118233, .bad 19 331,
     .bad 353 677, .bad 11 991, .bad 23 10427, .ok 12 50500, .bad 11 22031, .bad 131 941,
     .bad 101 2441, .bad 11 11321, .bad 263 947, .ok 7 107828, .bad 11 22871, .ok 2 63108,
     .bad 13 19417, .bad 19 6709, .ok 10 229457, .bad 23 5597, .bad 79 3259, .bad 13 9967,
     .bad 19 13639, .bad 61 2131, .bad 17 15293, .ok 13 61172, .ok 2 132513, .bad 227 593,
     .ok 10 242309, .bad 13 799, .bad 11 24551, .bad 83 1637, .bad 439 619, .ok 38 25299,
     .bad 13 21097, .bad 11 12581, .ok 11 25173, .bad 127 1093, .bad 227 1223, .bad 79 1789,
     .ok 65 82689, .bad 17 8363, .ok 30 274893, .bad 19 7549, .bad 37 7753, .bad 31 151,
     .bad 59 4919, .ok 12 61350, .bad 41 7181, .ok 2 74448, .bad 11 2461, .ok 11 27464,
     .bad 311 971, .ok 7 130868, .bad 29 10529, .bad 59 2609, .bad 31 9931, .ok 7 133028,
     .bad 211 1471, .bad 337 463, .bad 313 997, .bad 23 6857, .ok 31 81430, .bad 43 3697,
     .bad 13 24457, .ok 13 73772, .bad 137 2333, .bad 11 14681, .bad 19 16999, .bad 13 12487,
     .ok 2 162333, .bad 29 5699, .bad 43 7687, .bad 19 8809, .ok 2 84948, .bad 37 4603,
     .ok 10 155180, .bad 401 431, .ok 3 115784, .ok 12 72550, .ok 3 117464, .bad 271 661,
     .bad 11 16361, .ok 7 154628, .bad 61 2971, .bad 13 14167, .bad 17 10883, .bad 107 1733,
     .ok 12 77625, .ok 3 126984, .bad 19 10069, .ok 24 136726, .bad 13 15007, .ok 2 98388,
     .bad 73 2707, .bad 71 2801, .ok 2 100068, .bad 11 18461, .ok 7 174788, .ok 15 191508,
     .bad 17 12143, .ok 35 202200, .ok 12 87250, .ok 48 22120, .bad 199 1069, .bad 29 7379,
     .bad 149 1439, .bad 317 683, .bad 11 19721, .ok 7 187028, .ok 12 91800, .bad 17 12983,
     .bad 181 1231, .bad 19 11749, .ok 28 104256, .bad 53 4307, .bad 197 1163, .bad 89 2579,
     .bad 107 2153, .ok 6 193032, .ok 2 116448, .ok 35 227904, .bad 113 2087, .ok 53 53734,
     .ok 15 225612, .bad 17 14243, .bad 13 18787, .ok 6 204932, .bad 37 6703, .bad 11 22661,
     .bad 29 8639, .bad 179 1409, .ok 39 150265, .ok 18 71010, .ok 17 105771, .bad 61 4231,
     .bad 11 23501, .ok 2 129888, .bad 31 8461, .ok 6 220332, .ok 19 211733, .bad 41 6551,
     .ok 7 230948, .bad 17 15923, .bad 19 751, .bad 11 2251, .bad 47 5813, .bad 23 11897,
     .ok 28 127461, .bad 11 25181, .ok 33 42065, .ok 3 185784, .bad 41 6971, .bad 19 15109,
     .bad 31 9301, .ok 23 214379, .ok 6 244832, .bad 449 659, .bad 13 22987, .ok 3 199784,
     .bad 11 27281, .ok 35 292368, .ok 56 221303, .ok 6 253232, .bad 11 27701, .ok 50 177026,
     .bad 17 18023, .bad 541 571, .bad 19 16369, .bad 29 10739, .bad 23 13577, .bad 47 6653,
     .bad 17 18443, .bad 433 727, .bad 53 5987, .ok 19 235684, .bad 43 7477, .ok 14 300900,
     .bad 227 1433, .bad 13 25087, .bad 31 10561, .bad 109 3019, .bad 173 1907])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 476 certificates in this subtree in one reduction.
private theorem block5_2_3_5_11_from_13 :
    (search [2, 3, 5, 11] 1 (table.drop 5)).All Good := by
  apply certify (w :=
    [.bad 7 613, .bad 43 1297, .bad 41 1151, .bad 19 1129, .bad 17 16403, .ok 22 225248,
     .ok 60 51898, .bad 61 211, .ok 29 150032, .bad 67 2113, .bad 7 9193, .ok 3 214504,
     .ok 31 36151, .bad 7 60673, .ok 2 96528, .ok 28 70354, .bad 19 18289, .ok 29 2988,
     .bad 71 1571, .bad 7 13483, .ok 21 22493, .bad 7 30643, .ok 6 21457, .bad 7 6829,
     .bad 59 4799, .bad 179 719, .bad 31 2491, .bad 23 16787, .ok 6 193057, .ext 131 [35, 37],
     .bad 41 5441, .bad 23 8207, .bad 239 359, .bad 19 22579, .ok 34 40916, .ok 38 47454,
     .bad 7 22063, .bad 7 4903, .bad 503 887, .ok 38 168929, .bad 157 1093, .bad 19 5419,
     .bad 499 619, .bad 83 827, .bad 31 11071, .bad 17 12113, .bad 107 1283, .ok 79 323296,
     .bad 7 39223, .bad 31 181, .bad 283 337, .bad 13 4747, .ok 42 11396, .ok 22 294548,
     .bad 139 1009, .ok 6 14032, .bad 7 5839, .ok 38 112091, .bad 19 4429, .bad 7 7213,
     .bad 37 6823, .ok 43 42314, .bad 7 229, .bad 19 10039, .bad 83 1487, .ok 22 53573,
     .bad 13 21577, .bad 41 821, .bad 7 24043, .ok 19 26593, .ok 38 119620, .ok 63 10393,
     .bad 7 35263, .bad 29 3869, .bad 23 2927, .bad 463 727, .ok 13 31084, .bad 37 1213,
     .ok 62 126740, .bad 13 10357, .bad 7 12823, .ok 7 153882, .bad 31 5791, .ok 11 5712,
     .ok 10 107228, .bad 7 9853, .bad 107 293, .bad 7 457, .bad 13 1447, .ok 11 188112,
     .bad 163 577, .ok 3 37624, .bad 283 997, .bad 31 5461, .ok 18 7682, .ok 31 192177,
     .ok 17 89273, .ok 10 56441, .bad 37 229, .bad 17 2213, .bad 137 1373, .bad 7 16123,
     .bad 7 3583, .ok 26 222853, .bad 89 1409, .bad 67 1123, .ok 21 86010, .bad 103 487,
     .bad 17 14753, .bad 29 5189, .bad 13 7717, .ok 7 85996, .bad 7 28663, .ok 12 3175,
     .ok 40 126604, .bad 29 2879, .ok 3 25304, .bad 31 6121, .bad 7 3253, .bad 13 19267,
     .bad 257 443, .ok 6 56932, .ok 14 14652, .bad 17 893, .bad 37 4513, .bad 7 1549,
     .ok 37 38193, .bad 109 2089, .ok 2 68313, .bad 97 313, .bad 13 11677, .ok 71 7768,
     .bad 17 16073, .bad 41 1481, .bad 7 26023, .ok 104 54986, .bad 89 2729, .bad 17 563,
     .bad 23 199, .bad 109 439, .ok 2 119628, .ok 7 20515, .ok 3 95704, .ok 47 73350,
     .bad 7 36913, .ok 6 15957, .bad 173 1217, .ok 2 47853, .bad 7 8203, .bad 17 10133,
     .ok 56 26716, .bad 7 27343, .bad 41 2801, .ok 34 11293, .ok 37 31075, .bad 19 8059,
     .bad 13 787, .bad 43 2617, .ok 22 48848, .bad 29 8819, .bad 47 653, .bad 173 887,
     .bad 7 1879, .bad 7 2923, .ok 2 112533, .ok 29 28250, .ok 37 31557, .bad 89 2069,
     .bad 151 271, .ok 28 80407, .ok 13 56672, .bad 223 367, .ok 14 157849, .bad 7 23383,
     .ok 50 2248, .bad 19 7069, .ok 10 54956, .bad 7 5233, .ok 17 53885, .ok 2 54948,
     .ok 21 12813, .bad 7 17443, .bad 61 1201, .bad 271 811, .bad 13 289, .bad 59 4139,
     .ok 23 12764, .bad 23 4247, .bad 347 563, .bad 7 1933, .bad 31 4801, .ok 11 61512,
     .ok 17 16731, .bad 7 28993, .bad 13 9367, .ok 2 13533, .ok 34 35849, .ok 10 73073,
     .bad 239 1019, .ok 17 15935, .bad 229 709, .bad 7 2209, .ok 7 30933, .bad 23 617,
     .bad 13 12007, .ok 73 42838, .ok 40 30904, .ok 23 46295, .ok 48 45279, .bad 101 281,
     .bad 41 3461, .bad 7 12163, .bad 31 1831, .bad 47 3623, .bad 61 1861, .bad 29 7829,
     .ok 12 6475, .bad 7 24373, .ok 6 64632, .bad 19 2449, .bad 73 3187, .ok 3 93064,
     .bad 67 463, .bad 43 3607, .bad 29 3209, .bad 7 8863, .bad 13 14317, .bad 167 743,
     .ok 12 7300, .ok 19 131655, .bad 7 12493, .bad 137 383, .ok 2 78708, .ok 6 29157,
     .ok 26 6753, .bad 17 6173, .bad 43 1627, .bad 7 29983, .ok 7 79962, .ok 30 18852,
     .bad 61 3511, .bad 67 1453, .ok 10 52580, .bad 7 25033, .bad 7 5563, .bad 13 14977,
     .bad 197 593, .bad 19 4099, .bad 109 1429, .bad 41 491, .bad 7 4519, .bad 251 401,
     .bad 131 461, .bad 23 7877, .bad 13 3097, .bad 47 4283, .bad 269 449, .bad 7 11503,
     .bad 17 9473, .ok 17 3919, .bad 7 15793, .bad 113 587, .bad 13 15307, .ok 22 42233,
     .ok 46 52918, .ok 6 110557, .bad 59 1499, .bad 79 2239, .ok 12 9775, .bad 193 607,
     .bad 13 5407, .bad 433 487, .ok 24 21502, .bad 7 2869, .bad 17 5513, .ok 13 158617,
     .ok 38 672, .bad 23 5237, .ok 3 48184, .bad 7 30973, .bad 7 6883, .ok 2 72273, .bad 173 557,
     .ext 439 [286, 267], .bad 29 31, .bad 13 10027, .bad 7 11173, .bad 23 2267, .ok 21 59610,
     .ok 47 8922, .bad 73 2857, .bad 7 559, .ok 23 29795, .ok 2 41088, .bad 29 1889,
     .ok 47 118932, .ext 331 [58, 196], .bad 7 31303, .bad 23 1277, .bad 19 7729, .bad 17 5183,
     .ok 2 29373, .ok 10 158609, .bad 7 16783, .bad 7 4573, .bad 29 5519, .bad 13 7387,
     .bad 73 877, .bad 149 1289, .bad 19 6739, .ok 29 29912, .bad 17 9803, .ok 11 90912,
     .bad 7 9523, .bad 31 6451, .ok 47 96492, .bad 19 1789, .ok 11 154512, .bad 107 953,
     .bad 157 433, .bad 23 8867, .bad 7 19423, .ok 30 34164, .ok 22 168548, .bad 7 15133,
     .ok 10 63569, .bad 13 16297, .ok 149 115796, .bad 13 2767, .bad 7 25693, .bad 31 3481,
     .ok 17 25408, .ok 56 59150, .bad 89 419, .ok 19 137404, .ok 7 79915, .bad 13 5737,
     .ok 35 17082, .ok 38 14376, .bad 19 11029, .ok 12 52400, .bad 109 769, .ok 7 95802,
     .bad 17 2543, .bad 53 2447, .ok 2 43233, .bad 7 3529, .bad 29 1559, .bad 23 5897,
     .bad 19 4759, .bad 193 937, .bad 7 6553, .bad 241 571, .bad 13 7057, .bad 17 10793,
     .ok 37 25287, .bad 7 21073, .bad 43 2287, .ok 142 178817, .ok 13 23012, .ok 2 74748,
     .ok 2 49833, .ok 14 128149, .bad 197 263, .bad 17 9143, .bad 7 14803, .ok 23 18044,
     .ok 17 34823, .bad 7 23053, .ok 2 53793, .bad 7 7873, .ok 11 150312, .ok 17 32435,
     .bad 37 1543, .ok 24 121341, .bad 227 503, .bad 19 3109, .ok 11 161112, .bad 31 3811,
     .bad 7 1219, .bad 29 6179, .bad 67 1783, .ok 3 42024, .bad 7 3859, .bad 13 9697,
     .ok 40 46216, .ok 11 173712, .bad 17 7493, .ok 2 32508, .bad 101 1931, .ok 53 54024,
     .bad 17 3863, .bad 19 10369, .bad 7 18763, .bad 179 389, .bad 47 2963, .bad 7 10513,
     .bad 53 2777, .bad 23 3257, .bad 7 21403, .ok 10 68024, .ok 2 75573, .bad 17 4523,
     .bad 61 2521, .bad 13 6067, .bad 233 677, .ok 2 39768, .bad 7 22723, .bad 7 11833,
     .bad 19 8719, .ok 46 71951, .bad 29 5849, .bad 229 379, .bad 23 7547, .ok 83 70672,
     .bad 7 25363, .ok 11 81312, .bad 383 467, .ok 2 45708, .ok 13 84392, .bad 47 1973,
     .bad 191 971, .bad 61 1531, .bad 7 26683, .bad 7 13813, .ok 54 82420, .bad 7 14473,
     .ok 35 167921, .bad 29 3539, .ok 12 43050, .bad 13 619, .bad 19 5749, .ok 15 103812,
     .bad 307 373, .bad 7 16453, .ok 15 108740, .ok 11 107712, .bad 281 431, .ok 2 61548,
     .bad 181 691, .bad 97 1303, .bad 31 4141, .ok 2 65508, .ok 21 12624, .bad 71 1901,
     .bad 7 19753, .bad 13 10687, .ok 53 128866, .bad 7 20413, .bad 277 523, .ok 3 97464,
     .ok 19 15616, .bad 23 6557, .bad 7 21733, .ok 3 101864, .ok 11 140112, .ok 6 131732,
     .ok 17 47285, .bad 311 521, .bad 13 12667, .bad 7 23713, .ok 23 80357, .bad 19 9049,
     .bad 107 1613, .ok 40 129475, .ok 26 104167, .bad 397 463, .bad 47 3953, .bad 179 1049,
     .ok 3 125624, .bad 13 14647, .bad 7 27673, .ok 10 176132, .bad 43 4597, .bad 7 28333,
     .bad 17 11783])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 313 certificates in this subtree in one reduction.
private theorem block5_2_3_5_13_from_17 :
    (search [2, 3, 5, 13] 1 (table.drop 6)).All Good := by
  apply certify (w :=
    [.bad 19 349, .bad 269 419, .bad 7 1759, .ok 6 27632, .bad 83 1997, .ok 2 9948,
     .bad 19 13609, .bad 11 9041, .ok 60 28901, .bad 61 4891, .bad 7 25573, .bad 89 149,
     .bad 7 32203, .bad 11 15671, .ok 40 31533, .bad 7 5683, .ok 6 165757, .bad 131 911,
     .bad 11 2411, .bad 7 18943, .ok 7 11373, .ok 29 172867, .bad 29 1829, .bad 163 1627,
     .bad 41 3881, .bad 43 2467, .ok 63 37107, .ok 2 3708, .bad 7 20113, .ok 31 34213,
     .bad 7 5293, .bad 11 1531, .bad 11 2021, .bad 41 2711, .bad 17 3923, .bad 29 6899,
     .ok 6 12357, .ok 21 107290, .bad 7 27523, .ok 2 37053, .bad 173 257, .bad 31 7171,
     .bad 83 1607, .ok 7 8476, .ok 41 10885, .bad 7 12703, .bad 11 24251, .ok 33 9015,
     .ok 7 25413, .bad 53 2237, .bad 59 4019, .ok 42 1110, .bad 7 29473, .bad 11 10601,
     .ok 39 43740, .ok 10 201836, .bad 17 1583, .bad 197 683, .bad 7 11533, .bad 47 5153,
     .bad 7 2563, .ok 11 21213, .bad 271 331, .bad 107 503, .ok 6 134557, .bad 53 677,
     .bad 17 10553, .ok 34 72850, .ok 82 58716, .bad 11 19571, .bad 7 2929, .ok 3 7544,
     .ok 3 98024, .bad 11 5141, .ok 2 16968, .bad 19 8929, .bad 137 743, .ok 2 11313,
     .bad 17 6653, .bad 79 859, .bad 7 29083, .bad 7 6463, .ok 7 64636, .ok 17 39935,
     .ok 17 63886, .bad 11 16451, .bad 107 113, .bad 7 22453, .bad 61 991, .bad 19 1909,
     .bad 151 1201, .bad 233 467, .ok 24 11107, .bad 11 10991, .bad 7 10363, .bad 269 809,
     .bad 137 353, .bad 59 2459, .ext 311 [288, 143], .ok 21 18444, .ok 3 9624, .bad 149 1259,
     .bad 23 3137, .ok 19 4576, .ok 12 90200, .bad 7 18553, .bad 7 589, .bad 113 1277,
     .bad 11 7871, .bad 197 293, .bad 43 4027, .bad 67 1723, .ok 43 9712, .bad 97 2143,
     .bad 17 4703, .bad 7 979, .bad 23 6257, .ok 23 2804, .bad 7 22843, .bad 37 2593,
     .bad 167 383, .bad 19 10099, .ok 22 29095, .bad 31 541, .bad 71 1181, .ok 15 46972,
     .bad 11 13721, .bad 17 1973, .bad 67 2503, .ok 23 26272, .bad 7 1369, .bad 53 3797,
     .ok 7 19173, .bad 23 797, .bad 7 13093, .bad 127 433, .bad 199 829, .bad 61 601,
     .ok 26 176277, .bad 109 1009, .bad 17 4313, .bad 11 13331, .bad 7 2953, .bad 181 571,
     .ok 21 32503, .bad 17 10943, .ok 2 20673, .bad 11 18791, .ok 54 80438, .bad 89 929,
     .bad 7 23623, .ok 10 20720, .bad 103 1117, .ok 3 46024, .ok 26 44277, .bad 7 19723,
     .ok 7 52602, .ok 55 46912, .bad 37 643, .bad 7 16993, .bad 149 479, .ok 26 45777,
     .bad 349 409, .bad 11 8651, .ok 33 132681, .bad 7 3733, .ok 12 54450, .bad 277 283,
     .bad 11 4751, .ok 18 148089, .bad 127 823, .ok 12 11550, .ok 44 40950, .ok 14 17815,
     .ok 14 19793, .bad 17 9773, .bad 7 15823, .bad 71 401, .bad 11 12941, .ok 2 42708,
     .ok 2 28473, .bad 7 24403, .bad 47 2423, .bad 11 2801, .bad 127 1213, .ok 41 27094,
     .bad 7 8803, .bad 401 461, .bad 251 491, .ok 12 13500, .bad 23 7037, .bad 7 13873,
     .bad 101 641, .bad 167 1163, .bad 11 11771, .bad 103 337, .bad 7 24793, .bad 101 1031,
     .bad 11 6311, .ok 7 39676, .ok 37 13329, .ok 7 135115, .bad 7 16213, .bad 29 2609,
     .ext 389 [162, 16], .bad 11 3581, .ok 15 110308, .ok 26 75777, .ok 28 61927, .bad 17 139,
     .ok 15 112492, .ok 18 22335, .ok 68 54416, .bad 29 1439, .bad 11 11381, .bad 7 11923,
     .bad 71 2351, .bad 7 6073, .bad 73 1747, .ok 18 23635, .bad 97 1753, .ok 3 29384,
     .bad 29 4559, .bad 19 4639, .bad 7 25183, .ok 15 46244, .bad 139 1069, .bad 23 4307,
     .bad 19 2689, .ok 47 114185, .ok 59 29501, .bad 7 7633, .bad 79 2029, .ok 50 19285,
     .bad 23 2357, .bad 7 3319, .ok 17 44661, .ok 12 24225, .ok 10 156908, .bad 7 16603,
     .bad 7 8413, .bad 11 16061, .bad 19 6199, .ok 14 13135, .ok 12 76550, .bad 151 811,
     .bad 151 421, .bad 7 18163, .bad 11 5921, .ok 21 68253, .bad 109 619, .bad 23 5867,
     .bad 7 9973, .bad 17 8213, .bad 73 967, .ok 6 117657, .bad 163 457, .bad 7 21283,
     .bad 7 10753, .bad 47 3203, .ok 53 20348, .bad 37 4153, .ok 2 38808, .bad 11 14111,
     .bad 11 7481, .ok 10 148133, .bad 29 2999, .bad 31 181, .bad 223 397, .bad 19 9319,
     .bad 31 2881, .ok 31 5793, .bad 11 751, .bad 7 3709, .bad 17 5483, .bad 193 487,
     .bad 53 1847, .bad 113 887, .bad 7 14653, .ok 11 76310, .ok 43 71323, .bad 7 15433,
     .bad 29 3779, .bad 19 5809, .bad 229 499, .bad 17 7043, .ok 11 22064, .bad 59 2069,
     .ok 14 44168, .bad 167 773, .ok 6 109532, .bad 7 19333, .ok 43 25366, .bad 31 4441,
     .bad 19 7369, .bad 41 3491, .ok 28 26005, .ok 11 107510, .ok 18 41510, .bad 7 21673,
     .bad 19 8149, .bad 43 3637, .bad 11 14501, .ok 18 45410, .ok 3 109464, .bad 7 24013,
     .bad 47 3593, .bad 313 547, .bad 17 10163, .bad 41 4271, .ok 3 118824, .bad 23 7817,
     .bad 53 3407])
  decide +kernel

private theorem block5_2_3_5_17_from_19 :
    (search [2, 3, 5, 17] 1 (table.drop 7)).All Good := by
  apply certify (w :=
    [.bad 11 881, .ok 6 153432, .bad 7 23533, .bad 13 3727, .bad 7 4153, .bad 191 761,
     .ok 37 42464, .ok 30 18765, .bad 7 13843, .bad 53 1097, .bad 13 13417, .bad 83 467,
     .bad 43 4507, .bad 11 961, .ok 117 73000, .bad 7 33223, .bad 227 683, .ok 37 5744,
     .ok 48 20820, .bad 89 659, .bad 13 2707, .bad 251 701, .bad 193 547, .bad 29 809,
     .bad 41 2861, .ok 35 18133, .bad 7 4309, .bad 7 6703, .ok 42 36908, .bad 11 8531,
     .bad 13 14437, .bad 7 2113, .ok 3 49304, .ok 12 18500, .bad 11 12101, .ok 21 11290,
     .bad 13 11377, .ok 2 44373, .bad 67 883, .ok 33 75328, .bad 7 16903, .bad 97 163,
     .bad 7 11293, .ok 127 34113, .bad 19 7489, .bad 103 307, .bad 37 4273, .bad 13 7297,
     .ok 7 18076, .bad 7 27103, .ok 29 52366, .bad 113 167, .ok 43 41733, .ok 29 37119,
     .ok 7 121315, .bad 11 3431, .ok 10 169841, .bad 19 5959, .bad 7 10783, .ok 33 118972,
     .bad 11 1901, .ok 24 74081, .ok 35 34089, .bad 13 3217, .bad 7 17923, .ok 31 27012,
     .ext 409 [221, 56], .bad 7 3133, .bad 47 2333, .bad 11 5981, .bad 23 1907, .ok 31 84922,
     .ok 41 27855, .bad 7 25063, .ok 14 15424, .ok 18 33310, .bad 7 10273, .bad 191 251,
     .ok 2 71913, .ok 39 4956, .ok 14 9668, .ok 11 24584, .bad 83 977, .bad 7 7723,
     .bad 157 1033, .bad 13 8317, .ok 29 8330, .bad 7 21493, .ok 11 16424, .bad 11 5471,
     .bad 37 3253, .bad 53 587, .bad 11 14141, .bad 7 13333, .bad 43 1447, .bad 107 1163,
     .ok 11 6224, .ok 2 85428, .bad 23 4457, .bad 7 9763, .bad 103 1327, .bad 7 739,
     .ok 31 77124, .ok 39 37178, .bad 241 601, .bad 31 1201, .bad 61 1831, .bad 19 3919,
     .ok 13 22924, .bad 43 937, .ok 56 36749, .bad 61 1321, .bad 7 3289, .ok 12 17650,
     .bad 29 151, .bad 31 2731, .ok 7 96762, .bad 19 2389, .bad 7 397, .bad 23 3947, .bad 61 811,
     .ok 2 74208, .bad 163 607, .ok 13 19825, .bad 13 11887, .bad 71 1451, .bad 131 401,
     .bad 7 22513, .bad 11 9551, .bad 11 41, .bad 31 5281, .ok 2 54573, .bad 23 2417,
     .bad 11 15161, .bad 7 2269, .bad 7 8233, .bad 79 1459, .bad 7 9253, .bad 281 461,
     .bad 71 941, .bad 47 2843, .bad 107 653, .bad 7 19963, .ok 33 30108, .bad 29 4889,
     .ok 11 48369, .bad 19 421, .bad 11 7001, .bad 7 22003, .ok 54 7468, .ok 2 80073,
     .bad 59 1409, .bad 53 1607, .bad 11 8021, .ok 2 45648, .ok 7 39569, .bad 29 3359,
     .bad 257 383, .bad 7 14353, .bad 13 7807, .bad 7 15373, .ok 12 47400, .ok 15 108068,
     .ok 44 108872, .ok 3 79224, .bad 7 17413, .bad 19 6469, .bad 13 9847, .ok 3 87384,
     .bad 113 1187, .ok 83 86034, .bad 41 3371, .bad 13 10867, .bad 7 20473, .bad 11 13121,
     .bad 23 6497, .bad 29 5399, .ok 14 124637, .ok 21 15224])
  decide +kernel

private theorem block5_2_3_5_19_from_23 :
    (search [2, 3, 5, 19] 1 (table.drop 8)).All Good := by
  apply certify (w :=
    [.bad 7 1873, .ok 37 35470, .bad 37 1063, .bad 7 28093, .ok 48 100832, .bad 13 2017,
     .ok 18 36435, .bad 11 7151, .ext 229 [63, 51], .ok 17 101813, .bad 7 14983, .bad 61 271,
     .ok 15 77156, .bad 101 491, .bad 7 21253, .bad 7 4723, .bad 23 7187, .ok 40 47151,
     .bad 11 6011, .ok 61 75937, .bad 41 431, .bad 53 1667, .bad 7 7573, .bad 109 1459,
     .bad 59 599, .bad 7 25243, .bad 97 1093, .bad 13 5437, .bad 11 12851, .bad 7 3013,
     .bad 17 6203, .bad 13 4867, .ok 11 11515, .ok 17 37235, .bad 29 2909, .bad 7 24103,
     .ok 2 11688, .bad 7 16693, .ok 15 65452, .bad 43 1087, .ok 6 116857, .ok 84 25680,
     .bad 127 193, .bad 11 11141, .bad 23 139, .bad 7 7003, .bad 199 739, .ok 39 20150,
     .bad 73 367, .bad 29 4619, .bad 179 449, .bad 11 4871, .bad 7 22963, .bad 101 1061,
     .ok 2 15108, .ok 39 112359, .ok 3 60424, .bad 23 2627, .bad 7 17263, .bad 13 199,
     .ok 3 112104, .bad 7 2059, .ok 2 33633, .bad 17 7913, .bad 11 3161, .ok 22 80626,
     .bad 197 353, .bad 23 6047, .bad 181 211, .ok 10 103124, .bad 17 4493, .bad 7 21823,
     .ok 3 26984, .bad 317 383, .bad 7 11563, .ok 21 61690, .ok 2 20808, .bad 7 17833,
     .ok 33 50470, .bad 7 919, .bad 11 12281, .bad 113 797, .bad 11 391, .ok 2 70968,
     .ok 2 47313, .bad 97 523, .bad 13 11707, .bad 241 421, .ok 15 51620, .ok 2 55293,
     .ok 22 39275, .bad 13 8857, .ok 7 25169, .bad 29 4049, .bad 7 8713, .bad 223 547,
     .ok 10 55928, .bad 313 397, .bad 41 1571, .bad 7 2629, .bad 11 6581, .bad 7 20683,
     .bad 89 839, .ok 35 38437, .bad 13 6007, .bad 47 3323, .ok 3 52824, .bad 7 12133,
     .bad 17 5063, .ok 2 44748, .bad 7 13273, .ok 33 75032, .bad 31 3181, .ok 15 95244,
     .ok 37 89266, .bad 7 15553, .bad 11 10001, .ok 11 71469, .bad 67 1693, .bad 43 2797,
     .bad 79 1609, .bad 47 2753, .ok 23 107853, .bad 7 18973, .bad 59 2309, .bad 13 10567,
     .bad 173 827, .bad 263 557, .ok 30 144944, .bad 107 1433])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 257 certificates in this subtree in one reduction.
private theorem block5_2_3_5_from_23 :
    (search [2, 3, 5] 2 (table.drop 8)).All Good := by
  apply certify (w :=
    [.ok 53 11380, .bad 7 14293, .bad 173 347, .bad 31 1291, .bad 19 6319, .bad 13 6157,
     .ok 67 62188, .ok 19 14655, .bad 13 8227, .ok 10 57764, .bad 179 239, .ok 30 124093,
     .bad 7 12223, .bad 211 811, .bad 11 211, .bad 107 1193, .bad 191 401, .ok 2 25533,
     .bad 7 21883, .ok 7 58362, .bad 19 1489, .bad 37 3823, .ok 30 82072, .bad 7 8083,
     .ok 7 16173, .ok 6 24732, .bad 7 21193, .bad 13 6847, .ok 26 52520, .ok 22 26995,
     .bad 7 4633, .bad 11 14741, .bad 17 5723, .bad 37 1753, .bad 73 1777, .ok 83 5811,
     .bad 7 2239, .ok 35 8394, .bad 19 7699, .bad 11 3701, .ok 23 116844, .ok 31 5284,
     .bad 7 859, .ok 3 84184, .ok 43 19620, .bad 83 557, .bad 7 19813, .ok 2 46233, .ok 6 40832,
     .bad 11 13361, .bad 13 7537, .bad 17 2963, .bad 137 1103, .ok 66 44331, .bad 19 151,
     .bad 11 901, .ok 3 38184, .bad 7 16363, .bad 7 8773, .bad 263 467, .ok 37 34407,
     .bad 7 19123, .ok 21 26570, .bad 11 12671, .bad 7 10153, .bad 307 463, .bad 17 4343,
     .ok 43 3477, .ok 2 37608, .bad 103 757, .ok 37 75826, .bad 7 12913, .ok 12 39400,
     .ok 3 63944, .ok 2 51408, .bad 31 3361, .bad 127 853, .bad 47 2393, .bad 139 829,
     .bad 7 17053, .bad 29 4259, .bad 13 739, .bad 11 11981, .bad 19 7009, .bad 181 751,
     .bad 61 2251, .bad 41 3551, .bad 7 3853, .ok 12 56200, .ok 19 8536, .bad 17 3173,
     .bad 11 14711, .ok 39 30467, .ok 15 30060, .bad 269 359, .ok 24 29532, .ok 66 103465,
     .ok 3 23784, .bad 113 947, .ok 26 24721, .bad 7 20383, .bad 11 3401, .bad 7 16033,
     .ok 10 67349, .bad 151 991, .bad 103 397, .bad 61 2011, .bad 7 1669, .bad 13 3547,
     .bad 43 3217, .ok 18 25635, .bad 7 7333, .bad 13 7897, .bad 73 727, .bad 7 15163,
     .bad 71 821, .bad 73 1597, .bad 223 277, .bad 11 1021, .bad 7 9073, .bad 37 3433,
     .bad 13 5287, .bad 101 1361, .ok 33 30668, .ok 6 64532, .ok 3 56264, .bad 7 12553,
     .ok 2 44808, .bad 127 733, .bad 11 8621, .bad 17 5783, .ok 2 55248, .bad 11 10361,
     .ok 7 51089, .bad 31 3901, .ok 61 21312, .ok 15 122628, .bad 7 19513, .bad 13 2647,
     .ok 6 86032, .ok 19 21752, .bad 7 2809, .bad 17 2243, .bad 73 1567, .ok 10 68645,
     .bad 43 3547, .bad 7 5713, .ok 10 107984, .bad 11 661, .ok 52 4255, .bad 7 18733,
     .ok 6 72857, .bad 11 4481, .bad 29 5099, .bad 7 14083, .bad 37 1483, .ok 2 54873,
     .ok 12 23650, .bad 83 1367, .ok 7 44515, .bad 7 17803, .bad 7 9433, .bad 41 3221,
     .ok 10 61112, .ok 18 37735, .ok 23 15995, .ok 12 32175, .bad 13 6367, .bad 11 8201,
     .bad 29 3239, .ok 3 63864, .bad 191 521, .bad 17 5963, .bad 7 15013, .bad 7 16873,
     .bad 23 5297, .bad 103 1237, .bad 257 503, .bad 71 641, .ok 2 68268, .bad 7 13003,
     .bad 59 809, .bad 17 8423, .ok 2 47733, .bad 7 7453, .bad 151 691, .ok 11 37449,
     .bad 97 1213, .bad 79 829, .ok 14 46793, .bad 7 9673, .bad 11 12311, .bad 11 6761,
     .bad 53 1487, .ok 12 33775, .ok 13 13504, .bad 13 7087, .bad 7 14113, .ok 6 89732,
     .ok 15 104652, .bad 7 16333, .bad 73 1627, .bad 13 9307, .bad 43 2917, .bad 227 233,
     .bad 13 8137, .bad 13 4447, .bad 11 10511, .bad 7 9313, .bad 241 541, .bad 31 2341,
     .bad 11 6821, .bad 7 11773, .bad 23 3797, .bad 13 6907, .ok 19 76733, .bad 11 9281,
     .ok 3 72984, .ok 3 79544, .ok 3 82824, .ok 13 19504, .ok 2 65808, .ok 6 50532, .bad 7 17323,
     .ok 17 24148, .bad 11 12431, .bad 7 10873, .ok 15 73460, .bad 19 4549, .ok 6 76332,
     .bad 7 13453, .bad 223 457, .ok 3 71384, .bad 29 3959, .ok 2 62568, .bad 7 2659,
     .ok 79 50215, .bad 23 3617, .ok 40 62398, .bad 13 43, .bad 11 9101, .ok 38 18999,
     .bad 7 15913, .bad 37 3163, .bad 67 1873, .ok 2 46908, .bad 23 4217, .ok 10 95888,
     .bad 79 1429, .bad 19 6109, .bad 59 2129, .ok 14 69424, .bad 11 10781, .bad 7 17953,
     .bad 157 823, .ok 12 51100, .bad 17 7643])
  decide +kernel

private theorem block5_2_3_7_11_from_13 :
    (search [2, 3, 7, 11] 1 (table.drop 5)).All Good := by
  apply certify (w :=
    [.ok 5 2408, .ok 22 74552, .ok 65 12262, .ok 26 40452, .bad 37 487, .bad 5 46847,
     .bad 47 4217, .ok 20 107228, .bad 5 10811, .bad 17 9539, .bad 41 293, .ok 18 43395,
     .bad 229 577, .bad 5 16817, .ok 6 30037, .ok 42 105577, .bad 5 961, .bad 19 8851,
     .ok 5 43249, .ok 35 166831, .ok 34 41017, .bad 5 28829, .ok 5 38444, .ok 30 147378,
     .bad 5 1571, .ok 61 120447, .bad 5 17279, .ok 11 49992, .ok 11 21432, .bad 5 32987,
     .ok 7 60596, .bad 23 683, .bad 131 1319, .bad 31 3547, .bad 5 377, .bad 109 1297,
     .bad 89 353, .ext 307 [39, 114], .bad 19 3307, .bad 233 809, .bad 5 25133, .ok 28 4104,
     .ok 14 154884, .bad 223 433, .bad 43 1429, .bad 5 5267, .bad 337 547, .bad 199 397,
     .bad 97 181, .bad 17 7229, .bad 31 1699, .bad 5 31601, .bad 13 2701, .ok 45 39839,
     .bad 5 2809, .ok 29 67832, .ok 13 1648, .bad 179 653, .ok 5 44635, .bad 71 449,
     .bad 5 19127, .bad 53 401, .bad 5 29753, .bad 103 619, .bad 5 8501, .bad 29 4397,
     .ok 26 62148, .bad 17 10001, .ok 3 8936, .bad 293 503, .ok 13 36085, .bad 5 8039,
     .bad 37 3259, .bad 127 211, .bad 19 4231, .ok 37 18867, .bad 43 3739, .bad 5 21437,
     .ok 18 8771, .ok 10 47273, .bad 5 20051, .ok 12 17915, .bad 83 1553, .bad 5 5729,
     .ok 14 79809, .bad 59 971, .ok 26 92569, .bad 5 3419, .ok 12 49870, .ok 11 46632,
     .bad 23 6689, .bad 179 191, .bad 5 20513, .bad 101 677, .ok 10 41036, .bad 19 997,
     .bad 5 26519, .ok 3 37888, .bad 5 7577, .bad 89 1277, .bad 17 4457, .ok 133 142555,
     .ok 3 13248, .bad 59 2357, .bad 107 557, .ok 5 23845, .bad 13 9169, .bad 5 15893,
     .bad 5 4343, .bad 97 1567, .bad 13 5011, .bad 137 317, .bad 5 26057, .ok 29 41960,
     .bad 47 521, .ok 31 40315, .ok 34 18759, .ok 6 122437, .bad 5 19589, .ok 40 14351,
     .bad 5 3271, .ok 29 18828, .bad 107 1019, .ok 7 24164, .bad 59 1433, .bad 5 11273,
     .bad 139 811, .bad 5 6191, .ok 6 77392, .ok 14 57501, .ok 39 15913, .ok 17 9665,
     .ok 14 91392, .bad 5 13121, .bad 13 10093, .bad 29 1163, .bad 13 7783, .ok 32 23219,
     .bad 5 26981, .bad 17 2147, .bad 5 21899, .ok 14 67797, .bad 31 1237, .bad 17 6767,
     .bad 271 283, .bad 13 3163, .bad 5 24671, .ok 18 50274, .bad 5 8963, .ok 17 94918,
     .bad 47 1907, .ok 10 14009, .ok 44 66856, .bad 5 3733, .bad 23 2069, .bad 13 7321,
     .bad 5 9887, .ok 37 58824, .ok 3 33576, .bad 23 4379, .bad 17 3071, .bad 193 541,
     .bad 5 2347, .bad 239 491, .bad 29 2087, .bad 5 24209, .bad 5 12659, .bad 277 457,
     .bad 149 431, .ok 6 107037, .bad 23 2993, .bad 37 3721, .ok 3 46512, .bad 5 14507,
     .ok 20 64031, .bad 5 15431, .bad 257 311, .ok 13 12736, .bad 17 4919, .bad 79 1117,
     .bad 13 6859, .bad 5 18203, .ok 2 45972, .bad 71 1373, .bad 269 383, .bad 5 839,
     .bad 241 439, .ok 20 91520, .ok 35 18964, .bad 23 4841, .ok 12 48330, .bad 5 23747,
     .ok 39 71697, .bad 19 6541, .bad 13 9631, .bad 5 5119, .bad 197 659, .bad 17 7691,
     .ok 6 112812])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 324 certificates in this subtree in one reduction.
private theorem block5_2_3_7_from_13 :
    (search [2, 3, 7] 2 (table.drop 5)).All Good := by
  apply certify (w :=
    [.ok 3 6192, .bad 5 31559, .bad 67 1801, .bad 5 2599, .ok 14 25872, .bad 139 601,
     .bad 5 3713, .bad 29 4481, .bad 11 5063, .ok 37 22615, .bad 107 347, .bad 5 22277,
     .ok 60 58228, .ok 33 22535, .bad 5 83, .bad 157 859, .bad 101 719, .ok 3 20752,
     .bad 73 1279, .ok 2 10377, .bad 311 467, .bad 5 12449, .bad 17 2441, .ok 11 56597,
     .bad 149 557, .bad 5 33197, .bad 19 661, .bad 17 5171, .bad 5 1507, .ok 5 67819,
     .ok 29 16485, .bad 151 499, .bad 191 263, .ok 71 4316, .bad 5 20093, .bad 5 3167,
     .bad 271 409, .bad 67 709, .bad 31 4597, .bad 11 2879, .bad 5 19001, .ok 5 25340,
     .bad 19 6667, .ok 28 7887, .bad 109 1087, .bad 17 2987, .bad 97 349, .bad 41 2477,
     .bad 5 13541, .ok 29 84076, .bad 89 227, .bad 5 28283, .ok 6 50512, .bad 5 8081,
     .bad 47 2579, .ok 23 56238, .bad 61 367, .bad 239 281, .ok 6 37317, .bad 17 7901,
     .bad 5 17909, .bad 53 443, .bad 5 14087, .ok 18 28714, .ok 19 44504, .ok 11 76849,
     .bad 11 2333, .bad 167 461, .bad 5 2053, .bad 23 4463, .bad 43 673, .bad 5 17363,
     .bad 31 1867, .bad 11 10523, .bad 5 6443, .ok 20 62838, .bad 19 3391, .ok 5 51548,
     .bad 19 1753, .bad 163 613, .bad 29 2297, .bad 5 5329, .ok 7 31364, .bad 11 907,
     .bad 5 14633, .ok 14 36012, .bad 19 6121, .bad 23 3371, .bad 23 1733, .bad 5 4783,
     .bad 11 7247, .bad 5 8627, .ok 33 90223, .ok 37 11695, .ok 29 17219, .bad 233 389,
     .bad 5 9719, .bad 17 5717, .ok 3 35312, .bad 5 4237, .ok 19 5824, .bad 53 2081, .ok 6 46872,
     .bad 137 821, .bad 37 1579, .bad 5 23369, .bad 5 11903, .bad 37 3217, .bad 11 5609,
     .ok 18 34295, .bad 17 4079, .ok 14 66432, .bad 19 3937, .bad 5 15179, .bad 5 16271,
     .bad 29 2843, .bad 11 7793, .bad 61 1459, .ok 5 54715, .bad 59 1601, .bad 5 19547,
     .bad 37 2671, .ok 5 41720, .ok 42 102912, .ok 29 51956, .bad 5 21731, .bad 23 5009,
     .bad 11 11069, .bad 41 3023, .bad 5 25007, .ok 11 9878, .bad 11 8633, .ok 2 20352,
     .bad 5 24419, .bad 43 631, .bad 23 3539, .bad 5 10853, .ok 26 20897, .bad 11 1493,
     .bad 5 22991, .bad 19 2593, .bad 5 6569, .ok 15 52566, .bad 13 5053, .bad 79 1663,
     .ok 5 8288, .ok 7 53252, .ok 6 34517, .bad 283 439, .bad 5 3313, .bad 5 4427, .ok 28 30858,
     .ok 2 22137, .bad 5 26561, .bad 29 3053, .bad 29 911, .bad 5 15851, .ok 5 21140,
     .ok 5 63409, .bad 5 1171, .bad 31 2833, .ok 11 15979, .bad 19 6163, .ok 28 14283,
     .ok 13 42524, .bad 5 12281, .bad 127 967, .bad 37 907, .bad 5 4027, .bad 41 1637,
     .bad 13 2911, .bad 107 1061, .bad 5 15137, .bad 103 409, .bad 13 6481, .bad 5 8711,
     .bad 11 7919, .bad 11 4349, .bad 241 397, .bad 5 10139, .bad 53 1913, .bad 47 1109,
     .bad 5 20849, .bad 13 4339, .bad 37 3049, .ok 33 35950, .bad 11 5777, .ok 2 34632,
     .bad 5 14423, .bad 251 293, .bad 19 4021, .bad 223 349, .ok 3 53792, .ok 3 60456,
     .bad 5 18707, .bad 23 4253, .bad 61 1627, .bad 191 557, .bad 5 21563, .bad 13 8623,
     .bad 5 3671, .bad 13 9883, .bad 17 3239, .ok 2 18357, .bad 5 881, .ok 35 56671, .ok 5 13891,
     .ok 5 27776, .bad 5 9257, .ok 47 17773, .bad 11 2249, .bad 5 14843, .ok 26 1929,
     .ok 23 55953, .ok 11 18801, .bad 283 313, .ok 15 31510, .bad 5 23621, .ok 3 21816,
     .bad 5 19631, .ok 6 54537, .bad 5 6863, .bad 113 911, .bad 11 6239, .ok 31 25439,
     .bad 11 10229, .ok 24 34405, .bad 5 8459, .ok 11 7701, .bad 197 239, .bad 5 18833,
     .ok 3 32456, .bad 13 7489, .bad 127 421, .bad 61 1753, .ok 2 28332, .bad 47 2411,
     .bad 5 11651, .bad 23 2741, .bad 5 13247, .ok 56 52055, .bad 11 7037, .ok 3 53736,
     .bad 5 16439, .bad 103 829, .bad 13 6691, .bad 5 3607, .ok 11 73718, .bad 107 977,
     .bad 17 6431, .ok 13 93871, .bad 5 5603, .bad 229 367, .bad 43 1303, .bad 11 10187,
     .ok 3 19968, .ok 7 77012, .bad 101 593, .bad 5 23957, .bad 31 1153, .ok 20 91163,
     .bad 5 14297, .ok 7 33956, .bad 113 701, .ok 55 38573, .ok 24 38101, .ok 3 30272,
     .bad 5 18161, .ok 44 15171, .ok 50 34865, .bad 5 11399, .bad 11 487, .bad 59 1097,
     .bad 107 641, .bad 97 727, .bad 5 15263, .bad 11 7289, .bad 5 3439, .ok 37 88675,
     .bad 43 2269, .bad 29 3431, .bad 13 7951, .bad 5 21059, .bad 61 619, .bad 5 4531,
     .bad 13 5809, .bad 11 4097, .bad 173 521, .ok 35 8596, .ok 13 53793, .bad 5 419,
     .bad 31 109, .bad 19 3013, .bad 5 12911, .bad 11 6533, .bad 191 389, .bad 79 1033,
     .bad 17 5087, .bad 5 17783, .ok 28 44703, .bad 5 20219, .bad 5 1927, .bad 11 8759,
     .bad 11 4853, .bad 5 21353, .ok 3 37328, .bad 5 12239, .bad 151 457, .ok 15 56349,
     .ok 6 66192, .bad 5 17447, .bad 13 547, .bad 17 5591, .bad 5 12743, .bad 19 3517,
     .ok 15 53577, .bad 23 3581, .bad 277 331, .bad 5 18959, .ok 14 68772, .bad 5 16187,
     .bad 11 8297, .bad 29 2927, .bad 13 7363])
  decide +kernel

private theorem block5_2_3_from_11 :
    (search [2, 3] 3 (table.drop 4)).All Good := by
  apply certify (w :=
    [.bad 29 503, .ok 6 36472, .ok 18 17846, .ok 32 30116, .bad 5 11669, .ok 43 27180,
     .bad 7 2329, .ok 14 38441, .bad 5 6521, .ok 15 52182, .bad 61 1069, .bad 5 3947,
     .bad 73 811, .bad 29 1361, .bad 193 409, .bad 149 167, .bad 17 4391, .bad 5 9953,
     .ok 7 28444, .bad 67 397, .bad 5 15959, .ok 50 18137, .bad 7 15199, .bad 53 599,
     .ok 7 68035, .ok 26 61077, .bad 127 277, .bad 7 10051, .bad 5 7379, .bad 113 653,
     .bad 7 823, .bad 59 1367, .bad 5 1819, .bad 103 883, .bad 23 2201, .bad 7 7477, .ok 6 47912,
     .ok 24 43175, .bad 5 12527, .ok 5 40675, .bad 5 14243, .bad 7 10909, .ok 20 70763,
     .bad 19 4561, .bad 5 707, .ok 5 36728, .ok 11 85032, .bad 5 19391, .ok 47 2315,
     .bad 5 12791, .bad 7 6091, .bad 269 317, .bad 131 197, .ok 2 38712, .ok 24 23680,
     .bad 5 4129, .bad 13 2503, .bad 5 19523, .bad 59 1103, .bad 7 4969, .bad 5 13913,
     .bad 5 8303, .bad 79 1051, .bad 179 257, .bad 5 18401, .ok 11 43872, .bad 5 10547,
     .ok 3 39648, .bad 7 193, .ok 67 13347, .bad 5 3007, .bad 29 2747, .bad 7 11701,
     .bad 137 647, .ok 23 27612, .bad 7 12361, .bad 5 11537, .bad 41 887, .ok 24 33360,
     .bad 5 311, .bad 7 11107, .ok 3 30936, .bad 71 1307, .bad 5 10283, .ok 28 32767,
     .bad 17 3467, .ok 13 56251, .bad 241 307, .bad 5 15299, .bad 13 6463, .bad 7 6289,
     .bad 5 17609, .ok 11 42792, .ok 6 46812, .bad 109 571, .bad 5 2611, .ok 11 64872,
     .bad 5 16091, .bad 5 11867, .bad 7 10117, .bad 5 3139, .bad 13 487, .ok 5 45427,
     .bad 149 563, .bad 5 5039, .ok 5 45355, .bad 41 1229, .bad 179 563, .bad 7 4357,
     .bad 5 18299, .bad 181 337, .bad 5 7691, .bad 7 10987, .bad 11 3737, .bad 19 4327,
     .bad 7 7009, .ok 29 20651, .bad 19 3001, .ok 12 25980, .bad 11 6389, .bad 5 15647,
     .bad 47 1721, .bad 89 383, .bad 7 9739, .ok 10 4308, .bad 43 1999, .ok 20 29883,
     .bad 5 10967, .ok 3 40512, .ok 17 11263, .bad 5 13931, .bad 7 229, .ok 17 36742,
     .bad 5 11123, .bad 41 1619, .bad 5 14711, .bad 11 7013, .ok 3 46752, .bad 5 1783,
     .bad 7 1147, .bad 73 823, .ok 12 29890, .bad 181 439, .bad 5 13607, .ok 7 51955,
     .ok 12 31695])
  decide +kernel

private theorem block5_2_from_5 :
    (search [2] 4 (table.drop 2)).All Good := by
  apply certify (w :=
    [.bad 3 3337, .bad 3 14459, .bad 149 739, .bad 3 23357, .ok 2 25028, .ok 15 5354,
     .bad 3 24469, .bad 353 397, .bad 3 33367, .bad 3 1483, .ok 24 58416, .bad 73 1097,
     .bad 3 53387, .bad 13 1007, .bad 3 5333, .ok 11 83312, .bad 3 21817, .bad 3 2909,
     .bad 3 61087, .bad 223 587, .ok 12 30556, .bad 3 34907, .bad 3 4877, .bad 23 6997,
     .bad 3 3793, .bad 13 5627, .bad 29 1009, .bad 3 48767, .bad 3 19507, .ok 3 39017,
     .bad 89 199, .bad 151 821, .bad 3 9839, .bad 3 11807, .ok 2 88553, .ok 21 43875,
     .bad 3 47227, .bad 137 163, .bad 67 2333, .bad 3 37217, .bad 3 14887, .bad 179 499,
     .bad 3 7957, .bad 41 71, .ok 46 34295, .bad 3 10609, .bad 3 9497, .bad 167 853,
     .bad 19 2999, .bad 3 37987, .bad 131 241, .bad 3 21047, .bad 37 3413, .bad 3 3679,
     .ok 2 33113, .bad 3 44147, .ok 21 22425, .bad 3 24127, .bad 19 401, .bad 37 1103,
     .bad 3 3023, .bad 181 251, .bad 3 30287, .bad 3 5219, .ok 8 35236, .bad 3 17197,
     .bad 13 7937, .bad 23 2377, .bad 3 12149, .bad 3 18737, .bad 17 389, .bad 3 751,
     .ok 2 60833, .bad 79 809, .bad 3 42607, .ok 11 62312, .bad 3 15229, .bad 3 8299,
     .bad 83 937, .bad 3 26437, .bad 47 1753, .bad 3 27977, .ok 2 43508, .bad 3 32597,
     .bad 19 5309, .ok 2 52748, .bad 3 35677, .bad 31 3701, .bad 3 12919, .bad 3 40297,
     .bad 3 41837, .ok 33 39000, .bad 13 10247, .bad 3 191, .bad 3 36097, .ok 14 71840,
     .ok 2 15473, .bad 3 17189, .bad 3 20627, .bad 11 11251, .ok 10 15572, .bad 127 953,
     .bad 3 28817, .bad 3 11527, .bad 23 3007, .bad 3 5123, .bad 3 6977, .bad 3 16279,
     .ok 18 5832, .bad 41 1021, .bad 3 27907, .bad 3 8797, .bad 23 5737, .bad 47 1123,
     .bad 3 11729, .ok 2 14108, .bad 3 47017, .bad 3 6269, .bad 19 5939, .bad 11 3061,
     .bad 3 22447, .ok 3 44897, .bad 3 12437, .bad 71 1051, .bad 109 359, .bad 3 26087,
     .bad 3 14257, .bad 113 757, .bad 3 5359, .ok 2 48233, .bad 3 17897, .bad 167 643,
     .ok 11 10104, .bad 3 37007, .bad 19 3209, .bad 3 13549, .bad 3 2393, .ok 2 64613,
     .ok 7 56948, .bad 29 2479, .bad 3 25177, .bad 3 8999, .bad 103 857, .bad 3 30637,
     .bad 11 8521, .bad 3 10819, .ok 11 72150, .bad 3 34277, .ok 2 57788, .bad 3 39737,
     .bad 3 41557, .ok 22 28770, .bad 3 7537, .ok 6 18848, .bad 11 4111, .bad 3 10049,
     .bad 101 271, .bad 3 45617, .bad 3 18247, .ok 15 29210, .ok 21 21385, .bad 3 7669,
     .bad 3 4099, .bad 89 829, .bad 3 14677, .bad 107 823, .bad 97 503, .bad 3 32527,
     .bad 3 17057, .bad 29 3529, .ok 10 50348, .bad 3 1381, .bad 59 1069, .bad 61 1151,
     .bad 3 24197, .bad 3 2953, .bad 11 7681, .bad 3 28957, .bad 3 31337, .bad 43 2297,
     .bad 13 8147, .bad 3 1133, .bad 193 317, .bad 3 40787, .bad 3 12857, .ok 23 3377,
     .ok 7 35348, .bad 3 27487, .ok 19 46640, .bad 3 32807, .bad 3 6059, .bad 191 571,
     .ok 14 53120, .bad 3 12709, .bad 3 20837, .bad 3 23497, .bad 3 8719, .ok 2 40568,
     .bad 11 8101, .bad 3 31477, .bad 79 1229, .ok 6 7788, .bad 3 31127, .bad 3 16637,
     .bad 173 577, .bad 3 6619, .bad 11 6001, .bad 3 23077, .bad 31 2441, .ok 2 42668,
     .bad 3 20977, .bad 3 25037, .ok 13 32025, .bad 3 3233, .bad 17 4723, .bad 7 3473,
     .bad 3 40517, .bad 3 16207, .ok 15 25946, .bad 3 3019, .bad 7 1109, .bad 3 36227,
     .bad 31 1061, .bad 3 7309, .bad 113 367, .bad 3 27647, .bad 3 14777, .bad 3 5879,
     .ok 38 20096, .bad 3 20497, .ok 2 33608, .ok 6 5928, .bad 3 23687, .bad 3 59, .bad 3 18077,
     .bad 29 1999, .bad 53 907, .bad 3 13997, .bad 11 4621, .bad 3 11345, .ok 7 32612])
  decide +kernel

private theorem block5_from_3 :
    (search [] 5 (table.drop 1)).All Good := by
  apply certify (w :=
    [.bad 2 1877, .bad 2 48799, .bad 2 82583, .bad 2 52553, .bad 2 18769, .bad 2 22523,
     .bad 2 112613, .bad 2 4223, .bad 2 4909, .bad 2 68723, .bad 2 767, .bad 2 29453,
     .bad 2 44179, .bad 2 10973, .bad 2 9601, .bad 2 54863, .bad 2 16459, .bad 2 13283,
     .bad 2 66413, .bad 2 4981, .bad 2 4187, .bad 2 50243, .bad 2 17903, .bad 2 13427,
     .bad 2 2671, .bad 2 64103, .bad 2 11839, .bad 2 71033, .bad 2 24833, .bad 2 37249,
     .bad 2 27143, .bad 2 1913, .bad 2 34073, .bad 2 8807, .bad 2 38693, .bad 2 41003,
     .bad 2 21079, .bad 2 45623, .bad 2 47933, .bad 2 25699, .bad 2 28009, .bad 2 7291,
     .bad 2 59483, .bad 2 61793, .bad 2 15737, .bad 2 32629, .bad 2 11603, .bad 2 40609,
     .bad 2 58013, .bad 2 4351, .bad 2 1621, .bad 2 32419, .bad 2 38903, .bad 2 7849,
     .bad 2 9811, .bad 2 47093, .bad 2 19793, .bad 2 29689, .bad 2 10579, .bad 2 63473,
     .bad 2 25253, .bad 2 27983, .bad 2 7337, .bad 2 16039, .bad 2 36173, .bad 2 10067,
     .bad 2 41633, .bad 2 1429, .bad 2 24229, .bad 2 49823, .bad 2 26959, .bad 2 7081,
     .bad 2 60743, .bad 2 8479, .bad 2 50873, .bad 2 1283, .bad 2 61583, .bad 2 25883,
     .bad 2 6917, .bad 2 33023, .bad 2 36593, .bad 2 19189, .bad 2 10487, .bad 2 47303,
     .bad 2 26329, .bad 2 54443, .bad 2 29899, .bad 2 22943, .bad 2 113, .bad 2 30923,
     .bad 2 9227, .bad 2 20449, .bad 2 42893, .bad 2 46883, .bad 2 13217, .bad 2 17509,
     .bad 2 37433, .bad 2 22339, .bad 2 12377, .bad 2 51923, .bad 2 23599, .bad 2 18233,
     .bad 2 27349, .bad 2 10189, .bad 2 61133, .bad 2 6167, .bad 2 31103, .bad 2 1039,
     .bad 2 39683, .bad 2 3331, .bad 2 16129, .bad 2 31493, .bad 2 12763])
  decide +kernel

private theorem count5 : (search [] 5 (table.drop 0)).All Good := by
  refine join (p := 2) rfl (by decide +kernel) ?_ ?_
  · refine join (p := 3) rfl (by decide +kernel) ?_ ?_
    · refine join (p := 5) rfl (by decide +kernel) ?_ ?_
      · refine join (p := 7) rfl (by decide +kernel) ?_ ?_
        · exact block5_2_3_5_7_from_11
        · refine join (p := 11) rfl (by decide +kernel) ?_ ?_
          · exact block5_2_3_5_11_from_13
          · refine join (p := 13) rfl (by decide +kernel) ?_ ?_
            · exact block5_2_3_5_13_from_17
            · refine join (p := 17) rfl (by decide +kernel) ?_ ?_
              · exact block5_2_3_5_17_from_19
              · refine join (p := 19) rfl (by decide +kernel) ?_ ?_
                · exact block5_2_3_5_19_from_23
                · exact block5_2_3_5_from_23
      · refine join (p := 7) rfl (by decide +kernel) ?_ ?_
        · refine join (p := 11) rfl (by decide +kernel) ?_ ?_
          · exact block5_2_3_7_11_from_13
          · exact block5_2_3_7_from_13
        · exact block5_2_3_from_11
    · exact block5_2_from_5
  · exact block5_from_3

-- 6 distinct prime factors
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 784 certificates in this subtree in one reduction.
private theorem block6_2_3_5_7_11_from_13 :
    (search [2, 3, 5, 7, 11] 1 (table.drop 5)).All Good := by
  apply certify (w :=
    [.bad 59 509, .ok 11 354912, .ok 28 153396, .bad 17 213743, .bad 31 6781, .bad 1433 1907,
     .ok 108 2162547, .bad 23 63977, .ok 14 139440, .ok 15 1821836, .bad 19 86929, .ok 12 437950,
     .bad 41 18311, .ok 35 3646536, .bad 23 3917, .bad 167 7013, .bad 443 2237, .bad 199 3169,
     .ok 2 225228, .bad 61 51691, .ok 28 1045716, .ok 7 231668, .ok 7 3011588, .ok 2 1486488,
     .bad 47 40253, .bad 37 36523, .bad 29 27959, .bad 107 22733, .bad 17 3533, .bad 23 33947,
     .ok 72 541447, .ok 18 256942, .bad 487 6043, .ok 40 142683, .bad 47 70283, .bad 17 123653,
     .ok 24 688212, .ok 23 7857, .bad 461 5081, .bad 41 48341, .ok 18 1191209, .bad 163 5527,
     .ok 18 510529, .bad 263 14387, .ok 6 2252257, .ok 37 219175, .ok 127 114573, .bad 101 15461,
     .bad 61 21661, .ok 41 451224, .ok 59 285090, .bad 31 96871, .bad 89 4049, .bad 311 8111,
     .bad 59 30539, .bad 17 63593, .bad 997 3253, .bad 37 6493, .bad 17 183713, .bad 1259 2099,
     .bad 29 57989, .ok 31 736251, .bad 71 10151, .bad 541 6661, .bad 23 94007, .bad 47 10223,
     .bad 19 177019, .ok 23 940093, .bad 53 27197, .ok 87 187861, .bad 229 12589, .ok 68 310967,
     .bad 173 227, .bad 37 18043, .bad 251 1721, .bad 29 9479, .bad 41 73751, .ok 6 1603532,
     .bad 23 8537, .bad 73 29587, .bad 13 105727, .bad 67 14653, .ok 42 115048, .bad 19 105409,
     .bad 229 5659, .ok 3 549784, .bad 47 12533, .bad 439 6709, .bad 13 27187, .bad 761 3251,
     .bad 79 22369, .bad 829 1279, .bad 71 631, .ok 34 76265, .bad 1069 1249, .bad 13 66457,
     .bad 137 4013, .bad 71 5531, .bad 19 144679, .bad 701 2801, .ok 70 232325, .ok 50 984942,
     .ok 43 498681, .ok 6 981757, .bad 53 13337, .bad 37 1549, .ok 95 105918, .bad 409 6529,
     .ok 37 93436, .bad 23 47807, .bad 167 4703, .ok 157 342332, .bad 479 4919, .bad 29 1681,
     .ok 122 28448, .ok 13 1014992, .bad 31 50671, .bad 547 1723, .bad 89 31769, .bad 101 6221,
     .ok 131 383838, .bad 13 144997, .bad 19 3481, .ok 38 66177, .ok 39 19171, .bad 13 64147,
     .bad 317 1523, .bad 79 3889, .bad 29 74159, .ok 2 109728, .ok 19 2286920, .bad 727 2113,
     .bad 269 4079, .ok 3 87784, .bad 31 80701, .ok 76 705204, .bad 619 1489, .ok 22 628448,
     .bad 101 3911, .bad 137 20183, .bad 13 151927, .bad 113 10487, .bad 41 2141, .ok 18 1019242,
     .bad 127 7603, .bad 743 827, .bad 43 10207, .ok 2 1536153, .ok 22 2094773, .bad 13 20257,
     .ok 46 1196526, .bad 23 80147, .bad 17 77453, .ok 24 362117, .ok 38 2307729,
     .ext 419 [141, 284], .bad 53 36437, .bad 307 4003, .bad 29 30269, .ok 47 11253,
     .bad 37 71173, .ok 34 232393, .ok 29 96890, .bad 109 22549, .bad 67 26203, .ok 86 159315,
     .bad 107 6563, .bad 1091 1931, .bad 13 108037, .bad 17 165233, .bad 13 4087, .bad 197 6203,
     .bad 53 11027, .bad 41 9071, .ok 26 300415, .bad 421 631, .ok 7 1593908, .bad 101 13151,
     .bad 19 8389, .ok 11 1593912, .ok 2 557868, .ok 83 691414, .ok 10 430364, .bad 587 4073,
     .bad 13 110347, .ok 54 9893, .bad 241 10141, .bad 19 61519, .bad 13 57217, .bad 17 31253,
     .ok 18 737935, .ok 40 151461, .ok 14 2072085, .bad 89 17909, .ok 56 461149,
     .ext 461 [343, 441], .bad 17 8089, .ok 17 875100, .ok 111 536198, .bad 43 14827,
     .ok 29 1780801, .bad 31 13711, .bad 13 163477, .ok 47 461261, .ok 41 393981, .bad 41 62201,
     .ok 71 1364989, .bad 31 2161, .bad 167 11633, .bad 43 17137, .bad 283 1657, .bad 17 1159,
     .ok 2 1172328, .bad 13 128827, .ok 11 182712, .bad 59 37469, .bad 97 14503, .bad 191 5261,
     .bad 181 3331, .bad 53 34127, .ok 18 37235, .bad 17 86693, .bad 151 6211, .ok 31 151299,
     .bad 113 3557, .bad 199 10099, .bad 23 52427, .ok 17 189166, .bad 601 3121, .bad 1033 1297,
     .bad 13 61837, .ok 83 348754, .bad 131 4091, .bad 19 84619, .ok 76 493687, .bad 31 69151,
     .bad 19 3769, .bad 17 130583, .ok 31 762332, .ok 73 75607, .ok 13 137725, .bad 83 30197,
     .bad 23 77837, .ok 19 113088, .bad 223 10597, .ok 35 1460880, .bad 13 82627, .ok 19 407066,
     .ok 3 1288984, .bad 13 11017, .ok 18 437635, .bad 17 3469, .bad 761 941, .ok 2 214833,
     .ok 6 1790257, .ok 61 1162257, .bad 97 2953, .bad 13 154237, .bad 19 75379, .ok 34 682436,
     .bad 733 3517, .ok 57 110613, .bad 269 6389, .bad 29 39509, .bad 37 61933, .bad 127 673,
     .bad 23 40877, .bad 19 31489, .ok 3 284904, .bad 227 9413, .bad 17 15083, .bad 13 138067,
     .ok 112 789947, .ok 12 320525, .bad 61 37831, .bad 199 859, .ok 6 1566957, .bad 53 22577,
     .bad 31 27571, .ok 24 235067, .ok 29 1114087, .bad 29 11789, .ok 34 774292, .bad 17 100553,
     .ok 26 591742, .bad 13 52597, .ok 94 1418533, .ok 71 1232766, .bad 53 1787, .bad 17 61283,
     .bad 113 5867, .bad 13 36427, .bad 769 3079, .ok 163 64659, .bad 953 2087, .ok 31 504133,
     .ok 89 67131, .ok 73 122029, .bad 29 71849, .ok 2 662973, .bad 109 8689, .bad 23 24707,
     .bad 13 131137, .bad 19 19939, .bad 569 3329, .bad 67 16963, .bad 61 12421, .ok 46 1531878,
     .ext 1231 [905, 562], .bad 17 5843, .bad 331 3301, .bad 109 6379, .bad 31 16021,
     .ok 54 93866, .ok 10 1877348, .ok 37 765147, .bad 13 68767, .bad 257 773, .bad 13 168097,
     .ok 24 637392, .bad 19 52279, .ok 18 562889, .bad 17 105173, .bad 83 4787, .ok 39 101916,
     .bad 179 6659, .ok 102 39055, .ok 17 420709, .ok 13 611275, .ok 42 106028, .bad 13 91867,
     .bad 457 1663, .bad 29 18719, .bad 37 8803, .bad 397 5743, .ok 3 1085704, .bad 89 10979,
     .bad 17 12773, .bad 523 4567, .bad 19 79999, .bad 311 3491, .bad 337 1933, .bad 109 17929,
     .ext 659 [239, 130], .bad 41 52961, .ok 83 392505, .ok 31 280212, .bad 23 75527,
     .bad 191 641, .bad 29 46439, .ok 2 428508, .bad 503 1217, .bad 311 1181, .ok 73 553524,
     .ok 6 918232, .ok 22 233753, .bad 31 55291, .bad 13 94177, .bad 97 7573, .ok 6 1836457,
     .bad 79 6199, .ok 13 565075, .bad 73 13417, .bad 19 103099, .bad 73 1867, .bad 31 48361,
     .bad 13 73387, .ok 12 283950, .bad 23 17777, .ok 123 831160, .ok 26 1085105, .ok 29 244412,
     .ok 10 1717265, .bad 397 3433, .bad 19 43039, .ok 71 284169, .bad 151 10831, .bad 199 5479,
     .bad 17 128273, .bad 29 4859, .bad 199 7789, .bad 757 1303, .ok 30 681096, .bad 19 1171,
     .ok 10 1902296, .bad 571 2221, .bad 31 9091, .ok 62 1813711, .ok 40 669363, .bad 17 49733,
     .bad 13 43357, .bad 107 15803, .ok 94 443811, .bad 431 5231, .bad 37 4183, .bad 109 15619,
     .ok 3 722264, .bad 13 4579, .ok 3 309544, .bad 23 100937, .bad 59 23609, .ok 23 174981,
     .bad 61 35521, .bad 29 53369, .ok 24 425642, .bad 233 2657, .bad 31 59911, .bad 17 72833,
     .ok 11 149112, .bad 311 5801, .bad 73 15727, .ok 28 380766, .bad 17 28943, .bad 19 77689,
     .bad 331 991, .bad 139 16519, .bad 673 2437, .bad 13 75697, .bad 41 16001, .bad 113 17417,
     .bad 23 57047, .ok 7 144548, .bad 13 142687, .bad 37 31903, .bad 863 977, .bad 521 971,
     .ok 11 1379712, .ok 24 154602, .bad 53 31817, .bad 29 34889, .bad 23 29327, .bad 17 119033,
     .bad 47 28703, .bad 41 4451, .ok 24 1421926, .bad 17 75143, .ok 10 821216, .ok 12 228125,
     .bad 31 52981, .bad 179 2039, .bad 13 140377, .bad 37 29593, .bad 19 38419, .ok 43 763955,
     .ok 23 380872, .bad 109 1759, .bad 23 91697, .ok 24 950686, .bad 97 9883, .bad 59 9749,
     .bad 409 4219, .bad 13 2269, .ok 23 1000354, .bad 277 4153, .bad 17 45113, .ok 29 740504,
     .bad 83 2477, .bad 101 22391, .bad 181 7951, .bad 149 6899, .bad 61 10111, .bad 599 3089,
     .bad 37 11113, .bad 23 89387, .bad 43 28687, .ok 41 581711, .bad 13 126517, .ok 6 186732,
     .bad 787 1993, .bad 17 65903, .bad 67 10033, .bad 29 69539, .ok 22 427793, .ok 14 2080665,
     .bad 13 103417, .ok 106 228404, .bad 41 43721, .bad 13 17947, .ok 12 680500, .bad 313 3727,
     .ok 83 438594, .bad 359 5849, .bad 19 24559, .ok 10 1259885, .ok 19 49137, .bad 17 109793,
     .bad 229 1039, .bad 59 28229, .ok 11 1081512, .bad 13 54907, .bad 17 125963, .bad 29 16409,
     .bad 31 46051, .bad 53 17957, .ok 23 1075881, .bad 19 13009, .bad 43 40237, .bad 617 2003,
     .bad 157 4723, .bad 683 3257, .ok 72 405157, .ok 52 313768, .ok 41 844037, .ok 38 572432,
     .ok 3 167864, .ok 17 1036800, .bad 23 54737, .ok 59 128088, .bad 13 38737, .ok 30 1460413,
     .ok 53 494132, .bad 443 4547, .ok 29 126044, .bad 17 107483, .ok 30 1261676, .bad 31 25261,
     .ok 52 110488, .bad 47 709, .bad 13 80317, .ok 34 429966, .bad 13 22567, .bad 53 38747,
     .bad 157 9343, .bad 839 1049, .ok 40 278742, .ok 40 836145, .ok 17 690300, .bad 23 13157,
     .bad 557 3803, .bad 17 89003, .ok 15 847324, .ok 65 502864, .bad 29 62609, .ok 26 325914,
     .ok 3 210984, .bad 13 170407, .ok 39 1176659, .bad 19 49969, .ok 51 285495, .bad 449 4229,
     .bad 37 34213, .ok 2 160548, .bad 179 8969, .bad 17 56663, .bad 19 33799, .ok 40 915147,
     .bad 13 98797, .bad 491 701, .ok 54 1306702, .ok 35 1003104, .bad 17 40493, .bad 13 158857,
     .bad 71 19391, .ok 68 312972, .bad 61 28591, .bad 23 45497, .bad 47 14843, .ok 23 91017,
     .bad 17 82073, .bad 67 5413, .ok 28 841941, .bad 227 4793, .ok 2 362673, .bad 53 41057,
     .bad 109 13309, .ok 43 245226, .bad 29 64919, .bad 41 27551, .bad 37 20353, .ok 38 673829,
     .ok 18 235767, .bad 31 62221, .bad 233 4967, .bad 89 8669, .ok 69 44796, .bad 167 2393,
     .bad 577 3463, .bad 17 70523, .bad 853 937, .ok 29 661486, .bad 13 31807, .ok 91 1408684,
     .bad 47 26393, .bad 67 12343, .bad 73 22657, .bad 293 1427, .bad 19 5791, .bad 13 96487,
     .bad 43 19447, .ok 43 38937, .bad 359 1229, .bad 653 2027, .bad 347 2543, .bad 13 135757,
     .bad 397 1123, .bad 379 3529, .ok 10 802505, .bad 19 93859, .bad 107 4253, .bad 23 59357,
     .ok 24 417172, .ok 17 1499072, .ok 13 247539, .ok 26 265232, .ok 37 546696, .ok 41 269128,
     .bad 601 811, .bad 61 23971, .ok 14 905205, .bad 23 84767, .bad 23 22397, .ok 7 1324628,
     .bad 929 1109, .bad 149 13829, .bad 163 3217, .ok 22 1501628, .bad 71 14771, .ok 31 1894530,
     .ok 3 352664, .ok 35 1541664, .ok 2 528993, .ok 83 2065057, .bad 43 12517, .bad 13 124207,
     .ok 66 1060217, .ok 87 791966, .ok 10 496892, .bad 367 4513, .bad 13 84937, .bad 71 7841,
     .bad 17 5779, .ok 50 423150, .bad 569 1019, .bad 19 91549, .bad 17 68213, .bad 13 45667,
     .bad 883 2017, .ok 61 545070, .ok 2 303768, .bad 73 24967, .bad 317 3833, .bad 23 27017,
     .bad 37 50383, .ok 2 621393, .ok 17 405083, .bad 593 3167, .ok 53 614252, .bad 31 20641,
     .bad 103 18637, .bad 29 44129, .bad 17 38183, .bad 317 6143, .ok 22 1239233, .bad 13 50287,
     .bad 263 7457, .ok 14 1214085, .bad 29 23339, .bad 163 12457, .bad 263 5147, .bad 211 3361,
     .bad 43 49477, .bad 23 61667, .ok 38 170188, .bad 13 165787, .bad 37 38833, .ok 19 570833,
     .bad 67 21583, .ok 15 683468, .bad 13 112657, .ok 35 742800, .bad 59 25919, .bad 179 4349,
     .bad 167 9323, .ok 11 728712, .bad 41 39101, .bad 17 47423, .bad 227 7103, .ok 6 679532,
     .bad 17 95933, .bad 53 15647, .bad 1201 1381, .bad 59 14369, .bad 19 89239, .bad 19 45349,
     .bad 631 2731, .ok 10 787952, .ok 6 1459157, .bad 17 52043, .bad 1097 1613, .bad 61 14731,
     .ok 2 898593, .bad 439 2089, .ok 42 1790513, .bad 31 29881, .ok 17 762861, .bad 29 32579,
     .bad 313 6037, .bad 103 9397, .ok 37 1674226, .bad 83 11717, .bad 13 11509, .ok 52 785053,
     .bad 73 27277, .ok 7 857348, .bad 31 64531, .bad 13 78007, .bad 43 47167, .bad 47 21773,
     .bad 19 107719, .bad 19 54589, .bad 59 35159, .ok 11 959712, .bad 419 5039, .ok 15 993932,
     .ok 68 1221583, .bad 31 34501, .bad 127 16843, .bad 29 37199, .ok 10 995852, .bad 19 59209,
     .bad 13 87247, .bad 23 2179, .ok 2 580968, .ok 3 783864, .bad 271 4441, .ok 46 1024331,
     .bad 479 2609, .bad 193 6547, .bad 151 8521, .bad 19 68449, .bad 13 101107, .bad 41 32171,
     .bad 43 30997, .bad 17 79763, .ok 38 973339, .ok 26 478996, .bad 19 73069, .bad 79 17749,
     .ok 6 1180032, .ok 14 1323480, .bad 337 4243, .bad 47 31013, .bad 29 51059, .bad 73 20347,
     .bad 13 114967, .bad 41 36791, .bad 37 41143, .bad 1031 1481, .bad 13 9199, .bad 19 82309,
     .bad 23 68597, .ok 59 892855, .ok 12 674725, .bad 173 9467, .bad 349 4759, .ok 28 779736,
     .bad 37 45763, .bad 113 15107, .bad 149 11519, .bad 13 133447, .bad 17 102863,
     .ok 7 1506788, .bad 283 6277, .bad 31 57601, .bad 487 3733, .ok 12 767125, .bad 71 26321,
     .ok 48 195195, .bad 23 82457, .ok 47 202295, .bad 67 28513, .bad 13 147307, .bad 59 32849,
     .ok 28 914871, .bad 257 7703, .bad 17 116723, .ok 50 1156298, .bad 61 33211, .bad 13 156547,
     .ok 13 784525, .bad 131 15641, .bad 13 161167, .bad 823 2557, .bad 83 25577])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 534 certificates in this subtree in one reduction.
private theorem block6_2_3_5_7_13_from_17 :
    (search [2, 3, 5, 7, 13] 1 (table.drop 6)).All Good := by
  apply certify (w :=
    [.ok 26 44652, .ok 28 366336, .bad 89 6779, .ok 70 320300, .bad 19 119689, .ok 10 208856,
     .ok 24 1150606, .ok 19 793875, .bad 37 3763, .bad 83 28517, .ok 3 1206664, .bad 11 88601,
     .bad 193 3607, .ok 12 174050, .ok 33 316465, .ok 37 474172, .ok 18 56742, .ok 46 514592,
     .bad 29 41609, .bad 541 1201, .bad 11 42191, .bad 61 38041, .bad 23 12107, .bad 523 3727,
     .bad 19 73279, .bad 59 14159, .bad 11 227831, .ok 61 133966, .bad 23 104927, .bad 557 2333,
     .bad 631 1471, .bad 103 5407, .bad 223 12487, .ok 41 1059548, .ok 46 24260, .bad 53 49037,
     .bad 37 50173, .bad 113 9857, .bad 67 11083, .bad 599 3719, .bad 11 135011, .ok 7 44468,
     .ok 28 457596, .bad 11 61301, .bad 191 1901, .bad 41 61991, .bad 167 1553, .bad 11 165041,
     .bad 43 30157, .bad 61 2551, .bad 67 30193, .bad 89 12239, .ok 88 397955, .bad 23 20297,
     .bad 17 137303, .bad 103 13597, .bad 11 9431, .bad 1103 1787, .ok 14 1252305, .ok 24 332857,
     .bad 197 2633, .bad 83 31247, .bad 139 2239, .ok 56 1050424, .bad 107 14543, .bad 683 1367,
     .ok 74 14093, .ok 110 1446812, .bad 17 85433, .ok 51 101757, .bad 79 7879, .ok 59 1804081,
     .bad 29 14309, .ok 73 1250638, .bad 11 113171, .ext 911 [763, 36], .ok 67 1820937,
     .bad 23 72167, .ok 53 22563, .bad 19 76009, .ok 7 699668, .bad 419 1049, .bad 11 28541,
     .ok 95 2058947, .bad 97 16183, .bad 113 1667, .bad 191 12821, .bad 59 22349, .bad 17 3259,
     .ok 39 550660, .bad 11 14011, .bad 31 4051, .bad 229 7129, .ok 102 456869, .ok 6 523257,
     .bad 67 5623, .bad 43 43807, .bad 109 10369, .bad 19 13219, .bad 41 42881, .ok 34 110840,
     .bad 211 3571, .bad 37 61093, .ok 38 13257, .ok 59 2426521, .bad 47 32063, .bad 11 91331,
     .bad 17 118193, .bad 41 1931, .bad 11 208721, .bad 19 2851, .bad 11 50381, .ok 18 241927,
     .ok 23 430295, .bad 109 2179, .ok 31 160925, .ok 3 791704, .ok 43 33184, .bad 337 6343,
     .ok 24 72597, .bad 37 55633, .bad 67 16543, .bad 619 1279, .bad 43 11047, .bad 227 10463,
     .bad 11 129551, .ok 41 108176, .ok 55 161274, .bad 419 3779, .ok 38 625065, .bad 31 20431,
     .bad 1021 1861, .bad 17 74513, .ok 6 70532, .bad 907 1213, .bad 23 25757, .bad 367 1153,
     .bad 11 192341, .bad 11 23081, .bad 17 104543, .bad 79 16069, .ok 28 353661, .bad 59 38729,
     .bad 193 877, .bad 443 4967, .bad 11 107711, .bad 37 22873, .ok 70 500597, .bad 29 52529,
     .bad 17 19913, .ok 23 824246, .ext 1301 [853, 432], .ok 67 894367, .ok 61 333032,
     .ok 92 1920826, .ok 83 783166, .bad 83 1217, .bad 17 77243, .ok 33 107165, .ok 42 493068,
     .bad 19 15949, .bad 347 6113, .bad 11 137741, .ok 15 848500, .ok 2 101013, .bad 43 32887,
     .bad 73 13837, .bad 331 1831, .bad 31 58651, .bad 11 36731, .bad 47 42983, .ok 23 632434,
     .ok 41 335099, .ok 57 1332681, .bad 173 647, .bad 11 132281, .bad 131 5981, .bad 67 8353,
     .bad 29 11579, .ok 3 1119304, .bad 53 19007, .bad 11 20351, .bad 223 7027, .bad 103 10867,
     .ok 2 335793, .bad 19 5581, .bad 463 967, .bad 1381 1621, .ok 33 814070, .bad 17 52673,
     .bad 163 10987, .bad 89 1319, .ok 3 1017384, .bad 19 43249, .ok 3 391304, .bad 47 7493,
     .bad 29 60719, .bad 31 34081, .ok 6 195657, .ok 17 1063433, .bad 17 69053, .bad 11 5821,
     .bad 101 20921, .ok 38 284246, .bad 23 61247, .ok 57 428428, .bad 647 2903, .ok 30 124064,
     .ok 87 1418872, .ok 10 808364, .ok 7 549908, .bad 17 22643, .ok 18 1817744, .bad 11 104981,
     .bad 29 8849, .ok 70 1770749, .bad 23 55787, .bad 19 40519, .bad 59 8699, .ok 19 81057,
     .ok 43 549091, .bad 691 2971, .bad 257 563, .ok 2 940488, .ok 6 844032, .ok 26 695652,
     .bad 11 39461, .bad 19 114229, .bad 71 18341, .ok 17 204286, .bad 11 16741, .ok 10 1302221,
     .bad 857 1013, .bad 449 1289, .ok 44 591958, .bad 23 50327, .ok 56 117983, .bad 41 51071,
     .bad 17 66323, .bad 113 7127, .ok 11 307509, .bad 139 10429, .bad 61 5281, .ok 19 339114,
     .bad 179 5399, .bad 11 58571, .ok 47 740284, .bad 19 67819, .bad 241 691, .ok 3 777144,
     .bad 109 7639, .ok 7 428228, .bad 17 88163, .bad 71 4691, .bad 11 151391, .ok 38 552217,
     .bad 19 35059, .bad 29 68909, .bad 89 14969, .bad 101 1811, .ok 34 37692, .bad 11 83141,
     .bad 31 571, .bad 41 40151, .bad 359 1019, .bad 139 13159, .ok 10 987725, .bad 29 25229,
     .bad 757 1933, .bad 11 17621, .ok 39 1322060, .bad 23 42137, .ok 35 564912, .bad 233 7487,
     .bad 107 3623, .ok 43 586041, .ok 2 581493, .bad 97 7993, .bad 743 2087, .bad 17 11723,
     .bad 11 126821, .bad 59 16889, .bad 547 1093, .ok 42 1750948, .ok 23 311956, .bad 991 2011,
     .ok 86 403301, .ok 17 281368, .bad 197 8093, .bad 23 9377, .bad 331 4561, .bad 983 1097,
     .ok 26 622152, .ok 6 1617532, .bad 17 25373, .ok 34 342569, .bad 41 21041, .bad 11 156851,
     .bad 347 653, .bad 53 29927, .bad 19 59629, .bad 107 6353, .bad 113 18047, .ok 14 420825,
     .bad 17 79973, .bad 23 39407, .ok 29 500090, .ok 15 226788, .bad 79 21529, .bad 11 110441,
     .ok 33 309268, .ok 42 474413, .ok 26 1401777, .bad 31 31351, .bad 179 10859, .ok 22 180575,
     .ok 46 201532, .ok 26 1273152, .bad 11 72221, .bad 23 23027, .ok 78 1568569, .bad 149 7109,
     .bad 103 2677, .bad 467 4133, .bad 47 29333, .bad 43 19237, .ok 34 146009, .bad 37 44713,
     .ok 119 380117, .ok 6 234332, .ok 29 135776, .bad 17 82703, .bad 23 36677, .bad 19 29599,
     .bad 83 20327, .bad 11 102251, .bad 17 17183, .bad 769 2659, .bad 83 17597, .ok 73 696336,
     .bad 11 53111, .bad 479 3659, .bad 431 2711, .bad 337 883, .bad 61 24391, .bad 499 1789,
     .ok 14 552645, .bad 11 162311, .ext 1091 [1062, 1009], .ok 29 85130, .ok 23 737717,
     .bad 19 48709, .bad 17 36293, .ok 6 1542457, .bad 83 14867, .ok 30 335184, .bad 31 55921,
     .bad 97 10723, .ok 56 334384, .bad 863 1607, .bad 43 8317, .ok 112 654703, .bad 859 1249,
     .bad 167 4283, .ok 53 728809, .bad 11 281, .bad 17 110003, .bad 47 23873, .ok 26 719277,
     .bad 19 78739, .bad 31 12241, .bad 409 4639, .ok 76 973717, .ok 2 379473, .ok 143 403496,
     .bad 19 21409, .bad 17 71783, .ok 67 752896, .bad 167 9743, .bad 73 5647, .bad 19 65089,
     .bad 11 74951, .bad 31 53191, .bad 53 8087, .bad 29 44339, .ok 29 768572, .ok 41 460013,
     .bad 479 929, .bad 11 121361, .bad 29 30689, .ok 44 121405, .bad 163 2797, .bad 349 3919,
     .bad 263 3467, .bad 17 107273, .bad 233 2027, .ok 15 1322428, .bad 11 85871, .bad 151 12511,
     .bad 61 8011, .bad 149 9839, .bad 19 51439, .bad 283 6907, .bad 11 44921, .bad 241 6151,
     .bad 17 58133, .bad 1291 1531, .bad 523 997, .bad 31 50461, .ok 10 938585, .bad 41 12851,
     .ok 103 1197116, .bad 79 13339, .ok 50 96856, .bad 487 3313, .ok 30 1039797, .bad 37 14683,
     .bad 263 6197, .bad 41 26501, .ok 17 372743, .ok 37 280268, .bad 53 21737, .bad 47 12953,
     .ok 28 847986, .bad 337 3613, .ok 7 531188, .bad 19 97849, .ok 2 619713, .ok 2 312588,
     .bad 11 170501, .bad 37 33793, .bad 137 4643, .bad 281 6791, .bad 491 2591, .bad 29 22499,
     .bad 37 52903, .bad 11 118631, .ok 77 290592, .bad 23 85817, .ok 11 478506, .ok 3 456824,
     .ok 18 837522, .ok 11 382708, .bad 787 1783, .bad 19 37789, .bad 401 3581, .bad 11 66761,
     .ok 59 298786, .bad 601 1231, .bad 31 47731, .bad 17 44483, .ok 42 1476453, .ok 82 364937,
     .bad 23 66707, .ok 7 662228, .bad 11 140471, .ok 48 83370, .bad 19 84199, .bad 79 10609,
     .ok 2 838113, .bad 17 49943, .ok 43 947798, .bad 11 77681, .ok 2 854493, .bad 47 18413,
     .bad 17 5989, .bad 313 2887, .bad 19 95119, .ok 38 266357, .bad 29 63449, .bad 37 25603,
     .bad 379 4999, .ok 33 577470, .bad 11 173231, .ok 74 351691, .bad 191 10091, .ok 12 408375,
     .ok 18 1197882, .ok 7 858788, .ok 23 929767, .bad 11 8551, .bad 127 8233, .bad 43 24697,
     .bad 461 2351, .bad 11 99521, .ok 26 1073652, .bad 457 2503, .bad 37 31063, .ok 24 833471,
     .bad 283 4177, .bad 41 29231, .bad 73 16567, .bad 31 39541, .ok 2 623808, .ok 40 912475,
     .bad 107 11813, .bad 11 115901, .ok 30 1264112, .bad 211 6301, .bad 19 70549,
     .ok 39 1327380, .ok 15 1281660, .bad 937 1483, .bad 41 34691, .bad 109 13099, .bad 151 9781,
     .ok 6 1244432, .ok 2 760308, .ok 3 1024664, .bad 37 41983, .ok 33 1086491, .bad 11 143201,
     .bad 29 55259, .ok 12 674550, .bad 11 148661, .bad 59 27809, .bad 67 24733, .bad 311 5381,
     .bad 17 99083, .bad 71 23801, .bad 23 74897, .bad 193 9067, .bad 11 159581, .bad 43 41077,
     .bad 1129 1579, .ok 15 1679148, .bad 449 4019, .bad 101 18191, .bad 23 80357, .ok 3 1243064,
     .bad 271 6961, .bad 83 23057, .bad 11 175961, .bad 17 115463])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 293 certificates in this subtree in one reduction.
private theorem block6_2_3_5_7_17_from_19 :
    (search [2, 3, 5, 7, 17] 1 (table.drop 7)).All Good := by
  apply certify (w :=
    [.bad 29 2339, .bad 11 10651, .bad 71 16241, .ok 2 237408, .ok 14 314940, .ok 2 1187028,
     .ok 3 1130504, .bad 59 3449, .ok 24 1008996, .bad 23 44237, .bad 43 14197, .ok 15 1709332,
     .ok 38 132129, .ok 56 1111984, .ok 10 854669, .bad 13 52177, .ok 10 366293, .bad 11 184991,
     .bad 67 18223, .bad 37 7333, .bad 73 26017, .bad 373 3637, .ok 89 247021, .bad 11 49331,
     .bad 571 2851, .bad 53 20477, .bad 269 8069, .bad 157 523, .bad 59 32009, .ok 24 988766,
     .bad 31 18541, .ok 7 351908, .ok 29 1911211, .bad 313 787, .bad 29 59459, .bad 61 331,
     .bad 11 67181, .bad 149 14879, .bad 97 1693, .bad 997 1153, .ok 46 803297, .bad 13 37897,
     .bad 83 17807, .bad 53 6197, .bad 11 149291, .bad 19 51859, .bad 173 3797, .ok 19 103737,
     .ok 29 860769, .bad 19 5449, .bad 11 160001, .bad 13 55747, .bad 53 9767, .ok 7 266228,
     .bad 197 7883, .bad 37 25183, .ok 2 103533, .bad 61 23761, .ok 24 474537, .bad 11 56471,
     .ok 72 905960, .bad 59 7019, .bad 13 159277, .ok 33 865921, .bad 41 20201, .bad 827 2003,
     .bad 11 10061, .ok 31 1820732, .ok 2 387348, .ok 65 459772, .ok 29 34375, .bad 71 23381,
     .bad 937 1063, .bad 389 569, .bad 97 15973, .bad 107 10343, .bad 457 1453, .bad 43 46327,
     .bad 19 23299, .bad 11 120731, .bad 83 10667, .bad 139 12739, .bad 31 4261, .bad 47 19673,
     .bad 11 60041, .bad 223 1777, .bad 179 11069, .bad 13 91447, .bad 67 3943, .bad 281 6581,
     .ok 11 120093, .bad 29 27329, .bad 283 1867, .ext 1259 [219, 960], .ok 87 388766,
     .bad 197 743, .ok 51 1004552, .ok 53 704287, .bad 337 1303, .bad 271 4861, .bad 83 3527,
     .bad 53 27617, .ok 2 439113, .bad 13 45037, .bad 23 76367, .bad 11 106451, .ok 7 131588,
     .bad 349 3079, .ok 7 657908, .ok 2 230268, .bad 167 8273, .bad 11 27911, .ok 54 142193,
     .bad 79 11659, .ok 23 427182, .bad 53 34757, .bad 857 1433, .bad 13 12907, .ok 48 122395,
     .ok 19 132485, .bad 11 45761, .bad 23 65657, .bad 73 4597, .bad 59 28439, .bad 199 5059,
     .ok 173 178632, .bad 179 7499, .bad 11 17201, .bad 19 69709, .bad 397 2383, .ok 28 263571,
     .ok 15 1589380, .bad 29 13049, .bad 173 10937, .ok 40 539289, .bad 47 16103, .bad 13 116437,
     .ok 6 175532, .ok 2 737208, .bad 11 95741, .bad 13 3739, .bad 97 19543, .bad 47 8963,
     .bad 23 2389, .ok 41 349379, .bad 43 39187, .ok 15 203268, .bad 11 138581, .ok 26 376936,
     .ok 24 462786, .ok 33 184808, .bad 487 2683, .bad 821 1061, .ok 78 111755, .bad 19 12589,
     .bad 23 72797, .bad 37 32323, .bad 617 1163, .bad 229 2089, .ok 47 366466, .bad 13 73597,
     .bad 71 26951, .bad 47 5393, .bad 83 21377, .bad 41 30911, .ok 65 222339, .ok 2 253473,
     .ok 59 1314667, .bad 11 92171, .bad 13 20047, .ok 13 1543627, .ok 22 296170, .bad 19 41149,
     .bad 233 2237, .bad 11 142151, .ext 1021 [90, 833], .bad 139 2029, .bad 883 1597,
     .bad 281 3011, .ok 2 282033, .ok 95 783842, .bad 31 36391, .bad 199 1489, .ok 15 1382796,
     .ok 10 800048, .ok 102 586913, .ok 30 1718629, .ok 53 581492, .ok 77 284797, .bad 953 1667,
     .ok 15 889660, .ok 2 317733, .bad 367 3463, .bad 11 31481, .bad 19 91129, .bad 137 7583,
     .ok 10 623333, .bad 193 7177, .bad 23 15677, .ok 7 927188, .ok 23 31377, .bad 947 1523,
     .ok 13 56584, .bad 29 38039, .ok 40 349365, .ok 62 782929, .ok 6 318332, .ok 2 572988,
     .bad 43 17767, .bad 19 80419, .bad 41 9491, .ok 75 217988, .bad 11 70751, .bad 89 17489,
     .bad 37 10903, .bad 11 110021, .ok 10 726149, .ok 155 1134909, .bad 131 3461, .ok 62 724024,
     .bad 31 29251, .ok 7 400868, .bad 659 2129, .bad 11 85031, .bad 383 1277, .bad 13 112867,
     .ok 44 689217, .ok 3 330824, .bad 107 13913, .ok 14 921585, .bad 211 2521, .bad 19 83989,
     .bad 37 28753, .bad 13 41467, .ok 2 808608, .bad 727 1483, .ok 2 280248, .bad 19 58999,
     .bad 11 52901, .ok 24 533442, .bad 73 8167, .bad 223 5347, .bad 563 1097, .bad 13 7309,
     .bad 79 8089, .bad 257 4973, .bad 19 34009, .bad 103 12547, .bad 41 16631, .bad 313 4357,
     .bad 23 29957, .bad 43 32047, .bad 179 3929, .bad 11 127871, .bad 113 6287, .bad 13 109297,
     .bad 467 1613, .bad 941 1601, .bad 31 25681, .ok 37 284769, .bad 11 74321, .ok 65 691108,
     .bad 23 37097, .bad 433 1987, .bad 11 81461, .bad 19 48289, .bad 127 7393, .ok 11 523828,
     .bad 419 2309, .bad 101 9791, .bad 13 77167, .bad 773 1307, .bad 59 17729, .bad 13 84307,
     .ok 28 515511, .bad 73 15307, .bad 11 102881, .bad 23 51377, .bad 79 15229, .bad 31 39961,
     .bad 503 2477, .bad 47 26813, .bad 13 98587, .bad 29 45179, .ok 2 665808, .bad 233 5807,
     .bad 11 124301, .bad 131 10601, .bad 709 1999, .ok 35 1390704, .bad 19 76849, .ok 53 620964,
     .ok 2 751488])
  decide +kernel

private theorem block6_2_3_5_7_19_from_23 :
    (search [2, 3, 5, 7, 19] 1 (table.drop 8)).All Good := by
  apply certify (w :=
    [.ok 2 45888, .bad 701 3011, .ok 23 1667844, .bad 61 10531, .bad 127 3613, .bad 31 8881,
     .bad 17 113363, .bad 11 125141, .bad 47 17573, .bad 29 6329, .bad 983 1307, .bad 277 3313,
     .ok 38 536169, .ok 14 1533885, .bad 11 33371, .ok 89 1237438, .bad 97 11353, .bad 73 10057,
     .bad 43 34147, .bad 251 461, .bad 239 3389, .bad 41 14111, .ok 35 337248, .ok 11 315584,
     .bad 13 80107, .bad 17 13613, .ok 24 742497, .bad 11 105191, .ok 2 347133, .ok 39 379806,
     .bad 31 44791, .bad 23 40247, .bad 59 31379, .bad 37 3343, .bad 139 6229, .bad 131 4721,
     .ok 12 154625, .bad 1181 1571, .bad 11 101201, .ok 30 239165, .bad 1229 1409, .ok 18 755902,
     .bad 23 32267, .ok 41 458600, .ok 43 207152, .bad 13 76117, .bad 127 15583, .bad 11 13421,
     .bad 293 3527, .ok 38 718764, .bad 73 6067, .ok 51 208470, .bad 503 587, .bad 23 64187,
     .bad 13 68137, .bad 179 3299, .ext 11 [5, 3, 7, 9, 4, 0], .bad 17 69473, .bad 17 9623,
     .bad 13 88087, .ok 28 379791, .ok 52 198248, .bad 127 11593, .bad 97 3373, .bad 31 52771,
     .bad 11 89231, .bad 367 1783, .bad 1097 1193, .ok 12 71500, .bad 11 109181, .ok 15 800676,
     .ok 13 237572, .ok 26 178195, .ok 47 58454, .bad 13 131977, .bad 397 2593, .bad 67 10243,
     .bad 61 22501, .ok 48 113348, .bad 509 2579, .bad 11 85241, .ok 7 482228, .bad 29 58199,
     .bad 23 709, .bad 97 19333, .bad 43 26167, .ok 13 461626, .ok 13 692432, .bad 13 16267,
     .ok 2 740148, .bad 547 1933, .bad 271 2341, .bad 577 733, .bad 83 15287, .ok 17 348321,
     .bad 389 4349, .bad 11 21401, .ok 15 1538028, .bad 443 2657, .bad 17 41543, .bad 13 36217,
     .ok 46 1320390, .ok 23 491314, .ok 75 45508, .ok 42 1663208, .ok 17 1002212, .bad 13 56167,
     .ok 106 436372, .ok 24 669347, .ok 11 796561, .bad 43 6217, .bad 853 1567, .bad 227 3533,
     .ok 2 267333, .bad 101 15881, .bad 11 97211, .bad 23 12317, .bad 557 2543, .bad 11 77261,
     .bad 37 15313, .bad 433 2617, .ok 34 42868, .bad 13 112027, .bad 53 16487, .ok 42 568713,
     .ok 47 594982, .bad 13 24247, .bad 47 33533, .ok 7 810548, .bad 11 57311, .ok 22 57333,
     .ok 12 138000, .bad 29 34259, .bad 53 12497, .ok 33 802870, .ok 24 251561, .ok 58 165368,
     .ok 11 581101, .bad 11 129131, .ok 35 376008, .ok 10 1044992, .bad 17 45533, .ok 23 1211596,
     .ok 7 345428, .bad 163 7417, .bad 11 6661, .bad 11 37361, .bad 41 30071, .ok 55 508164,
     .ok 10 384248, .ok 3 853864, .bad 883 967, .bad 17 25583, .bad 37 35263, .bad 71 12251,
     .bad 47 9593, .bad 13 104047, .ok 10 811577, .ok 17 208671, .bad 47 21563, .bad 13 40207,
     .bad 17 61493, .ok 6 455532, .bad 13 6469, .ok 63 176130, .bad 23 48227, .ok 93 453967,
     .ok 2 594513, .bad 643 937, .ok 2 602493, .bad 13 48187, .bad 79 15859, .bad 23 28277,
     .bad 13 100057, .bad 613 1087, .bad 11 121151, .ok 31 578968, .bad 59 23399, .bad 37 19303,
     .bad 661 2161, .bad 337 2143, .bad 11 69281, .bad 31 24841, .ok 48 278434, .ok 66 204584,
     .bad 17 49523, .bad 311 2861, .bad 41 22091, .bad 941 971, .ok 26 679401, .bad 43 22177,
     .bad 233 4127, .ok 39 898813, .bad 11 93221, .bad 653 1607, .ok 7 919988, .ok 2 540648,
     .ok 19 1047080, .ok 3 747464, .bad 61 18511, .bad 491 2381, .bad 29 42239, .bad 211 5881,
     .bad 13 96067, .bad 31 40801, .bad 1049 1259, .bad 193 6967])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 328 certificates in this subtree in one reduction.
private theorem block6_2_3_5_7_from_23 :
    (search [2, 3, 5, 7] 2 (table.drop 8)).All Good := by
  apply certify (w :=
    [.ok 60 67761, .ok 12 408550, .bad 67 10453, .bad 11 38201, .bad 19 66349, .bad 457 613,
     .bad 11 178271, .ok 19 663509, .bad 53 15857, .ok 11 152815, .bad 17 98873, .bad 13 86197,
     .ok 10 134768, .bad 857 1223, .bad 59 12689, .bad 17 26423, .bad 67 20113, .bad 347 863,
     .bad 13 115177, .bad 11 81671, .bad 47 12743, .ok 59 791852, .bad 71 16871, .bad 13 13747,
     .ok 35 1215264, .bad 19 47029, .bad 541 991, .bad 53 30347, .ok 18 218442, .ok 44 609283,
     .bad 127 8443, .ok 22 292457, .bad 11 129971, .ok 6 165032, .ok 15 1293812, .ok 12 412575,
     .ok 35 577152, .ok 17 163101, .bad 17 69893, .bad 11 72011, .bad 29 54629, .bad 11 18881,
     .ok 44 429585, .bad 409 2539, .ok 6 519232, .ok 11 37773, .bad 13 95857, .bad 37 22453,
     .ext 1289 [1277, 611], .ok 11 165110, .bad 11 144461, .bad 181 6271, .bad 13 52387,
     .ok 14 421605, .bad 41 33221, .ok 17 587573, .bad 281 911, .bad 47 27233, .bad 41 18731,
     .bad 71 7211, .bad 11 139631, .bad 17 60233, .bad 17 16763, .ok 15 1329876, .bad 71 12041,
     .bad 41 13901, .bad 809 1409, .bad 37 7963, .bad 31 47521, .bad 29 1051, .bad 79 7459,
     .ok 43 411155, .bad 29 11159, .bad 79 12289, .bad 283 2287, .bad 349 3709, .bad 19 18049,
     .bad 577 1783, .bad 11 62351, .bad 13 105517, .bad 101 3491, .bad 11 96161, .ok 29 413411,
     .bad 73 5227, .bad 739 1549, .ok 2 381573, .bad 503 797, .bad 353 3407, .bad 19 2221,
     .bad 13 33067, .bad 661 1951, .bad 17 50573, .bad 257 1823, .bad 61 15361, .ok 13 75064,
     .ok 17 344368, .ok 13 420967, .bad 13 76537, .ok 28 239976, .bad 59 17519, .bad 11 4351,
     .bad 43 24487, .ok 6 454832, .ok 14 1013625, .bad 17 36083, .ok 2 613413, .bad 11 57521,
     .bad 619 1069, .bad 509 1319, .ok 15 671708, .ok 13 280525, .bad 269 2819, .bad 293 2687,
     .bad 13 62047, .ok 14 775920, .bad 223 3877, .bad 31 28201, .ok 19 728333, .bad 13 71707,
     .bad 11 86501, .bad 881 1091, .bad 379 2689, .bad 19 56689, .bad 53 20687, .bad 17 65063,
     .ok 13 952267, .bad 179 6449, .bad 11 105821, .ok 11 102988, .bad 971 1361, .ok 51 592334,
     .bad 13 43567, .ok 18 230762, .bad 59 19199, .bad 11 6241, .ok 119 1231221, .bad 23 9797,
     .bad 89 12659, .bad 71 9521, .bad 19 23719, .ok 54 876338, .bad 109 8269, .bad 13 19207,
     .ok 22 510752, .bad 17 44063, .bad 563 887, .bad 43 23227, .bad 307 853, .ok 17 231079,
     .bad 23 34157, .ok 2 261873, .bad 467 2243, .bad 11 26021, .ok 2 429348, .ok 50 103093,
     .bad 19 60259, .ok 57 113310, .ok 44 638249, .bad 13 49657, .bad 11 117371, .ok 12 149725,
     .bad 41 26291, .ok 2 359313, .ok 2 185748, .ok 3 742984, .ok 24 340557, .bad 13 31387,
     .bad 47 17363, .ok 6 360332, .ok 62 516141, .bad 31 14341, .bad 11 80831, .bad 37 13003,
     .bad 13 74017, .bad 23 21977, .bad 31 32611, .bad 17 31883, .bad 443 2447, .bad 487 1213,
     .bad 193 3187, .ok 15 585468, .bad 373 1747, .bad 347 1913, .bad 11 62561, .bad 59 13109,
     .bad 19 41989, .bad 739 1129, .bad 401 2111, .bad 787 1153, .ok 6 766332, .bad 11 86921,
     .bad 227 4373, .ok 17 837572, .bad 79 3049, .bad 487 2473, .ok 15 674452, .bad 13 37057,
     .bad 17 85013, .ok 85 158776, .bad 89 2999, .bad 17 78503, .ok 18 756264, .ok 62 525273,
     .bad 137 7793, .bad 157 1783, .ok 3 559864, .bad 17 32933, .bad 359 3119, .ok 2 152988,
     .bad 97 9463, .bad 11 55631, .bad 17 71993, .bad 83 4157, .bad 313 3307, .bad 19 36319,
     .bad 53 7247, .bad 43 26797, .bad 29 26489, .bad 11 36101, .bad 23 51797, .ok 40 377295,
     .ok 35 423744, .bad 43 20287, .bad 151 3061, .ok 17 380661, .bad 41 11591, .ok 33 576070,
     .bad 61 8431, .ok 2 514293, .bad 11 49121, .ok 42 1054973, .bad 29 19979, .ok 3 420984,
     .bad 73 9007, .bad 17 39443, .bad 461 1511, .bad 239 2969, .bad 13 56587, .bad 11 75161,
     .bad 113 7547, .bad 17 52463, .bad 13 69607, .bad 11 88181, .bad 181 5431, .bad 11 28961,
     .ok 63 940604, .bad 59 10799, .bad 229 1459, .bad 11 91121, .ok 6 556857, .bad 107 3413,
     .bad 31 35341, .bad 383 1907, .bad 43 9577, .ok 13 126724, .bad 617 743, .bad 11 83351,
     .ok 12 197500, .bad 479 1979, .bad 17 30623, .bad 19 54799, .ok 33 384531, .bad 29 19559,
     .bad 31 19801, .ok 3 429944, .ok 2 345768, .ok 18 460607, .bad 13 60367, .ok 30 773664,
     .bad 11 6871, .ok 2 423468, .ok 12 365850, .bad 23 16097, .bad 1039 1069, .ok 2 370233,
     .ok 7 346868, .bad 13 4789, .bad 17 1579, .bad 233 3917, .bad 11 46181, .ok 70 1001537,
     .bad 263 1997, .ok 2 525213, .bad 733 787, .bad 227 2693, .bad 43 14617, .bad 167 4073,
     .bad 557 1283, .bad 23 33317, .bad 29 28799, .bad 19 45769, .bad 11 80621, .bad 13 70867,
     .ok 10 844652, .bad 13 32647, .bad 293 2897, .bad 19 25189, .ok 58 544661, .ok 51 20944,
     .ok 12 229525, .bad 11 55001, .ok 38 388091, .bad 13 50707, .bad 17 41963, .bad 73 10267,
     .bad 11 73061, .bad 761 1151, .ok 15 851244, .bad 641 1451, .bad 409 1279, .bad 19 30649,
     .bad 23 26177, .bad 163 4057, .bad 43 379, .bad 11 65501, .ok 18 216610, .bad 101 8111,
     .bad 109 8059, .ok 3 437784, .bad 11 5611, .ok 12 310725, .bad 13 60787, .ok 2 406248,
     .ok 12 366375, .ok 7 647828, .ok 15 774804, .ok 2 439848, .bad 193 4447])
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all 293 certificates in this subtree in one reduction.
private theorem block6_2_3_5_11_from_13 :
    (search [2, 3, 5, 11] 2 (table.drop 5)).All Good := by
  apply certify (w :=
    [.ok 14 57317, .bad 103 12037, .ok 10 853292, .ok 11 729312, .bad 7 52093, .bad 211 8641,
     .bad 331 661, .ok 6 911632, .ok 15 612628, .ok 44 939847, .ok 2 72933, .bad 7 270883,
     .ok 50 288853, .ok 38 287920, .bad 29 15089, .bad 227 5783, .ok 38 176606, .ok 41 391373,
     .bad 7 125023, .bad 23 25367, .bad 73 23977, .bad 739 1579, .bad 37 2203, .bad 59 26249,
     .bad 29 36539, .bad 179 5009, .bad 109 3739, .bad 7 34933, .ok 18 1154744, .ok 30 709168,
     .ok 6 135857, .bad 79 22699, .bad 7 116443, .ok 30 472789, .bad 971 1511,
     .ext 571 [157, 190], .bad 41 39761, .bad 23 1849, .ok 68 67194, .bad 7 279463,
     .bad 659 1979, .bad 79 1249, .bad 541 2371, .bad 7 155053, .ok 22 470948, .ok 2 148008,
     .bad 223 6637, .bad 151 5881, .ok 18 54835, .bad 53 18617, .bad 19 31159, .bad 7 56383,
     .bad 29 40829, .bad 17 46433, .bad 67 23563, .bad 7 2539, .bad 733 1867, .ok 38 278324,
     .ok 12 155525, .ok 21 426570, .ok 54 23093, .bad 19 65479, .bad 823 907, .bad 17 29273,
     .bad 7 142183, .bad 17 7823, .bad 7 94993, .bad 37 10783, .ok 12 498725, .bad 19 13999,
     .bad 71 18731, .bad 61 13081, .bad 53 10037, .ok 42 278688, .ok 19 125333, .bad 43 18457,
     .bad 31 15361, .bad 523 607, .ok 6 793657, .bad 7 90703, .bad 313 4057, .ok 42 71236,
     .bad 23 38237, .ok 14 188468, .bad 17 20693, .bad 7 150763, .ok 67 588118, .bad 7 26353,
     .ok 61 892171, .ok 2 276708, .bad 137 2693, .ok 50 420642, .ext 859 [762, 212],
     .bad 163 1237, .bad 17 59303, .bad 7 86413, .ok 35 46122, .ok 37 327005, .ok 11 206712,
     .bad 23 29657, .bad 7 64963, .ok 7 129933, .bad 127 1993, .bad 53 14327, .bad 491 1031,
     .bad 241 4201, .bad 101 2591, .bad 7 112153, .bad 223 2347, .bad 257 4073, .bad 23 12497,
     .bad 17 50723, .bad 7 82123, .bad 7 43513, .ok 43 42544, .bad 31 19651, .bad 29 10799,
     .ok 68 898130, .ok 31 404122, .bad 227 1493, .bad 521 1301, .bad 103 3457, .bad 379 1879,
     .bad 173 2207, .ok 26 734277, .bad 71 5861, .bad 431 1931, .ok 61 269980, .ok 14 185710,
     .bad 197 2243, .bad 47 18803, .ok 6 382532, .bad 19 48319, .ok 29 435391, .bad 7 133603,
     .bad 7 69253, .bad 7 11119, .bad 29 19379, .ok 35 319089, .bad 107 5573, .ok 12 266350,
     .bad 557 1163, .bad 19 35449, .ok 23 334457, .bad 17 2479, .bad 31 23941, .bad 347 2213,
     .bad 79 9829, .ok 3 546264, .bad 677 1223, .bad 7 120733, .bad 487 1753, .ok 3 71064,
     .ok 29 444767, .ok 60 257653, .bad 131 2441, .bad 947 1013, .ok 22 203513, .ok 34 1034585,
     .bad 7 91363, .bad 13 32797, .ok 39 655978, .bad 47 18143, .bad 7 18433, .bad 13 49627,
     .bad 269 1439, .bad 107 10853, .ok 10 232265, .ok 30 748405, .bad 61 8461, .bad 7 147463,
     .ok 28 29080, .bad 613 1327, .bad 271 1801, .bad 7 46483, .bad 373 2617, .ok 26 275348,
     .bad 61 2851, .ok 15 811596, .bad 7 74533, .ok 50 132222, .ok 26 187314, .bad 7 29653,
     .bad 257 2423, .ok 6 345957, .bad 19 43699, .bad 67 3433, .bad 431 1601, .bad 37 12433,
     .bad 149 1619, .bad 19 38089, .bad 7 68923, .bad 41 6431, .bad 13 60847, .bad 31 17011,
     .bad 19 15649, .bad 59 10079, .bad 89 3719, .bad 103 6427, .ok 15 319412, .bad 383 1787,
     .bad 409 919, .bad 673 1117, .ok 3 265544, .bad 53 7727, .bad 7 63313, .ok 3 310424,
     .bad 13 38407, .ok 10 489764, .bad 43 13177, .ok 7 247649, .bad 7 85753, .bad 293 2087,
     .ok 28 113230, .bad 23 30977, .bad 17 499, .ok 37 292355, .ok 22 412988, .bad 7 41203,
     .ok 13 732157, .bad 397 1453, .bad 13 13987, .ok 3 606104, .bad 23 23717, .bad 31 11731,
     .bad 7 103903, .ok 2 97188, .bad 389 1499, .bad 149 2609, .bad 37 21013, .bad 139 1669,
     .bad 29 23999, .bad 7 9469, .bad 23 11177, .bad 7 15739, .bad 29 17729, .bad 53 5087,
     .bad 59 13709, .bad 151 3571, .bad 61 4831, .bad 13 45337, .bad 7 47473, .ok 51 182496,
     .bad 83 4457, .ok 6 616557, .bad 97 3943, .bad 7 60013, .bad 367 1213, .ok 6 381432,
     .bad 67 7393, .ok 12 216850, .bad 31 18001, .ok 15 567660, .ok 7 271409, .bad 409 1579,
     .bad 13 51607, .bad 103 2137, .bad 7 94333, .ok 39 361246, .bad 7 33613, .ok 3 470584,
     .bad 163 2887, .bad 73 3847, .bad 67 8383, .bad 43 7237, .bad 131 4751, .bad 389 839,
     .ok 30 631013, .ok 10 321068, .bad 17 23663, .bad 7 9139, .bad 71 6521, .ok 18 310787,
     .bad 347 1553, .bad 7 79153, .ok 26 23088, .bad 241 1231, .bad 7 12109, .ok 2 177048,
     .bad 7 56053, .bad 79 5209, .bad 223 2017, .bad 41 12371, .bad 269 2099, .bad 67 8713,
     .bad 7 54073, .bad 59 7109, .ok 26 152296, .bad 17 28283, .bad 13 41707, .bad 191 2621,
     .bad 13 40387, .ok 7 409915])
  decide +kernel

private theorem block6_2_3_5_from_13 :
    (search [2, 3, 5] 3 (table.drop 5)).All Good := by
  apply certify (w :=
    [.bad 23 5477, .bad 29 21719, .ok 6 314932, .ok 2 566868, .ok 11 91626, .bad 11 68711,
     .bad 7 71983, .bad 379 2659, .bad 109 1399, .bad 19 40129, .bad 7 65353, .ok 6 254157,
     .ok 34 888065, .bad 11 5041, .ok 3 128184, .bad 101 5711, .bad 19 20239, .ok 19 40497,
     .bad 47 4373, .bad 647 953, .bad 7 8389, .bad 29 28349, .bad 11 22301, .bad 7 15019,
     .bad 53 9257, .bad 7 38833, .ok 11 197706, .ok 39 277820, .ok 90 183815, .bad 317 983,
     .ok 2 311613, .ok 19 277433, .bad 11 35561, .ok 11 73544, .bad 59 7529, .ok 19 74345,
     .ok 56 285265, .ok 2 261888, .bad 7 78613, .ok 24 417991, .bad 131 1301, .ok 15 795356,
     .bad 11 46481, .bad 43 7927, .bad 31 21991, .ok 21 112583, .ok 53 583906, .bad 11 39071,
     .ok 29 110924, .ok 18 650864, .ok 26 441777, .ok 12 114250, .bad 97 5653, .bad 149 2039,
     .bad 7 86803, .bad 17 18743, .bad 23 27707, .bad 7 49753, .bad 433 907, .ok 6 364332,
     .bad 7 64573, .ok 19 470360, .bad 73 7207, .bad 113 4787, .ok 15 546380, .bad 59 4409,
     .bad 7 74323, .ok 3 185384, .bad 421 1321, .bad 7 47413, .ok 10 331004, .bad 181 2131,
     .bad 19 22189, .bad 199 2389, .bad 137 3863, .ok 26 526152, .bad 67 5233, .ok 43 253072,
     .ok 15 432812, .ok 15 453924, .ok 23 323588, .ok 21 42624, .bad 7 70813, .bad 11 47261,
     .bad 11 20261, .ok 15 624052, .ok 42 180461, .bad 151 1861, .ok 22 434311, .bad 7 42913,
     .bad 199 3019, .ok 14 281717, .bad 47 8453, .bad 31 13441, .ok 13 210212, .bad 241 2131,
     .bad 13 26167, .bad 29 12539, .ok 38 399785, .bad 11 43721, .bad 11 41681, .bad 7 7759,
     .bad 197 2063, .bad 41 11831])
  decide +kernel

private theorem block6_2_3_from_7 :
    (search [2, 3] 4 (table.drop 3)).All Good := by
  apply certify (w :=
    [.ok 63 66511, .bad 5 142943, .bad 157 1951, .bad 5 40841, .ok 78 604837, .bad 149 2741,
     .ok 20 285906, .bad 5 22823, .ok 20 222543, .bad 23 9923, .bad 5 136937, .ok 5 182588,
     .ok 23 132156, .bad 5 82883, .ok 14 256557, .ok 148 56150, .bad 5 6967, .ok 3 348352,
     .bad 101 3449, .ok 17 120491, .bad 113 4943, .bad 73 5101, .bad 61 3643, .bad 5 88889,
     .ok 5 98504, .bad 587 839, .bad 41 6299, .ok 15 68884, .bad 19 14857, .ok 3 212216,
     .bad 5 70871, .bad 17 21551, .ok 48 41965, .ok 3 284288, .ok 14 407136, .bad 5 18979,
     .bad 13 883, .bad 41 10919, .bad 163 1831, .bad 5 119381, .bad 43 4201, .ok 24 383889,
     .bad 5 72257, .bad 239 953, .bad 13 35041, .bad 5 9739, .ok 34 472661, .bad 53 5483,
     .bad 5 64403, .bad 457 739, .bad 419 881, .ok 19 262922, .bad 5 40379, .bad 233 1733,
     .bad 277 919, .bad 17 16007, .bad 31 10477, .bad 37 9727, .bad 5 75491, .ok 7 353636,
     .bad 5 61631, .bad 13 25339, .bad 109 3607, .bad 31 5689, .bad 5 21163, .bad 521 677,
     .bad 41 127, .ok 18 260946, .ok 10 26928, .bad 59 4877, .bad 5 68687, .ok 18 105730,
     .bad 269 887, .bad 37 8131, .bad 5 64319, .ok 11 69800, .ok 55 350995, .bad 67 4657,
     .bad 5 55427])
  decide +kernel

private theorem block6_2_from_5 :
    (search [2] 5 (table.drop 2)).All Good := by
  apply certify (w :=
    [.bad 379 449, .bad 3 113447, .ok 12 397076, .bad 3 63397, .bad 53 7177, .bad 3 84529,
     .bad 17 13543, .bad 3 153487, .bad 107 2713, .bad 3 21503, .bad 3 1277, .bad 3 123457,
     .ok 2 205208, .bad 3 143477, .ok 7 403268, .bad 73 3407, .bad 3 2047, .bad 3 100357,
     .bad 3 42179, .bad 43 9437, .ok 21 208325, .ok 33 128600, .bad 3 151177, .bad 3 32659,
     .ok 11 64704, .bad 3 132557])
  decide +kernel

private theorem block6_from_3 :
    (search [] 6 (table.drop 1)).All Good := by
  apply certify (w :=
    [.bad 2 31907, .bad 2 382883, .bad 2 142643, .bad 2 172673, .bad 2 108859, .bad 2 232733,
     .bad 2 138889, .bad 2 186533, .bad 2 225803, .bad 2 15773, .bad 2 6889])
  decide +kernel

private theorem count6 : (search [] 6 (table.drop 0)).All Good := by
  refine join (p := 2) rfl (by decide +kernel) ?_ ?_
  · refine join (p := 3) rfl (by decide +kernel) ?_ ?_
    · refine join (p := 5) rfl (by decide +kernel) ?_ ?_
      · refine join (p := 7) rfl (by decide +kernel) ?_ ?_
        · refine join (p := 11) rfl (by decide +kernel) ?_ ?_
          · exact block6_2_3_5_7_11_from_13
          · refine join (p := 13) rfl (by decide +kernel) ?_ ?_
            · exact block6_2_3_5_7_13_from_17
            · refine join (p := 17) rfl (by decide +kernel) ?_ ?_
              · exact block6_2_3_5_7_17_from_19
              · refine join (p := 19) rfl (by decide +kernel) ?_ ?_
                · exact block6_2_3_5_7_19_from_23
                · exact block6_2_3_5_7_from_23
        · refine join (p := 11) rfl (by decide +kernel) ?_ ?_
          · exact block6_2_3_5_11_from_13
          · exact block6_2_3_5_from_13
      · exact block6_2_3_from_7
    · exact block6_2_from_5
  · exact block6_from_3

-- 7 distinct prime factors
private theorem block7_2_3_5_7_11_13_from_17 :
    (search [2, 3, 5, 7, 11, 13] 1 (table.drop 6)).All Good := by
  apply certify (w :=
    [.bad 19 26869, .ok 22 8284208, .bad 677 9803, .bad 23 244157, .bad 37 96583, .bad 29 88019,
     .ok 47 5159457, .bad 43 35617, .ok 37 5505267, .bad 31 247021, .bad 101 45491,
     .bad 181 5641, .ok 34 12882905, .bad 2647 4243, .bad 1091 6551, .ok 50 5003049,
     .bad 1451 2111, .ok 18 8678689, .ext 1429 [1379, 191], .bad 19 537379, .bad 47 130343,
     .ok 43 3324295, .bad 1693 7237, .ok 23 5682222, .bad 17 33563, .ok 63 7055207,
     .ok 44 3540172, .ok 59 4255158, .ok 6 3328332, .bad 23 124037, .bad 463 3697,
     .ok 29 4958086, .ok 6 7132132, .ok 76 2500074, .bad 31 36811, .bad 43 185767, .bad 89 64109,
     .bad 29 118049, .bad 17 604133, .ok 68 772016, .ok 23 3969206, .ok 129 6475436,
     .bad 641 7121, .bad 37 246733, .bad 139 4969, .ok 10 8081084, .bad 1307 5813,
     .bad 173 27947, .ok 50 3384432, .bad 31 66841, .bad 47 220433, .bad 19 327169, .ok 2 690693,
     .ok 10 8702705, .bad 29 238169, .bad 17 243773, .ok 113 1956050, .bad 239 34679,
     .bad 607 9103, .bad 89 124169, .ok 56 637658, .bad 73 131227, .bad 631 9661, .bad 257 16943,
     .bad 17 153683, .ok 44 3740827, .ok 2 870873, .ok 2 4354353, .bad 571 9151, .ok 127 1755582,
     .ok 73 4294775, .ok 23 769053, .ok 30 6299324, .bad 17 273803, .bad 19 146989,
     .bad 23 364277, .ok 6 1551557, .bad 151 61651, .bad 271 20611, .ok 43 519632,
     .ext 2729 [2246, 2469], .bad 239 4649, .bad 29 268199, .bad 773 7187, .ok 40 2416705,
     .bad 19 116959, .bad 113 58997, .bad 41 108401, .bad 59 150659, .ok 17 1013972,
     .bad 2423 3557, .bad 1531 4021, .ok 35 3588192, .bad 37 66553, .bad 73 101197,
     .bad 23 214127, .bad 67 19273, .bad 181 35671, .ok 22 3697808, .ok 18 1578262,
     .bad 761 10181, .bad 17 303833, .ok 2 705708, .ok 18 1960310, .bad 23 184097, .bad 43 65647,
     .ok 160 3122905, .bad 19 297139, .bad 17 93623, .ok 67 2138024, .bad 103 46357,
     .bad 421 7561, .ok 119 321112, .bad 293 6047, .bad 67 79333, .bad 23 154067, .ok 46 154113,
     .ok 51 1688209, .bad 1613 3407, .ok 54 3188796, .bad 67 109363, .ok 2 1006008,
     .bad 29 208139, .ok 30 3889917, .bad 79 26989, .bad 1997 3203, .ok 54 394893,
     .bad 157 13963, .ok 2 3288288, .bad 193 22717, .ok 28 1101486, .bad 59 120629,
     .ok 68 4395931, .bad 1087 2293, .ok 41 6930380, .bad 61 81721, .ok 14 2481780,
     .bad 59 90599, .bad 521 5591, .bad 691 8431, .bad 53 57227, .ok 42 5921673, .bad 149 20759,
     .bad 17 363893, .bad 41 78371, .ok 2 3213213, .bad 83 39437, .ok 93 2463845, .bad 223 15217,
     .bad 19 357199, .ok 99 1232846, .bad 19 207049, .bad 43 95677, .ok 39 4067180,
     .ok 11 4067712, .bad 191 23741, .bad 47 100313, .bad 727 6733, .bad 419 11969,
     .bad 73 71167, .ok 11 4886712, .ok 7 4658948, .ok 2 2867868, .bad 31 6031, .ok 24 4190461,
     .bad 1627 3673, .bad 97 65323, .bad 17 393923, .bad 61 111751, .bad 79 87049,
     .bad 23 304217])
  decide +kernel

private theorem block7_2_3_5_7_11_from_17 :
    (search [2, 3, 5, 7, 11] 2 (table.drop 6)).All Good := by
  apply certify (w :=
    [.bad 263 2837, .bad 59 139109, .bad 31 168481, .ok 10 3357596, .ok 23 1946450,
     .ok 15 6267508, .ok 34 1448405, .bad 1607 4643, .ok 70 4412897, .ok 87 1921158,
     .bad 227 39443, .bad 13 459157, .ok 34 876680, .bad 89 71039, .ok 15 4214996,
     .bad 109 24859, .bad 97 83803, .ok 96 658687, .bad 163 33247, .bad 67 53923, .bad 19 380299,
     .ok 13 438025, .bad 19 419569, .ok 13 3504106, .bad 13 262807, .ok 92 668536,
     .bad 127 53803, .ok 103 4024707, .bad 751 1621, .ok 28 2826066, .bad 191 19121,
     .bad 47 51803, .bad 349 20929, .bad 53 91877, .ok 14 1349220, .bad 557 13043,
     .bad 1231 3541, .bad 13 223537, .ok 47 494682, .bad 389 4139, .bad 29 166559, .bad 43 74887,
     .bad 31 207751, .bad 401 4211, .ok 63 4985484, .ok 102 3344213, .ok 39 865993,
     .bad 127 14533, .bad 461 12011, .bad 29 127289, .ok 3 1387544, .bad 41 152291,
     .bad 107 38903, .bad 983 2357, .bad 41 113021, .bad 13 184267, .bad 1063 4507,
     .ok 59 1694660, .ok 74 640069, .bad 31 89941, .bad 353 15797, .ok 35 2784840,
     .bad 19 301759, .ok 42 3028508, .ok 91 2318316, .bad 131 24881, .bad 19 183949,
     .bad 23 165617, .ok 30 3834092, .ok 18 2471847, .ok 11 3819912, .bad 47 91073,
     .bad 13 341347, .bad 19 262489, .ok 53 4659106, .bad 683 7877, .bad 13 32299,
     .bad 1453 4027, .bad 137 43283, .ok 12 2568925, .bad 37 27283, .bad 199 35509,
     .bad 17 296903, .bad 59 51329, .bad 179 11279, .bad 229 26449, .ok 59 205375,
     .bad 139 58099, .ok 35 1236480, .bad 1399 4549, .ok 7 3272948, .bad 13 195817,
     .ok 59 776689, .ok 3 907064, .ok 30 6576216, .ok 2 2040888, .bad 607 4483, .ok 39 4465566,
     .ok 17 1337372, .bad 23 211817, .bad 593 5477, .ok 93 5587810, .bad 89 20219,
     .bad 13 415267, .ok 18 999735, .bad 41 46031, .ok 12 2359100, .bad 79 47779, .bad 17 121343,
     .ok 18 5844704, .bad 149 27689, .bad 43 54097, .bad 601 7741, .bad 61 42451, .ok 2 2589513,
     .ok 35 2600832, .ok 38 5213709, .ok 11 2673312, .bad 23 255707, .bad 13 18439,
     .bad 757 8233, .bad 709 4519, .bad 1237 2803, .bad 157 23203, .bad 571 6841, .bad 13 327487,
     .bad 1201 3691, .bad 73 61927, .bad 29 161939, .bad 181 26431, .bad 271 18301,
     .bad 83 67157, .bad 1483 3877, .bad 71 21701, .ok 97 2620995, .bad 83 37127, .bad 59 104459,
     .ok 53 1087715, .bad 37 133543, .bad 61 54001, .bad 131 50291, .bad 1301 1511,
     .bad 2203 2677, .bad 499 7879, .bad 19 114649, .ok 18 2662422, .bad 29 78779, .bad 479 9539,
     .bad 73 34207, .ok 30 4827777, .bad 13 216607, .ok 2 2815893, .ok 3 2089784, .bad 17 190643,
     .ok 11 3236112, .bad 1579 2389, .ok 2 1939248, .bad 13 322867, .bad 107 41213,
     .bad 41 115331, .bad 1901 2711, .bad 29 185039, .bad 151 36241, .bad 41 50651,
     .bad 251 24821, .bad 19 218599, .ok 14 2301600, .ok 46 1185478, .bad 23 119417,
     .ok 14 5100825, .bad 19 151609, .bad 101 57041, .bad 67 46993, .ok 52 3072575,
     .bad 197 20063, .bad 37 110443, .ok 44 2142202, .bad 839 5669, .bad 17 287663,
     .ok 10 4763000, .bad 1051 2521, .bad 29 6301, .bad 13 225847, .bad 419 7349, .ok 30 3253512,
     .bad 113 33587, .ok 7 3621428, .bad 157 27823, .bad 13 369067, .bad 23 221057,
     .bad 109 47959, .bad 31 113041, .ok 10 3307700, .bad 13 309007, .ok 31 876788,
     .bad 163 30937, .ok 10 3665288, .bad 2083 2137, .ok 7 4302548, .ok 34 3707381])
  decide +kernel

private theorem block7_2_3_5_7_from_13 :
    (search [2, 3, 5, 7] 3 (table.drop 5)).All Good := by
  apply certify (w :=
    [.bad 593 1487, .ok 75 2386787, .ok 12 1837075, .ok 18 2498424, .bad 29 273659,
     .bad 47 37523, .bad 37 142993, .bad 11 320651, .bad 2269 3109, .bad 823 1297,
     .ok 34 7252280, .bad 103 51817, .bad 73 43867, .ok 2 1067433, .ok 26 6158277,
     .ok 57 3295982, .bad 23 58517, .bad 71 94781, .bad 11 367061, .ok 58 2645429,
     .bad 229 23509, .bad 613 2347, .bad 353 12227, .bad 41 70181, .bad 467 12323, .bad 199 8629,
     .bad 61 84451, .bad 71 48371, .bad 31 61381, .ok 12 2378525, .ok 24 1744267, .bad 11 181421,
     .ok 94 191165, .ok 11 362853, .ok 47 2134908, .bad 151 28891, .ok 12 1024900,
     .bad 19 258919, .ok 47 757419, .ok 2 2738193, .ok 10 2547920, .bad 601 9421, .ok 6 2591232,
     .ok 39 3210660, .ok 112 393354, .bad 571 6421, .bad 67 57493, .bad 409 10099,
     .bad 263 17117, .bad 1021 4591, .bad 31 154201, .bad 1583 3137, .bad 11 459881,
     .bad 29 180839, .ok 2 596508, .bad 31 192421, .bad 743 4817, .bad 11 216911, .ok 2 3579033,
     .bad 241 19801, .ok 73 432797, .bad 127 35533, .bad 1693 1777, .ok 41 5136437,
     .bad 73 22027, .ok 22 4166127, .bad 17 189173, .bad 23 279647, .bad 29 66179,
     .bad 43 133897, .ok 2 1919193, .bad 541 3931, .ok 31 2744122, .ok 40 1617088,
     .bad 163 27367, .ok 11 443264, .bad 179 27239, .bad 31 88681, .bad 67 82063, .bad 479 6389,
     .ok 39 3082980, .bad 1723 2017, .bad 439 8389, .ok 150 1489511, .bad 11 372521,
     .ok 40 3121318, .ok 7 3956948, .bad 881 5711, .bad 11 476261, .bad 1117 4783, .bad 61 29851,
     .bad 89 61379, .bad 79 46099, .bad 397 4903, .bad 11 530861, .bad 107 36383, .ok 22 1795246,
     .bad 373 12457, .ok 3 1716264, .bad 11 468071, .ok 2 1349988, .ok 85 2477705,
     .bad 257 11483, .ok 41 2353901, .ok 2 1852308, .bad 19 201589, .ok 34 1856033,
     .bad 11 405281, .bad 37 123883, .bad 1523 3257, .bad 53 46307, .bad 11 446231,
     .bad 59 49649, .ok 19 2050106, .ok 17 1001285, .bad 239 15569, .ok 2 2098008,
     .ok 12 1946275, .ok 26 4643652, .ok 6 2609432, .bad 269 12899, .bad 457 7963,
     .bad 11 361601, .bad 23 8479, .bad 19 217969, .bad 661 6571, .bad 17 279263, .bad 13 120007,
     .bad 53 88307, .bad 31 100651, .ok 12 819625, .bad 1907 2063, .bad 61 34471, .bad 13 323497,
     .bad 89 28199, .bad 11 456311, .bad 11 252821, .ok 2 1458348, .bad 919 3469, .bad 331 10861,
     .bad 29 137999, .bad 23 179897, .bad 107 42473, .ok 31 998595, .bad 13 366337,
     .bad 11 231401, .bad 1303 3907, .ok 22 966681, .ok 3 2244344, .ok 23 3377244,
     .ok 60 1865326, .bad 11 395621, .ok 75 1241055, .ok 57 3158631, .bad 73 58147,
     .ok 3 2967864, .ok 31 3962732, .ok 10 2395208, .bad 29 98099, .bad 11 308681,
     .bad 109 34519, .bad 13 303547, .ok 22 1372401, .bad 23 155957, .ok 3 2854184])
  decide +kernel

private theorem block7_2_3_5_from_11 :
    (search [2, 3, 5] 4 (table.drop 4)).All Good := by
  apply certify (w :=
    [.bad 7 28279, .ok 37 2247070, .ok 26 2664777, .bad 601 2791, .ok 19 1235991, .ok 103 205440,
     .ok 42 1712161, .bad 23 98297, .bad 47 57413, .ok 23 1300080, .bad 31 101161, .bad 7 489673,
     .bad 229 16879, .bad 337 5563, .ok 30 3624509, .bad 883 2677, .bad 7 360973, .bad 67 45013,
     .bad 17 196583, .bad 47 74573, .bad 283 13537, .bad 41 69791, .bad 331 9241, .ok 48 3118432,
     .bad 83 29537, .ok 14 662395, .ok 10 2973872, .ok 23 2771364])
  decide +kernel

private theorem block7_2_3_from_7 :
    (search [2, 3] 5 (table.drop 3)).All Good := by
  apply certify (w :=
    [.ok 11 1763592, .ok 12 978490])
  decide +kernel

private theorem block7_2_from_5 :
    (search [2] 6 (table.drop 2)).All Good := by
  apply certify (w :=
    [.ok 21 2001545])
  decide +kernel

private theorem block7_from_3 :
    (search [] 7 (table.drop 1)).All Good := by
  apply certify (w := [])
  decide +kernel

private theorem count7 : (search [] 7 (table.drop 0)).All Good := by
  refine join (p := 2) rfl (by decide +kernel) ?_ ?_
  · refine join (p := 3) rfl (by decide +kernel) ?_ ?_
    · refine join (p := 5) rfl (by decide +kernel) ?_ ?_
      · refine join (p := 7) rfl (by decide +kernel) ?_ ?_
        · refine join (p := 11) rfl (by decide +kernel) ?_ ?_
          · refine join (p := 13) rfl (by decide +kernel) ?_ ?_
            · exact block7_2_3_5_7_11_13_from_17
            · exact block7_2_3_5_7_11_from_17
          · exact block7_2_3_5_7_from_13
        · exact block7_2_3_5_from_11
      · exact block7_2_3_from_7
    · exact block7_2_from_5
  · exact block7_from_3

-- 8 distinct prime factors
private theorem block8_from_2 :
    (search [] 8 (table.drop 0)).All Good := by
  apply certify (w :=
    [.bad 347 27953, .bad 331 146521, .bad 23 1265177, .bad 67 289543, .bad 4177 13933,
     .bad 103 376687, .bad 3209 3659, .bad 41 859151, .bad 31 757531, .bad 29 1619549,
     .ok 30 14311328, .bad 19 82021, .bad 421 37591, .ok 26 30434277, .ok 7 16190468,
     .bad 991 21121, .ok 63 6968930, .bad 373 64327, .bad 1367 19793, .ok 23 12552564,
     .bad 17 2315843, .bad 167 157163, .ok 10 14891888, .ok 23 5755338, .bad 127 139273,
     .bad 79 267229, .ok 18 14295967, .bad 199 123289, .bad 137 195743, .ok 38 4743988,
     .bad 67 319573, .ok 2 12777768, .ok 48 6077899, .bad 2671 8101, .bad 211 109621,
     .bad 3793 5347])
  decide +kernel

-- 9 distinct prime factors
private theorem block9_from_2 :
    (search [] 9 (table.drop 0)).All Good := by
  apply certify (w := [])
  decide +kernel

-- 10 distinct prime factors
private theorem block10_from_2 :
    (search [] 10 (table.drop 0)).All Good := by
  apply certify (w := [])
  decide +kernel

-- 11 distinct prime factors
private theorem block11_from_2 :
    (search [] 11 (table.drop 0)).All Good := by
  apply certify (w := [])
  decide +kernel

-- 12 distinct prime factors
private theorem block12_from_2 :
    (search [] 12 (table.drop 0)).All Good := by
  apply certify (w := [])
  decide +kernel

-- 13 distinct prime factors
private theorem block13_from_2 :
    (search [] 13 (table.drop 0)).All Good := by
  apply certify (w := [])
  decide +kernel

-- 14 distinct prime factors
private theorem block14_from_2 :
    (search [] 14 (table.drop 0)).All Good := by
  apply certify (w := [])
  decide +kernel

-- 15 distinct prime factors
private theorem block15_from_2 :
    (search [] 15 (table.drop 0)).All Good := by
  apply certify (w := [])
  decide +kernel

/-- Certificates for the searches used by `search_sound` at field sizes at least four.
There is an increasing table of positive integers containing every prime up to its last
entry. For lengths 1 through 15, every search succeeds. At each leaf outside the nine
exceptional sizes with the correct prime divisors of `q - 1`, every field of size `q`
has a generator whose sum with its inverse also generates the unit group. -/
public theorem pair_of_card_ge_four :
    ∃ ps : List ℕ, ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, 0 < p) ∧
      (∀ p : ℕ, p.Prime → p ∈ ps ∨ ∀ b ∈ ps, b < p) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 15 → (search [] k ps).All fun q factors =>
        q ∉ ({2, 3, 4, 5, 7, 9, 13, 25, 121} : Finset ℕ) →
        factors.toFinset = (q - 1).primeFactors →
        ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
          ∃ x : F, IsPrimitiveRoot x (q - 1) ∧ IsPrimitiveRoot (x + x⁻¹) (q - 1) := by
  have ha : ∀ k : ℕ, 1 ≤ k → k ≤ 15 → (search [] k table).All Good := by
    intro k hk hl
    have hc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7
         ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14
         ∨ k = 15 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         | rfl | rfl | rfl | rfl | rfl | rfl
    · exact block1_from_2
    · exact block2_from_2
    · exact count3
    · exact count4
    · exact count5
    · exact count6
    · exact count7
    · exact block8_from_2
    · exact block9_from_2
    · exact block10_from_2
    · exact block11_from_2
    · exact block12_from_2
    · exact block13_from_2
    · exact block14_from_2
    · exact block15_from_2
  have ht : table.Pairwise (· < ·) := by rw [table_eq]; exact List.pairwise_lt_range.filter _
  have hp (p : ℕ) (h : p ∈ table) : 0 < p := by
    rw [table_eq] at h
    exact lt_of_lt_of_le (by decide : 0 < 2) (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.mem_filter.mp h).2).1 : 2 ≤ p)
  exact ⟨table, ht, hp, in_table, ha⟩

end MetaMathlibExt.PrimitivePairs
