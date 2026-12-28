/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Two difference profiles with distinct four-term progression counts modulo thirteen -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def d (A : Finset (ZMod 13)) (t : ZMod 13) : ℕ :=
  (A.filter (fun x ↦ x - t ∈ A)).card

private def sig (A : Finset (ZMod 13)) (i : Fin 6) : ℕ :=
  d A (i.val + 1)

private def prog (A : Finset (ZMod 13)) : ℕ :=
  ∑ t ∈ (univ : Finset (ZMod 13)).erase 0,
    (A.filter (fun x ↦ x - t ∈ A ∧ x - 2 * t ∈ A ∧ x - 3 * t ∈ A)).card

private def profiles : Fin 2 → Fin 6 → ℕ :=
  ![![2, 3, 2, 2, 3, 3], ![3, 2, 3, 3, 2, 2]]

private def witness : Fin 2 → Finset (ZMod 13) :=
  ![{0, 1, 2, 4, 7, 9}, {0, 1, 3, 5, 7, 8}]

private abbrev F :=
  ZMod 13

private abbrev B :=
  BitVec 13

private def unpack (m : B) : Finset F :=
  univ.filter (fun x : F ↦ m.getLsbD x.val)

private theorem bij : Function.Bijective unpack := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr;
  refine ⟨?_, by simp only [Fintype.card_finset, ZMod.card, Nat.reducePow]; decide +kernel⟩
  intro m n eq;
  apply BitVec.eq_of_getLsbD_eq; intro i hi; let x : F := i;
  have xv : x.val = i := ZMod.val_natCast_of_lt hi;
  have e : x ∈ unpack m ↔ x ∈ unpack n := by rw [eq]
  simpa [unpack, xv] using e

private def pc (m : B) : ℕ :=
  let n := m.toNat;
  let a : Array ℕ :=
    #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3,
      4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4,
      4, 5, 4, 5, 5, 6, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4,
      5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5,
      4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7];
  a[n % 128]! + a[n / 128]!

private def readMask (l : Fin 128) (h : Fin 64) : B :=
  BitVec.ofNat 13 (l.val + 128 * h.val)

private theorem allB (m : B) : ∃ l : Fin 128, ∃ h : Fin 64, m = readMask l h := by
  let l : Fin 128 := Fin.ofNat 128 m.toNat;
  let h : Fin 64 := ⟨m.toNat / 128, by have b := m.isLt; omega⟩; refine ⟨l, h, ?_⟩;
  apply BitVec.eq_of_toNat_eq;
  change m.toNat = (m.toNat % 128 + 128 * (m.toNat / 128)) % 8192; have b := m.isLt; omega

private def splitPC (h : Fin 64) :=
  ∀ l : Fin 128, pc (readMask l h) = (unpack (readMask l h)).card

private theorem pc0 : splitPC 0 := by unfold splitPC; decide +kernel

private theorem pc1 : splitPC 1 := by unfold splitPC; decide +kernel

private theorem pc2 : splitPC 2 := by unfold splitPC; decide +kernel

private theorem pc3 : splitPC 3 := by unfold splitPC; decide +kernel

private theorem pc4 : splitPC 4 := by unfold splitPC; decide +kernel

private theorem pc5 : splitPC 5 := by unfold splitPC; decide +kernel

private theorem pc6 : splitPC 6 := by unfold splitPC; decide +kernel

private theorem pc7 : splitPC 7 := by unfold splitPC; decide +kernel

private theorem pc8 : splitPC 8 := by unfold splitPC; decide +kernel

private theorem pc9 : splitPC 9 := by unfold splitPC; decide +kernel

private theorem pc10 : splitPC 10 := by unfold splitPC; decide +kernel

private theorem pc11 : splitPC 11 := by unfold splitPC; decide +kernel

private theorem pc12 : splitPC 12 := by unfold splitPC; decide +kernel

private theorem pc13 : splitPC 13 := by unfold splitPC; decide +kernel

private theorem pc14 : splitPC 14 := by unfold splitPC; decide +kernel

private theorem pc15 : splitPC 15 := by unfold splitPC; decide +kernel

private theorem pc16 : splitPC 16 := by unfold splitPC; decide +kernel

private theorem pc17 : splitPC 17 := by unfold splitPC; decide +kernel

private theorem pc18 : splitPC 18 := by unfold splitPC; decide +kernel

private theorem pc19 : splitPC 19 := by unfold splitPC; decide +kernel

private theorem pc20 : splitPC 20 := by unfold splitPC; decide +kernel

private theorem pc21 : splitPC 21 := by unfold splitPC; decide +kernel

private theorem pc22 : splitPC 22 := by unfold splitPC; decide +kernel

private theorem pc23 : splitPC 23 := by unfold splitPC; decide +kernel

private theorem pc24 : splitPC 24 := by unfold splitPC; decide +kernel

private theorem pc25 : splitPC 25 := by unfold splitPC; decide +kernel

private theorem pc26 : splitPC 26 := by unfold splitPC; decide +kernel

private theorem pc27 : splitPC 27 := by unfold splitPC; decide +kernel

private theorem pc28 : splitPC 28 := by unfold splitPC; decide +kernel

private theorem pc29 : splitPC 29 := by unfold splitPC; decide +kernel

private theorem pc30 : splitPC 30 := by unfold splitPC; decide +kernel

private theorem pc31 : splitPC 31 := by unfold splitPC; decide +kernel

private theorem pc32 : splitPC 32 := by unfold splitPC; decide +kernel

private theorem pc33 : splitPC 33 := by unfold splitPC; decide +kernel

private theorem pc34 : splitPC 34 := by unfold splitPC; decide +kernel

private theorem pc35 : splitPC 35 := by unfold splitPC; decide +kernel

private theorem pc36 : splitPC 36 := by unfold splitPC; decide +kernel

private theorem pc37 : splitPC 37 := by unfold splitPC; decide +kernel

private theorem pc38 : splitPC 38 := by unfold splitPC; decide +kernel

private theorem pc39 : splitPC 39 := by unfold splitPC; decide +kernel

private theorem pc40 : splitPC 40 := by unfold splitPC; decide +kernel

private theorem pc41 : splitPC 41 := by unfold splitPC; decide +kernel

private theorem pc42 : splitPC 42 := by unfold splitPC; decide +kernel

private theorem pc43 : splitPC 43 := by unfold splitPC; decide +kernel

private theorem pc44 : splitPC 44 := by unfold splitPC; decide +kernel

private theorem pc45 : splitPC 45 := by unfold splitPC; decide +kernel

private theorem pc46 : splitPC 46 := by unfold splitPC; decide +kernel

private theorem pc47 : splitPC 47 := by unfold splitPC; decide +kernel

private theorem pc48 : splitPC 48 := by unfold splitPC; decide +kernel

private theorem pc49 : splitPC 49 := by unfold splitPC; decide +kernel

private theorem pc50 : splitPC 50 := by unfold splitPC; decide +kernel

private theorem pc51 : splitPC 51 := by unfold splitPC; decide +kernel

private theorem pc52 : splitPC 52 := by unfold splitPC; decide +kernel

private theorem pc53 : splitPC 53 := by unfold splitPC; decide +kernel

private theorem pc54 : splitPC 54 := by unfold splitPC; decide +kernel

private theorem pc55 : splitPC 55 := by unfold splitPC; decide +kernel

private theorem pc56 : splitPC 56 := by unfold splitPC; decide +kernel

private theorem pc57 : splitPC 57 := by unfold splitPC; decide +kernel

private theorem pc58 : splitPC 58 := by unfold splitPC; decide +kernel

private theorem pc59 : splitPC 59 := by unfold splitPC; decide +kernel

private theorem pc60 : splitPC 60 := by unfold splitPC; decide +kernel

private theorem pc61 : splitPC 61 := by unfold splitPC; decide +kernel

private theorem pc62 : splitPC 62 := by unfold splitPC; decide +kernel

private theorem pc63 : splitPC 63 := by unfold splitPC; decide +kernel

private theorem pcOK (m : B) : pc m = (unpack m).card := by
  obtain ⟨l, h, rfl⟩ := allB m; fin_cases h
  · exact pc0 l
  · exact pc1 l
  · exact pc2 l
  · exact pc3 l
  · exact pc4 l
  · exact pc5 l
  · exact pc6 l
  · exact pc7 l
  · exact pc8 l
  · exact pc9 l
  · exact pc10 l
  · exact pc11 l
  · exact pc12 l
  · exact pc13 l
  · exact pc14 l
  · exact pc15 l
  · exact pc16 l
  · exact pc17 l
  · exact pc18 l
  · exact pc19 l
  · exact pc20 l
  · exact pc21 l
  · exact pc22 l
  · exact pc23 l
  · exact pc24 l
  · exact pc25 l
  · exact pc26 l
  · exact pc27 l
  · exact pc28 l
  · exact pc29 l
  · exact pc30 l
  · exact pc31 l
  · exact pc32 l
  · exact pc33 l
  · exact pc34 l
  · exact pc35 l
  · exact pc36 l
  · exact pc37 l
  · exact pc38 l
  · exact pc39 l
  · exact pc40 l
  · exact pc41 l
  · exact pc42 l
  · exact pc43 l
  · exact pc44 l
  · exact pc45 l
  · exact pc46 l
  · exact pc47 l
  · exact pc48 l
  · exact pc49 l
  · exact pc50 l
  · exact pc51 l
  · exact pc52 l
  · exact pc53 l
  · exact pc54 l
  · exact pc55 l
  · exact pc56 l
  · exact pc57 l
  · exact pc58 l
  · exact pc59 l
  · exact pc60 l
  · exact pc61 l
  · exact pc62 l
  · exact pc63 l

private def rot (m : B) (t : F) :=
  m.rotateLeft t.val

private theorem bitRot (m : B) (t x : F) : (rot m t).getLsbD x.val = m.getLsbD (x - t).val := by
  unfold rot; rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt t.val_lt]; split_ifs with h
  · have e : ∀ x t : F, x.val < t.val → 13 - t.val + x.val = (x - t).val := by decide +kernel
    rw [e _ _ h]
  · have e : ∀ x t : F, ¬x.val < t.val → x.val - t.val = (x - t).val := by decide +kernel
    rw [e _ _ h]; simp [x.val_lt]

private def quickD (m : B) (t : F) :=
  pc (m &&& rot m t)

private def quickP (m : B) :=
  ∑ t ∈ (univ : Finset F).erase 0, pc (m &&& rot m t &&& rot m (2 * t) &&& rot m (3 * t))

private theorem dOK (m : B) (t : F) : quickD m t = d (unpack m) t := by
  unfold quickD d
  rw [pcOK]; congr 1; ext x; simp [unpack, BitVec.getLsbD_and, bitRot]

private theorem pOK (m : B) : quickP m = prog (unpack m) := by
  unfold quickP prog
  apply sum_congr rfl; intro t _; rw [pcOK]; congr 1; ext x;
  simp [unpack, BitVec.getLsbD_and, bitRot, and_assoc]

private def key (v : Fin 6 → ℕ) :=
  ∑ i : Fin 6, 8 ^ i.val * v i

private def guess (v : ℕ) : ℕ :=
  if
      v ∈
        ({ 83, 4763, 37523, 33816, 37978, 33946, 42204, 42652, 70227, 70745, 71387, 42211,
            102402, 107019, 103050, 103699, 111700, 73811, 12424, 45713, 45265, 13450, 46803,
            111259, 82650, 78618, 107082, 103554, 108235, 9729, 42570, 42577, 66240, 74441,
            99529, 46217, 71256, 70857, 46658, 80011, 104210, 140379, 75281, 112218, 108193,
            79521, 144467, 136914, 83595, 115410, 74448, 80074, 111833, 108697 } :
          Finset ℕ) then
    2
  else
    if
        v ∈
          ({ 668, 70876, 74915, 107668, 107675, 74908, 78555, 46299, 71200, 108130, 75426,
              139275, 140435, 144019, 75419, 14402, 47251, 107731, 79514, 79122, 104154,
              79570, 75930, 80018, 140498, 111826, 112211, 112267, 83602, 99585, 107794,
              49360, 83154, 108249, 108298, 83161 } :
            Finset ℕ) then
      4
    else
      if
          v ∈
            ({ 5349, 38116, 143956, 176660, 51339, 108641, 51843, 132938, 82713, 136970,
                86297, 108648 } :
              Finset ℕ) then
        6
      else 0

private def vs (m : B) (i : Fin 6) :=
  quickD m (i.val + 1)

private def predB (m : B) : Bool :=
  let n := pc m;
  let v := vs m;
  if n ≤ 6 then
    if n = 6 ∧ (v = profiles 0 ∨ v = profiles 1) then decide (quickP m = 0 ∨ quickP m = 6)
    else decide (quickP m = guess (key v))
  else true

private def DQ (i : Fin 2) (a : Fin 2) (m : B) :=
  pc m = 6 ∧ vs m = profiles i ∧ quickP m = 6 * a.val

private instance decQ (i a : Fin 2) (m : B) : Decidable (DQ i a m) := by
  unfold DQ
  infer_instance

private def masks : Fin 2 → Fin 2 → Finset B :=
  ![![{ 663, 933, 1309, 1326, 1477, 1866, 2281, 2375, 2417, 2618, 2652, 2954, 3625, 3732,
        4427, 4562, 4750, 4834, 5236, 5283, 5304, 5908, 6309, 6737, 7250, 7464 },
      { 427, 854, 1708, 2755, 2829, 3125, 3416, 4309, 5473, 5510, 5658, 6250, 6832 }],
    ![{ 311, 473, 622, 946, 1083, 1244, 1761, 1892, 2166, 2488, 3207, 3522, 3603, 3784, 4251,
        4332, 4637, 4976, 5699, 5897, 6221, 6414, 6945, 7044, 7206, 7568 },
      { 633, 1103, 1266, 1937, 2206, 2532, 3874, 4412, 4647, 5064, 6419, 7305, 7748 }]]

private def checkM (m : B) : Bool :=
  predB m && decide (∀ i a : Fin 2, m ∈ masks i a ↔ DQ i a m)

private theorem test0 : ∀ l : Fin 128, checkM (readMask l 0) = true := by decide +kernel

private theorem test1 : ∀ l : Fin 128, checkM (readMask l 1) = true := by decide +kernel

private theorem test2 : ∀ l : Fin 128, checkM (readMask l 2) = true := by decide +kernel

private theorem test3 : ∀ l : Fin 128, checkM (readMask l 3) = true := by decide +kernel

private theorem test4 : ∀ l : Fin 128, checkM (readMask l 4) = true := by decide +kernel

private theorem test5 : ∀ l : Fin 128, checkM (readMask l 5) = true := by decide +kernel

private theorem test6 : ∀ l : Fin 128, checkM (readMask l 6) = true := by decide +kernel

private theorem test7 : ∀ l : Fin 128, checkM (readMask l 7) = true := by decide +kernel

private theorem test8 : ∀ l : Fin 128, checkM (readMask l 8) = true := by decide +kernel

private theorem test9 : ∀ l : Fin 128, checkM (readMask l 9) = true := by decide +kernel

private theorem test10 : ∀ l : Fin 128, checkM (readMask l 10) = true := by decide +kernel

private theorem test11 : ∀ l : Fin 128, checkM (readMask l 11) = true := by decide +kernel

private theorem test12 : ∀ l : Fin 128, checkM (readMask l 12) = true := by decide +kernel

private theorem test13 : ∀ l : Fin 128, checkM (readMask l 13) = true := by decide +kernel

private theorem test14 : ∀ l : Fin 128, checkM (readMask l 14) = true := by decide +kernel

private theorem test15 : ∀ l : Fin 128, checkM (readMask l 15) = true := by decide +kernel

private theorem test16 : ∀ l : Fin 128, checkM (readMask l 16) = true := by decide +kernel

private theorem test17 : ∀ l : Fin 128, checkM (readMask l 17) = true := by decide +kernel

private theorem test18 : ∀ l : Fin 128, checkM (readMask l 18) = true := by decide +kernel

private theorem test19 : ∀ l : Fin 128, checkM (readMask l 19) = true := by decide +kernel

private theorem test20 : ∀ l : Fin 128, checkM (readMask l 20) = true := by decide +kernel

private theorem test21 : ∀ l : Fin 128, checkM (readMask l 21) = true := by decide +kernel

private theorem test22 : ∀ l : Fin 128, checkM (readMask l 22) = true := by decide +kernel

private theorem test23 : ∀ l : Fin 128, checkM (readMask l 23) = true := by decide +kernel

private theorem test24 : ∀ l : Fin 128, checkM (readMask l 24) = true := by decide +kernel

private theorem test25 : ∀ l : Fin 128, checkM (readMask l 25) = true := by decide +kernel

private theorem test26 : ∀ l : Fin 128, checkM (readMask l 26) = true := by decide +kernel

private theorem test27 : ∀ l : Fin 128, checkM (readMask l 27) = true := by decide +kernel

private theorem test28 : ∀ l : Fin 128, checkM (readMask l 28) = true := by decide +kernel

private theorem test29 : ∀ l : Fin 128, checkM (readMask l 29) = true := by decide +kernel

private theorem test30 : ∀ l : Fin 128, checkM (readMask l 30) = true := by decide +kernel

private theorem test31 : ∀ l : Fin 128, checkM (readMask l 31) = true := by decide +kernel

private theorem test32 : ∀ l : Fin 128, checkM (readMask l 32) = true := by decide +kernel

private theorem test33 : ∀ l : Fin 128, checkM (readMask l 33) = true := by decide +kernel

private theorem test34 : ∀ l : Fin 128, checkM (readMask l 34) = true := by decide +kernel

private theorem test35 : ∀ l : Fin 128, checkM (readMask l 35) = true := by decide +kernel

private theorem test36 : ∀ l : Fin 128, checkM (readMask l 36) = true := by decide +kernel

private theorem test37 : ∀ l : Fin 128, checkM (readMask l 37) = true := by decide +kernel

private theorem test38 : ∀ l : Fin 128, checkM (readMask l 38) = true := by decide +kernel

private theorem test39 : ∀ l : Fin 128, checkM (readMask l 39) = true := by decide +kernel

private theorem test40 : ∀ l : Fin 128, checkM (readMask l 40) = true := by decide +kernel

private theorem test41 : ∀ l : Fin 128, checkM (readMask l 41) = true := by decide +kernel

private theorem test42 : ∀ l : Fin 128, checkM (readMask l 42) = true := by decide +kernel

private theorem test43 : ∀ l : Fin 128, checkM (readMask l 43) = true := by decide +kernel

private theorem test44 : ∀ l : Fin 128, checkM (readMask l 44) = true := by decide +kernel

private theorem test45 : ∀ l : Fin 128, checkM (readMask l 45) = true := by decide +kernel

private theorem test46 : ∀ l : Fin 128, checkM (readMask l 46) = true := by decide +kernel

private theorem test47 : ∀ l : Fin 128, checkM (readMask l 47) = true := by decide +kernel

private theorem test48 : ∀ l : Fin 128, checkM (readMask l 48) = true := by decide +kernel

private theorem test49 : ∀ l : Fin 128, checkM (readMask l 49) = true := by decide +kernel

private theorem test50 : ∀ l : Fin 128, checkM (readMask l 50) = true := by decide +kernel

private theorem test51 : ∀ l : Fin 128, checkM (readMask l 51) = true := by decide +kernel

private theorem test52 : ∀ l : Fin 128, checkM (readMask l 52) = true := by decide +kernel

private theorem test53 : ∀ l : Fin 128, checkM (readMask l 53) = true := by decide +kernel

private theorem test54 : ∀ l : Fin 128, checkM (readMask l 54) = true := by decide +kernel

private theorem test55 : ∀ l : Fin 128, checkM (readMask l 55) = true := by decide +kernel

private theorem test56 : ∀ l : Fin 128, checkM (readMask l 56) = true := by decide +kernel

private theorem test57 : ∀ l : Fin 128, checkM (readMask l 57) = true := by decide +kernel

private theorem test58 : ∀ l : Fin 128, checkM (readMask l 58) = true := by decide +kernel

private theorem test59 : ∀ l : Fin 128, checkM (readMask l 59) = true := by decide +kernel

private theorem test60 : ∀ l : Fin 128, checkM (readMask l 60) = true := by decide +kernel

private theorem test61 : ∀ l : Fin 128, checkM (readMask l 61) = true := by decide +kernel

private theorem test62 : ∀ l : Fin 128, checkM (readMask l 62) = true := by decide +kernel

private theorem test63 : ∀ l : Fin 128, checkM (readMask l 63) = true := by decide +kernel

private theorem allM (m : B) : checkM m = true := by
  obtain ⟨l, h, rfl⟩ := allB m; fin_cases h
  · exact test0 l
  · exact test1 l
  · exact test2 l
  · exact test3 l
  · exact test4 l
  · exact test5 l
  · exact test6 l
  · exact test7 l
  · exact test8 l
  · exact test9 l
  · exact test10 l
  · exact test11 l
  · exact test12 l
  · exact test13 l
  · exact test14 l
  · exact test15 l
  · exact test16 l
  · exact test17 l
  · exact test18 l
  · exact test19 l
  · exact test20 l
  · exact test21 l
  · exact test22 l
  · exact test23 l
  · exact test24 l
  · exact test25 l
  · exact test26 l
  · exact test27 l
  · exact test28 l
  · exact test29 l
  · exact test30 l
  · exact test31 l
  · exact test32 l
  · exact test33 l
  · exact test34 l
  · exact test35 l
  · exact test36 l
  · exact test37 l
  · exact test38 l
  · exact test39 l
  · exact test40 l
  · exact test41 l
  · exact test42 l
  · exact test43 l
  · exact test44 l
  · exact test45 l
  · exact test46 l
  · exact test47 l
  · exact test48 l
  · exact test49 l
  · exact test50 l
  · exact test51 l
  · exact test52 l
  · exact test53 l
  · exact test54 l
  · exact test55 l
  · exact test56 l
  · exact test57 l
  · exact test58 l
  · exact test59 l
  · exact test60 l
  · exact test61 l
  · exact test62 l
  · exact test63 l

private theorem vOK (m : B) : vs m = sig (unpack m) :=
  funext (fun i ↦ dOK m (i.val + 1))

private theorem same (A : Finset F) (h : A.card ≤ 6) :
    if A.card = 6 ∧ (sig A = profiles 0 ∨ sig A = profiles 1) then prog A = 0 ∨ prog A = 6
    else prog A = guess (key (sig A)) := by
  obtain ⟨m, rfl⟩ := bij.2 A; have a := (Bool.and_eq_true_iff.mp (allM m)).1
  unfold predB at a; rw [pcOK, vOK, pOK] at a; simp only [h, ↓reduceIte] at a;
  split_ifs at a ⊢ <;> simp_all

private theorem cardC (i a : Fin 2) :
    ((univ : Finset (Finset F)).filter
          (fun A ↦ A.card = 6 ∧ sig A = profiles i ∧ prog A = 6 * a.val)).card =
      (![26, 13] : Fin 2 → ℕ) a := by
  have h :
    ((univ : Finset (Finset F)).filter
        (fun A ↦ A.card = 6 ∧ sig A = profiles i ∧ prog A = 6 * a.val)) =
      (masks i a).image unpack := by
    ext A; obtain ⟨m, rfl⟩ := bij.2 A;
    have eq : m ∈ masks i a ↔ DQ i a m :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (allM m)).2 :
          ∀ i a : Fin 2, m ∈ masks i a ↔ DQ i a m)
        i a
    simp only [mem_filter, mem_univ, true_and, mem_image]; rw [← pcOK, ← vOK, ← pOK];
    change DQ i a m ↔ _; rw [← eq]; constructor
    · intro hm; exact ⟨m, hm, rfl⟩
    · rintro ⟨n, hn, ee⟩; exact bij.1 ee ▸ hn
  rw [h, card_image_of_injective _ bij.1];
  exact (by decide +kernel : ∀ i a : Fin 2, (masks i a).card = (![26, 13] : Fin 2 → ℕ) a) i a

private theorem fourier (A : Finset F) (ψ : AddChar F ℂ) :
    (Complex.normSq (∑ x ∈ A, ψ x) : ℂ) = ∑ t : F, (d A t : ℂ) * ψ t := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, ←
    sum_product' _ _ (fun x y : F ↦ ψ x * (starRingEnd ℂ) (ψ y))];
  let f : F × F → F := fun p ↦ p.1 - p.2
  have h (p : F × F) : ψ p.1 * (starRingEnd ℂ) (ψ p.2) = ψ (f p) := by
    rw [← ψ.map_neg_eq_conj, ← ψ.map_add_eq_mul]; simp [f, sub_eq_add_neg]
  simp_rw [h]; rw [← sum_fiberwise (A ×ˢ A) f (fun p ↦ ψ (f p))]; apply sum_congr rfl;
  intro t _
  have c : ((A ×ˢ A).filter (fun p ↦ f p = t)).card = d A t := by
    apply card_bij (fun p _ ↦ p.1)
    · intro ⟨a, b⟩ hab; obtain ⟨m, e⟩ := mem_filter.mp hab;
      obtain ⟨a0, b0⟩ := mem_product.mp m; change a - b = t at e;
      exact mem_filter.mpr ⟨a0, by simpa [← e] using b0⟩
    · intro ⟨a, b⟩ h ⟨c, d⟩ g eq; change a = c at eq; subst c; have x := (mem_filter.mp h).2;
      have y := (mem_filter.mp g).2; change a - b = t at x; change a - d = t at y;
      have ee : b = d := by linear_combination y - x
      rw [ee]
    · intro a ha; obtain ⟨x, y⟩ := mem_filter.mp ha;
      exact ⟨(a, a - t), mem_filter.mpr ⟨mem_product.mpr ⟨x, y⟩, by simp [f]⟩, rfl⟩
  calc
    _ = ∑ _p ∈ (A ×ˢ A).filter (fun p ↦ f p = t), ψ t := by
      apply sum_congr rfl; intro p hp
      rw [(mem_filter.mp hp).2]
    _ = _ := by simp [c]

/-- **Two difference profiles with distinct four-term progression counts modulo thirteen**

For $A\subseteq\mathbb F_{13}$ put $d_A(t)=|A\cap(A+t)|$ and $v(A)=(d_A(1),\ldots,d_A(6))$.
Count progressions $(a,a+h,a+2h,a+3h)$ with $h\ne0$ in both directions. At any fixed size
at most five, $v(A)$ determines this count. At size six exactly two profiles fail:
$(2,3,2,2,3,3)$ and $(3,2,3,3,2,2)$. For each, 26 sets have zero progressions and 13 have six.
For the first profile, $\{0,1,2,4,7,9\}$ and $\{0,1,3,5,7,8\}$ have zero and six.
They have equal Fourier magnitudes at every frequency: for each additive character $\psi$,
$|\sum_{x\in A}\psi(x)|^2=\sum_t d_A(t)\psi(t)$.

Source: Kannan Soundararajan, [Additive Combinatorics: Winter 2007](https://math.stanford.edu/~ksound/Notes.pdf#page=12),
“Fourier coefficients alone do not control four APs”, pp. 12–13. The notes give a quadratic
example. The exact profiles, counts, and equimodular examples at thirteen are derived here. -/
public theorem two_difference_profiles_separate_four_term_progression_counts_modulo_thirteen :
    let d (A : Finset (ZMod 13)) (t : ZMod 13) : ℕ := (A.filter (fun x ↦ x - t ∈ A)).card
    let sig (A : Finset (ZMod 13)) (i : Fin 6) : ℕ := d A (i.val + 1)
    let prog (A : Finset (ZMod 13)) : ℕ :=
      ∑ t ∈ (univ : Finset (ZMod 13)).erase 0,
        (A.filter (fun x ↦ x - t ∈ A ∧ x - 2 * t ∈ A ∧ x - 3 * t ∈ A)).card
    let profiles : Fin 2 → Fin 6 → ℕ := ![![2, 3, 2, 2, 3, 3], ![3, 2, 3, 3, 2, 2]]
    let witness : Fin 2 → Finset (ZMod 13) := ![{0, 1, 2, 4, 7, 9}, {0, 1, 3, 5, 7, 8}]
    (∀ A B : Finset (ZMod 13),
        A.card = B.card →
          A.card ≤ 6 →
            sig A = sig B →
              prog A ≠ prog B →
                A.card = 6 ∧
                  (sig A = profiles 0 ∨ sig A = profiles 1) ∧
                    ((prog A = 0 ∧ prog B = 6) ∨ (prog A = 6 ∧ prog B = 0))) ∧
      (∀ i a : Fin 2,
          ((univ : Finset (Finset (ZMod 13))).filter
                (fun A ↦ A.card = 6 ∧ sig A = profiles i ∧ prog A = 6 * a.val)).card =
            (![26, 13] : Fin 2 → ℕ) a) ∧
        (∀ t : ZMod 13, d (witness 0) t = d (witness 1) t) ∧
          prog (witness 0) = 0 ∧
            prog (witness 1) = 6 ∧
              (∀ A : Finset (ZMod 13),
                  ∀ ψ : AddChar (ZMod 13) ℂ,
                    (Complex.normSq (∑ x ∈ A, ψ x) : ℂ) = ∑ t : ZMod 13, (d A t : ℂ) * ψ t) ∧
                ∀ ψ : AddChar (ZMod 13) ℂ, ‖∑ x ∈ witness 0, ψ x‖ = ‖∑ x ∈ witness 1, ψ x‖ := by
  intro d sig prog profiles witness
  have raw :
    ∀ t : F,
      MetaMathlibExt.d (MetaMathlibExt.witness 0) t =
        MetaMathlibExt.d (MetaMathlibExt.witness 1) t :=
    by decide +kernel
  refine ⟨?_, cardC, raw, by decide +kernel, by decide +kernel, fourier, ?_⟩
  · intro A B eq ha sigEq diff; have a := same A ha; have b := same B (eq ▸ ha);
    change MetaMathlibExt.sig A = MetaMathlibExt.sig B at sigEq;
    change MetaMathlibExt.prog A ≠ MetaMathlibExt.prog B at diff; rw [← eq, ← sigEq] at b;
    split_ifs at a b with cond
    · exact
        ⟨cond.1, cond.2, by
          change
            (MetaMathlibExt.prog A = 0 ∧ MetaMathlibExt.prog B = 6) ∨
              (MetaMathlibExt.prog A = 6 ∧ MetaMathlibExt.prog B = 0);
          omega⟩
    · exact False.elim (diff (a.trans b.symm))
  · intro ψ; have a := fourier (MetaMathlibExt.witness 0) ψ;
    have b := fourier (MetaMathlibExt.witness 1) ψ; simp_rw [raw] at a;
    have e :
      Complex.normSq (∑ x ∈ MetaMathlibExt.witness 0, ψ x) =
        Complex.normSq (∑ x ∈ MetaMathlibExt.witness 1, ψ x) :=
      by exact_mod_cast a.trans b.symm
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at e;
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

end MetaMathlibExt
