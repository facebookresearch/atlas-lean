/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.ResidueClass
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace MetaMathlibExt

private lemma class_count (N r : ℕ) (hr : r % 4 = r) :
    Nat.primeCountingMod N 4 r=Nat.count (fun p ↦ p.Prime ∧ p%4=r) (N+1) := by
  rw [Nat.primeCountingMod_eq_card_filter_range,Nat.count_eq_card_filter_range]
  simp only [Nat.ModEq,hr]
private def basePrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
   43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private def keep (n : ℕ) : Bool := decide (2≤n) && basePrimes.all (fun p ↦ p==n || n % p != 0)
private lemma keep_ok (n : ℕ) (h : n ≤ 10000) : keep n ↔ n.Prime := by
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨lo,r⟩; by_contra np
    have fac := Nat.minFac_prime (by omega : n≠1)
    have bound := Nat.minFac_sq_le_self (by omega : 0<n) np
    have lt : n.minFac<101 := by nlinarith
    have mem := (by decide +kernel : ∀ p : Fin 101, p.val.Prime → p.val∈basePrimes) ⟨_,lt⟩ fac
    rcases r _ mem with eq|ne
    · exact np (eq ▸ fac)
    · exact ne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp; refine ⟨hp.two_le,fun q hq ↦ ?_⟩
    have qq := (by decide +kernel : ∀ q ∈ basePrimes, Nat.Prime q) q hq
    by_cases d : q∣n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qq hp).mp d)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp d)
private abbrev Triple := ℕ × ℕ × ℕ
private def score (n : ℕ) : Triple := if keep n then
  (1,if n%4=1 then 1 else 0,if n%4=3 then 1 else 0) else 0
private def tally (f : ℕ → Triple) : ℕ → Triple
  | 0 => 0
  | n+1 => tally f n + f n
private lemma plus (f : ℕ → Triple) (a b : ℕ) :
    tally f (a+b)=tally f a+tally (fun n ↦ f (a+n)) b := by
  induction b with
  | zero => simp [tally]
  | succ b ih => rw [Nat.add_succ,tally,tally,ih,add_assoc]
private def block (i : ℕ) := tally (fun n ↦ score (100*i+n)) 100
private def tiles : ℕ → Triple
  | 0 => 0
  | n+1 => tiles n+block n
private lemma tiles_ok (b : ℕ) : tally score (100*b)=tiles b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ,plus,ih]; rfl
private lemma actual (n : ℕ) (hn : n ≤ 10001) : tally score n =
    (Nat.count Nat.Prime n, Nat.count (fun p ↦ p.Prime ∧ p%4=1) n,
      Nat.count (fun p ↦ p.Prime ∧ p%4=3) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,ih (by omega)]; simp only [Nat.count_succ,score,keep_ok n (by omega)]
    by_cases p : n.Prime <;> by_cases a : n%4=1 <;> by_cases b : n%4=3 <;> simp [p,a,b,Prod.add_def]
private lemma row0 : block 0=(25,11,13) := by decide +kernel
private lemma row1 : block 1=(21,10,11) := by decide +kernel
private lemma row2 : block 2=(16,8,8) := by decide +kernel
private lemma row3 : block 3=(16,8,8) := by decide +kernel
private lemma row4 : block 4=(17,7,10) := by decide +kernel
private lemma row5 : block 5=(14,7,7) := by decide +kernel
private lemma row6 : block 6=(16,8,8) := by decide +kernel
private lemma row7 : block 7=(14,8,6) := by decide +kernel
private lemma row8 : block 8=(15,7,8) := by decide +kernel
private lemma row9 : block 9=(14,6,8) := by decide +kernel
private lemma row10 : block 10=(16,9,7) := by decide +kernel
private lemma row11 : block 11=(12,6,6) := by decide +kernel
private lemma row12 : block 12=(15,9,6) := by decide +kernel
private lemma row13 : block 13=(11,5,6) := by decide +kernel
private lemma row14 : block 14=(17,7,10) := by decide +kernel
private lemma row15 : block 15=(12,3,9) := by decide +kernel
private lemma row16 : block 16=(15,9,6) := by decide +kernel
private lemma row17 : block 17=(12,7,5) := by decide +kernel
private lemma row18 : block 18=(12,5,7) := by decide +kernel
private lemma row19 : block 19=(13,7,6) := by decide +kernel
private lemma row20 : block 20=(14,6,8) := by decide +kernel
private lemma row21 : block 21=(10,6,4) := by decide +kernel
private lemma row22 : block 22=(15,8,7) := by decide +kernel
private lemma row23 : block 23=(15,8,7) := by decide +kernel
private lemma row24 : block 24=(10,5,5) := by decide +kernel
private lemma row25 : block 25=(11,4,7) := by decide +kernel
private lemma row26 : block 26=(15,8,7) := by decide +kernel
private lemma row27 : block 27=(14,8,6) := by decide +kernel
private lemma row28 : block 28=(12,6,6) := by decide +kernel
private lemma row29 : block 29=(11,5,6) := by decide +kernel
private lemma row30 : block 30=(12,6,6) := by decide +kernel
private lemma row31 : block 31=(10,5,5) := by decide +kernel
private lemma row32 : block 32=(11,6,5) := by decide +kernel
private lemma row33 : block 33=(15,6,9) := by decide +kernel
private lemma row34 : block 34=(11,6,5) := by decide +kernel
private lemma row35 : block 35=(14,7,7) := by decide +kernel
private lemma row36 : block 36=(13,6,7) := by decide +kernel
private lemma row37 : block 37=(12,7,5) := by decide +kernel
private lemma row38 : block 38=(11,6,5) := by decide +kernel
private lemma row39 : block 39=(11,3,8) := by decide +kernel
private lemma row40 : block 40=(15,7,8) := by decide +kernel
private lemma row41 : block 41=(9,5,4) := by decide +kernel
private lemma row42 : block 42=(16,9,7) := by decide +kernel
private lemma row43 : block 43=(9,5,4) := by decide +kernel
private lemma row44 : block 44=(11,6,5) := by decide +kernel
private lemma row45 : block 45=(12,5,7) := by decide +kernel
private lemma row46 : block 46=(12,5,7) := by decide +kernel
private lemma row47 : block 47=(12,5,7) := by decide +kernel
private lemma row48 : block 48=(8,6,2) := by decide +kernel
private lemma row49 : block 49=(15,7,8) := by decide +kernel
private lemma row50 : block 50=(12,4,8) := by decide +kernel
private lemma row51 : block 51=(11,5,6) := by decide +kernel
private lemma row52 : block 52=(10,7,3) := by decide +kernel
private lemma row53 : block 53=(10,4,6) := by decide +kernel
private lemma row54 : block 54=(13,6,7) := by decide +kernel
private lemma row55 : block 55=(13,6,7) := by decide +kernel
private lemma row56 : block 56=(12,6,6) := by decide +kernel
private lemma row57 : block 57=(10,5,5) := by decide +kernel
private lemma row58 : block 58=(16,9,7) := by decide +kernel
private lemma row59 : block 59=(7,2,5) := by decide +kernel
private lemma row60 : block 60=(12,5,7) := by decide +kernel
private lemma row61 : block 61=(11,6,5) := by decide +kernel
private lemma row62 : block 62=(13,6,7) := by decide +kernel
private lemma row63 : block 63=(15,9,6) := by decide +kernel
private lemma row64 : block 64=(8,5,3) := by decide +kernel
private lemma row65 : block 65=(11,6,5) := by decide +kernel
private lemma row66 : block 66=(10,5,5) := by decide +kernel
private lemma row67 : block 67=(12,7,5) := by decide +kernel
private lemma row68 : block 68=(12,5,7) := by decide +kernel
private lemma row69 : block 69=(13,5,8) := by decide +kernel
private lemma row70 : block 70=(9,4,5) := by decide +kernel
private lemma row71 : block 71=(10,5,5) := by decide +kernel
private lemma row72 : block 72=(11,5,6) := by decide +kernel
private lemma row73 : block 73=(9,6,3) := by decide +kernel
private lemma row74 : block 74=(11,6,5) := by decide +kernel
private lemma row75 : block 75=(15,9,6) := by decide +kernel
private lemma row76 : block 76=(12,5,7) := by decide +kernel
private lemma row77 : block 77=(10,6,4) := by decide +kernel
private lemma row78 : block 78=(10,6,4) := by decide +kernel
private lemma row79 : block 79=(10,5,5) := by decide +kernel
private lemma row80 : block 80=(11,7,4) := by decide +kernel
private lemma row81 : block 81=(10,3,7) := by decide +kernel
private lemma row82 : block 82=(14,8,6) := by decide +kernel
private lemma row83 : block 83=(9,6,3) := by decide +kernel
private lemma row84 : block 84=(8,2,6) := by decide +kernel
private lemma row85 : block 85=(12,7,5) := by decide +kernel
private lemma row86 : block 86=(13,8,5) := by decide +kernel
private lemma row87 : block 87=(11,5,6) := by decide +kernel
private lemma row88 : block 88=(13,5,8) := by decide +kernel
private lemma row89 : block 89=(9,4,5) := by decide +kernel
private lemma row90 : block 90=(11,5,6) := by decide +kernel
private lemma row91 : block 91=(12,7,5) := by decide +kernel
private lemma row92 : block 92=(11,7,4) := by decide +kernel
private lemma row93 : block 93=(11,5,6) := by decide +kernel
private lemma row94 : block 94=(15,7,8) := by decide +kernel
private lemma row95 : block 95=(7,2,5) := by decide +kernel
private lemma row96 : block 96=(13,8,5) := by decide +kernel
private lemma row97 : block 97=(11,5,6) := by decide +kernel
private lemma row98 : block 98=(12,4,8) := by decide +kernel
private lemma row99 : block 99=(9,5,4) := by decide +kernel
private lemma step (i j : ℕ) (h : j = i + 1) (s t : Triple) (hs : tiles i = s) (ht : block i = t) :
    tiles j=s+t := by rw [h,tiles,hs,ht]
private lemma span0 : tiles 0=(0,0,0) := rfl
private lemma span1 : tiles 1=(25, 11, 13) :=
  (step 0 1 rfl (0, 0, 0) (25, 11, 13) span0 row0).trans (by decide)
private lemma span2 : tiles 2=(46, 21, 24) :=
  (step 1 2 rfl (25, 11, 13) (21, 10, 11) span1 row1).trans (by decide)
private lemma span3 : tiles 3=(62, 29, 32) :=
  (step 2 3 rfl (46, 21, 24) (16, 8, 8) span2 row2).trans (by decide)
private lemma span4 : tiles 4=(78, 37, 40) :=
  (step 3 4 rfl (62, 29, 32) (16, 8, 8) span3 row3).trans (by decide)
private lemma span5 : tiles 5=(95, 44, 50) :=
  (step 4 5 rfl (78, 37, 40) (17, 7, 10) span4 row4).trans (by decide)
private lemma span6 : tiles 6=(109, 51, 57) :=
  (step 5 6 rfl (95, 44, 50) (14, 7, 7) span5 row5).trans (by decide)
private lemma span7 : tiles 7=(125, 59, 65) :=
  (step 6 7 rfl (109, 51, 57) (16, 8, 8) span6 row6).trans (by decide)
private lemma span8 : tiles 8=(139, 67, 71) :=
  (step 7 8 rfl (125, 59, 65) (14, 8, 6) span7 row7).trans (by decide)
private lemma span9 : tiles 9=(154, 74, 79) :=
  (step 8 9 rfl (139, 67, 71) (15, 7, 8) span8 row8).trans (by decide)
private lemma span10 : tiles 10=(168, 80, 87) :=
  (step 9 10 rfl (154, 74, 79) (14, 6, 8) span9 row9).trans (by decide)
private lemma span11 : tiles 11=(184, 89, 94) :=
  (step 10 11 rfl (168, 80, 87) (16, 9, 7) span10 row10).trans (by decide)
private lemma span12 : tiles 12=(196, 95, 100) :=
  (step 11 12 rfl (184, 89, 94) (12, 6, 6) span11 row11).trans (by decide)
private lemma span13 : tiles 13=(211, 104, 106) :=
  (step 12 13 rfl (196, 95, 100) (15, 9, 6) span12 row12).trans (by decide)
private lemma span14 : tiles 14=(222, 109, 112) :=
  (step 13 14 rfl (211, 104, 106) (11, 5, 6) span13 row13).trans (by decide)
private lemma span15 : tiles 15=(239, 116, 122) :=
  (step 14 15 rfl (222, 109, 112) (17, 7, 10) span14 row14).trans (by decide)
private lemma span16 : tiles 16=(251, 119, 131) :=
  (step 15 16 rfl (239, 116, 122) (12, 3, 9) span15 row15).trans (by decide)
private lemma span17 : tiles 17=(266, 128, 137) :=
  (step 16 17 rfl (251, 119, 131) (15, 9, 6) span16 row16).trans (by decide)
private lemma span18 : tiles 18=(278, 135, 142) :=
  (step 17 18 rfl (266, 128, 137) (12, 7, 5) span17 row17).trans (by decide)
private lemma span19 : tiles 19=(290, 140, 149) :=
  (step 18 19 rfl (278, 135, 142) (12, 5, 7) span18 row18).trans (by decide)
private lemma span20 : tiles 20=(303, 147, 155) :=
  (step 19 20 rfl (290, 140, 149) (13, 7, 6) span19 row19).trans (by decide)
private lemma span21 : tiles 21=(317, 153, 163) :=
  (step 20 21 rfl (303, 147, 155) (14, 6, 8) span20 row20).trans (by decide)
private lemma span22 : tiles 22=(327, 159, 167) :=
  (step 21 22 rfl (317, 153, 163) (10, 6, 4) span21 row21).trans (by decide)
private lemma span23 : tiles 23=(342, 167, 174) :=
  (step 22 23 rfl (327, 159, 167) (15, 8, 7) span22 row22).trans (by decide)
private lemma span24 : tiles 24=(357, 175, 181) :=
  (step 23 24 rfl (342, 167, 174) (15, 8, 7) span23 row23).trans (by decide)
private lemma span25 : tiles 25=(367, 180, 186) :=
  (step 24 25 rfl (357, 175, 181) (10, 5, 5) span24 row24).trans (by decide)
private lemma span26 : tiles 26=(378, 184, 193) :=
  (step 25 26 rfl (367, 180, 186) (11, 4, 7) span25 row25).trans (by decide)
private lemma span27 : tiles 27=(393, 192, 200) :=
  (step 26 27 rfl (378, 184, 193) (15, 8, 7) span26 row26).trans (by decide)
private lemma span28 : tiles 28=(407, 200, 206) :=
  (step 27 28 rfl (393, 192, 200) (14, 8, 6) span27 row27).trans (by decide)
private lemma span29 : tiles 29=(419, 206, 212) :=
  (step 28 29 rfl (407, 200, 206) (12, 6, 6) span28 row28).trans (by decide)
private lemma span30 : tiles 30=(430, 211, 218) :=
  (step 29 30 rfl (419, 206, 212) (11, 5, 6) span29 row29).trans (by decide)
private lemma span31 : tiles 31=(442, 217, 224) :=
  (step 30 31 rfl (430, 211, 218) (12, 6, 6) span30 row30).trans (by decide)
private lemma span32 : tiles 32=(452, 222, 229) :=
  (step 31 32 rfl (442, 217, 224) (10, 5, 5) span31 row31).trans (by decide)
private lemma span33 : tiles 33=(463, 228, 234) :=
  (step 32 33 rfl (452, 222, 229) (11, 6, 5) span32 row32).trans (by decide)
private lemma span34 : tiles 34=(478, 234, 243) :=
  (step 33 34 rfl (463, 228, 234) (15, 6, 9) span33 row33).trans (by decide)
private lemma span35 : tiles 35=(489, 240, 248) :=
  (step 34 35 rfl (478, 234, 243) (11, 6, 5) span34 row34).trans (by decide)
private lemma span36 : tiles 36=(503, 247, 255) :=
  (step 35 36 rfl (489, 240, 248) (14, 7, 7) span35 row35).trans (by decide)
private lemma span37 : tiles 37=(516, 253, 262) :=
  (step 36 37 rfl (503, 247, 255) (13, 6, 7) span36 row36).trans (by decide)
private lemma span38 : tiles 38=(528, 260, 267) :=
  (step 37 38 rfl (516, 253, 262) (12, 7, 5) span37 row37).trans (by decide)
private lemma span39 : tiles 39=(539, 266, 272) :=
  (step 38 39 rfl (528, 260, 267) (11, 6, 5) span38 row38).trans (by decide)
private lemma span40 : tiles 40=(550, 269, 280) :=
  (step 39 40 rfl (539, 266, 272) (11, 3, 8) span39 row39).trans (by decide)
private lemma span41 : tiles 41=(565, 276, 288) :=
  (step 40 41 rfl (550, 269, 280) (15, 7, 8) span40 row40).trans (by decide)
private lemma span42 : tiles 42=(574, 281, 292) :=
  (step 41 42 rfl (565, 276, 288) (9, 5, 4) span41 row41).trans (by decide)
private lemma span43 : tiles 43=(590, 290, 299) :=
  (step 42 43 rfl (574, 281, 292) (16, 9, 7) span42 row42).trans (by decide)
private lemma span44 : tiles 44=(599, 295, 303) :=
  (step 43 44 rfl (590, 290, 299) (9, 5, 4) span43 row43).trans (by decide)
private lemma span45 : tiles 45=(610, 301, 308) :=
  (step 44 45 rfl (599, 295, 303) (11, 6, 5) span44 row44).trans (by decide)
private lemma span46 : tiles 46=(622, 306, 315) :=
  (step 45 46 rfl (610, 301, 308) (12, 5, 7) span45 row45).trans (by decide)
private lemma span47 : tiles 47=(634, 311, 322) :=
  (step 46 47 rfl (622, 306, 315) (12, 5, 7) span46 row46).trans (by decide)
private lemma span48 : tiles 48=(646, 316, 329) :=
  (step 47 48 rfl (634, 311, 322) (12, 5, 7) span47 row47).trans (by decide)
private lemma span49 : tiles 49=(654, 322, 331) :=
  (step 48 49 rfl (646, 316, 329) (8, 6, 2) span48 row48).trans (by decide)
private lemma span50 : tiles 50=(669, 329, 339) :=
  (step 49 50 rfl (654, 322, 331) (15, 7, 8) span49 row49).trans (by decide)
private lemma span51 : tiles 51=(681, 333, 347) :=
  (step 50 51 rfl (669, 329, 339) (12, 4, 8) span50 row50).trans (by decide)
private lemma span52 : tiles 52=(692, 338, 353) :=
  (step 51 52 rfl (681, 333, 347) (11, 5, 6) span51 row51).trans (by decide)
private lemma span53 : tiles 53=(702, 345, 356) :=
  (step 52 53 rfl (692, 338, 353) (10, 7, 3) span52 row52).trans (by decide)
private lemma span54 : tiles 54=(712, 349, 362) :=
  (step 53 54 rfl (702, 345, 356) (10, 4, 6) span53 row53).trans (by decide)
private lemma span55 : tiles 55=(725, 355, 369) :=
  (step 54 55 rfl (712, 349, 362) (13, 6, 7) span54 row54).trans (by decide)
private lemma span56 : tiles 56=(738, 361, 376) :=
  (step 55 56 rfl (725, 355, 369) (13, 6, 7) span55 row55).trans (by decide)
private lemma span57 : tiles 57=(750, 367, 382) :=
  (step 56 57 rfl (738, 361, 376) (12, 6, 6) span56 row56).trans (by decide)
private lemma span58 : tiles 58=(760, 372, 387) :=
  (step 57 58 rfl (750, 367, 382) (10, 5, 5) span57 row57).trans (by decide)
private lemma span59 : tiles 59=(776, 381, 394) :=
  (step 58 59 rfl (760, 372, 387) (16, 9, 7) span58 row58).trans (by decide)
private lemma span60 : tiles 60=(783, 383, 399) :=
  (step 59 60 rfl (776, 381, 394) (7, 2, 5) span59 row59).trans (by decide)
private lemma span61 : tiles 61=(795, 388, 406) :=
  (step 60 61 rfl (783, 383, 399) (12, 5, 7) span60 row60).trans (by decide)
private lemma span62 : tiles 62=(806, 394, 411) :=
  (step 61 62 rfl (795, 388, 406) (11, 6, 5) span61 row61).trans (by decide)
private lemma span63 : tiles 63=(819, 400, 418) :=
  (step 62 63 rfl (806, 394, 411) (13, 6, 7) span62 row62).trans (by decide)
private lemma span64 : tiles 64=(834, 409, 424) :=
  (step 63 64 rfl (819, 400, 418) (15, 9, 6) span63 row63).trans (by decide)
private lemma span65 : tiles 65=(842, 414, 427) :=
  (step 64 65 rfl (834, 409, 424) (8, 5, 3) span64 row64).trans (by decide)
private lemma span66 : tiles 66=(853, 420, 432) :=
  (step 65 66 rfl (842, 414, 427) (11, 6, 5) span65 row65).trans (by decide)
private lemma span67 : tiles 67=(863, 425, 437) :=
  (step 66 67 rfl (853, 420, 432) (10, 5, 5) span66 row66).trans (by decide)
private lemma span68 : tiles 68=(875, 432, 442) :=
  (step 67 68 rfl (863, 425, 437) (12, 7, 5) span67 row67).trans (by decide)
private lemma span69 : tiles 69=(887, 437, 449) :=
  (step 68 69 rfl (875, 432, 442) (12, 5, 7) span68 row68).trans (by decide)
private lemma span70 : tiles 70=(900, 442, 457) :=
  (step 69 70 rfl (887, 437, 449) (13, 5, 8) span69 row69).trans (by decide)
private lemma span71 : tiles 71=(909, 446, 462) :=
  (step 70 71 rfl (900, 442, 457) (9, 4, 5) span70 row70).trans (by decide)
private lemma span72 : tiles 72=(919, 451, 467) :=
  (step 71 72 rfl (909, 446, 462) (10, 5, 5) span71 row71).trans (by decide)
private lemma span73 : tiles 73=(930, 456, 473) :=
  (step 72 73 rfl (919, 451, 467) (11, 5, 6) span72 row72).trans (by decide)
private lemma span74 : tiles 74=(939, 462, 476) :=
  (step 73 74 rfl (930, 456, 473) (9, 6, 3) span73 row73).trans (by decide)
private lemma span75 : tiles 75=(950, 468, 481) :=
  (step 74 75 rfl (939, 462, 476) (11, 6, 5) span74 row74).trans (by decide)
private lemma span76 : tiles 76=(965, 477, 487) :=
  (step 75 76 rfl (950, 468, 481) (15, 9, 6) span75 row75).trans (by decide)
private lemma span77 : tiles 77=(977, 482, 494) :=
  (step 76 77 rfl (965, 477, 487) (12, 5, 7) span76 row76).trans (by decide)
private lemma span78 : tiles 78=(987, 488, 498) :=
  (step 77 78 rfl (977, 482, 494) (10, 6, 4) span77 row77).trans (by decide)
private lemma span79 : tiles 79=(997, 494, 502) :=
  (step 78 79 rfl (987, 488, 498) (10, 6, 4) span78 row78).trans (by decide)
private lemma span80 : tiles 80=(1007, 499, 507) :=
  (step 79 80 rfl (997, 494, 502) (10, 5, 5) span79 row79).trans (by decide)
private lemma span81 : tiles 81=(1018, 506, 511) :=
  (step 80 81 rfl (1007, 499, 507) (11, 7, 4) span80 row80).trans (by decide)
private lemma span82 : tiles 82=(1028, 509, 518) :=
  (step 81 82 rfl (1018, 506, 511) (10, 3, 7) span81 row81).trans (by decide)
private lemma span83 : tiles 83=(1042, 517, 524) :=
  (step 82 83 rfl (1028, 509, 518) (14, 8, 6) span82 row82).trans (by decide)
private lemma span84 : tiles 84=(1051, 523, 527) :=
  (step 83 84 rfl (1042, 517, 524) (9, 6, 3) span83 row83).trans (by decide)
private lemma span85 : tiles 85=(1059, 525, 533) :=
  (step 84 85 rfl (1051, 523, 527) (8, 2, 6) span84 row84).trans (by decide)
private lemma span86 : tiles 86=(1071, 532, 538) :=
  (step 85 86 rfl (1059, 525, 533) (12, 7, 5) span85 row85).trans (by decide)
private lemma span87 : tiles 87=(1084, 540, 543) :=
  (step 86 87 rfl (1071, 532, 538) (13, 8, 5) span86 row86).trans (by decide)
private lemma span88 : tiles 88=(1095, 545, 549) :=
  (step 87 88 rfl (1084, 540, 543) (11, 5, 6) span87 row87).trans (by decide)
private lemma span89 : tiles 89=(1108, 550, 557) :=
  (step 88 89 rfl (1095, 545, 549) (13, 5, 8) span88 row88).trans (by decide)
private lemma span90 : tiles 90=(1117, 554, 562) :=
  (step 89 90 rfl (1108, 550, 557) (9, 4, 5) span89 row89).trans (by decide)
private lemma span91 : tiles 91=(1128, 559, 568) :=
  (step 90 91 rfl (1117, 554, 562) (11, 5, 6) span90 row90).trans (by decide)
private lemma span92 : tiles 92=(1140, 566, 573) :=
  (step 91 92 rfl (1128, 559, 568) (12, 7, 5) span91 row91).trans (by decide)
private lemma span93 : tiles 93=(1151, 573, 577) :=
  (step 92 93 rfl (1140, 566, 573) (11, 7, 4) span92 row92).trans (by decide)
private lemma span94 : tiles 94=(1162, 578, 583) :=
  (step 93 94 rfl (1151, 573, 577) (11, 5, 6) span93 row93).trans (by decide)
private lemma span95 : tiles 95=(1177, 585, 591) :=
  (step 94 95 rfl (1162, 578, 583) (15, 7, 8) span94 row94).trans (by decide)
private lemma span96 : tiles 96=(1184, 587, 596) :=
  (step 95 96 rfl (1177, 585, 591) (7, 2, 5) span95 row95).trans (by decide)
private lemma span97 : tiles 97=(1197, 595, 601) :=
  (step 96 97 rfl (1184, 587, 596) (13, 8, 5) span96 row96).trans (by decide)
private lemma span98 : tiles 98=(1208, 600, 607) :=
  (step 97 98 rfl (1197, 595, 601) (11, 5, 6) span97 row97).trans (by decide)
private lemma span99 : tiles 99=(1220, 604, 615) :=
  (step 98 99 rfl (1208, 600, 607) (12, 4, 8) span98 row98).trans (by decide)
private lemma span100 : tiles 100=(1229, 609, 619) :=
  (step 99 100 rfl (1220, 604, 615) (9, 5, 4) span99 row99).trans (by decide)
private lemma counts (b : ℕ) (hb : 100 * b ≤ 10000) (endpt : score (100 * b) = 0) :
    (Nat.primeCounting (100*b),Nat.primeCountingMod (100*b) 4 1,Nat.primeCountingMod (100*b) 4 3)=
      tiles b := by
  rw [class_count _ 1 rfl,class_count _ 3 rfl]
  have h := actual (100*b+1) (by omega); rw [tally,tiles_ok,endpt,add_zero] at h; exact h.symm
private lemma error : (143.2637:ℝ) < 1229-10000/Real.log 10000 ∧
    1229-10000/Real.log 10000 < 143.2639 := by
  have eq : Real.log 10000=4*(Real.log 2+Real.log 5) := by
    rw [show (10000:ℝ)=10^4 by norm_num,Real.log_pow,Real.log_ten_eq]; norm_num
  have lo := Real.log_two_gt_d9; have hi := Real.log_two_lt_d9
  have lo5 := Real.log_five_gt_d9; have hi5 := Real.log_five_lt_d9
  have pos : 0<Real.log 10000 := Real.log_pos (by norm_num)
  have left : (10000:ℝ)/Real.log 10000 < 1229-143.2637 :=
    (div_lt_iff₀ pos).mpr (by rw [eq]; linarith)
  have right : 1229-143.2639 < (10000:ℝ)/Real.log 10000 :=
    (lt_div_iff₀ pos).mpr (by rw [eq]; linarith)
  constructor <;> linarith

/-- **Prime counts at ten thousand and the error of the logarithmic estimate.**
There are 1229 primes through ten thousand: 609 are one modulo four, 619 are three modulo
four, and the remaining prime is two. The estimate $x/\log x$ at $x=10^4$ is too small by between
143.2637 and 143.2639. Relative to the true count that is between 11.65 and 11.66 percent. Through
$100$ there are $25$ primes, $11$ of them one and $13$ three modulo four; through $1000$ there are
$168$, with $80$ and $87$.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §1.3, Exercises 1.5 and 1.7(a–b), p. 19,
<https://wstein.org/ent/ent.pdf#page=26>. The finite counts and rigorous enclosures are derived. -/
public theorem prime_counts_at_ten_thousand_and_log_estimate :
    (Nat.primeCounting 100,Nat.primeCountingMod 100 4 1,Nat.primeCountingMod 100 4 3)=(25,11,13) ∧
    (Nat.primeCounting 1000,Nat.primeCountingMod 1000 4 1,Nat.primeCountingMod 1000 4 3)=
      (168,80,87) ∧
    (Nat.primeCounting 10000,Nat.primeCountingMod 10000 4 1,Nat.primeCountingMod 10000 4 3)=
      (1229,609,619) ∧
    let e : ℝ := Nat.primeCounting 10000-(10000:ℝ)/Real.log 10000
    143.2637<e ∧ e<143.2639 ∧ 11.65<100*e/Nat.primeCounting 10000 ∧
      100*e/Nat.primeCounting 10000<11.66 := by
  have h := (counts 100 (by decide) (by decide +kernel)).trans span100
  refine ⟨(counts 1 (by decide) (by decide +kernel)).trans span1,
    (counts 10 (by decide) (by decide +kernel)).trans span10,h,?_⟩
  have projection (x a y b c z : ℕ) (e : (x,a,y)=(b,c,z)) : x=b := congrArg Prod.fst e
  have eq := projection (Nat.primeCounting 10000) _ _ 1229 _ _ h
  dsimp only; rw [eq]; push_cast; have ⟨l,r⟩ := error; exact ⟨l,r,by linarith,by linarith⟩

end MetaMathlibExt
