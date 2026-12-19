/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.SupersingularJSet
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Classify equal class numbers after interchanging prime discriminant and Eichler level -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def p (i : Fin 95) : ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
      89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
      181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
      277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
      383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
      487, 491, 499]
    i

private noncomputable def f (i : Fin 95) : ℤ :=
  (p i : ℤ) - 3 * ((ModularCurve.nuTwo (p i) : ℤ) - 1) -
    4 * ((ModularCurve.nuThree (p i) : ℤ) - 1)

private noncomputable def valC (i j : Fin 95) : ℚ :=
  ((p i : ℚ) - 1) * ((p j : ℚ) + 1) / 12 +
      (2 - (ModularCurve.nuTwo (p i) : ℚ)) * (ModularCurve.nuTwo (p j) : ℚ) / 4 +
    (2 - (ModularCurve.nuThree (p i) : ℚ)) * (ModularCurve.nuThree (p j) : ℚ) / 3

private noncomputable def fib (i : Fin 95) : Finset (Fin 95) :=
  Finset.univ.filter (fun j ↦ f j = f i)

private def primeset (s : Finset (Fin 95)) : Finset ℕ :=
  s.image p

private theorem primesC : ∀ i : Fin 95, (p i).Prime := by decide +kernel

private theorem r2 (n : ℕ) [NeZero n] :
    ModularCurve.nuTwo n =
      ((Finset.univ : Finset (ZMod n)).filter (fun x ↦ x ^ 2 + 1 = 0)).card :=
  by unfold ModularCurve.nuTwo; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem r3 (n : ℕ) [NeZero n] :
    ModularCurve.nuThree n =
      ((Finset.univ : Finset (ZMod n)).filter (fun x ↦ x ^ 2 + x + 1 = 0)).card :=
  by unfold ModularCurve.nuThree; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private def aa : Array ℕ :=
  #[1, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 2, 2, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2,
    0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2,
    0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0,
    0, 0, 0, 0, 0]

private def bb : Array ℕ :=
  #[0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0,
    2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0,
    2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 2,
    0, 0, 2, 0, 2]

private def a (i : Fin 95) : ℕ :=
  aa[i.val]!

private def b (i : Fin 95) : ℕ :=
  bb[i.val]!

private theorem leaves0 : ModularCurve.nuTwo (p 0) = a 0 ∧ ModularCurve.nuThree (p 0) = b 0 :=
  by change ModularCurve.nuTwo 2 = _ ∧ ModularCurve.nuThree 2 = _; rw [r2, r3]; decide +kernel

private theorem leaves1 : ModularCurve.nuTwo (p 1) = a 1 ∧ ModularCurve.nuThree (p 1) = b 1 :=
  by change ModularCurve.nuTwo 3 = _ ∧ ModularCurve.nuThree 3 = _; rw [r2, r3]; decide +kernel

private theorem leaves2 : ModularCurve.nuTwo (p 2) = a 2 ∧ ModularCurve.nuThree (p 2) = b 2 :=
  by change ModularCurve.nuTwo 5 = _ ∧ ModularCurve.nuThree 5 = _; rw [r2, r3]; decide +kernel

private theorem leaves3 : ModularCurve.nuTwo (p 3) = a 3 ∧ ModularCurve.nuThree (p 3) = b 3 :=
  by change ModularCurve.nuTwo 7 = _ ∧ ModularCurve.nuThree 7 = _; rw [r2, r3]; decide +kernel

private theorem leaves4 : ModularCurve.nuTwo (p 4) = a 4 ∧ ModularCurve.nuThree (p 4) = b 4 := by
  change ModularCurve.nuTwo 11 = _ ∧ ModularCurve.nuThree 11 = _; rw [r2, r3]
  decide +kernel

private theorem leaves5 : ModularCurve.nuTwo (p 5) = a 5 ∧ ModularCurve.nuThree (p 5) = b 5 := by
  change ModularCurve.nuTwo 13 = _ ∧ ModularCurve.nuThree 13 = _; rw [r2, r3]
  decide +kernel

private theorem leaves6 : ModularCurve.nuTwo (p 6) = a 6 ∧ ModularCurve.nuThree (p 6) = b 6 := by
  change ModularCurve.nuTwo 17 = _ ∧ ModularCurve.nuThree 17 = _; rw [r2, r3]
  decide +kernel

private theorem leaves7 : ModularCurve.nuTwo (p 7) = a 7 ∧ ModularCurve.nuThree (p 7) = b 7 := by
  change ModularCurve.nuTwo 19 = _ ∧ ModularCurve.nuThree 19 = _; rw [r2, r3]
  decide +kernel

private theorem leaves8 : ModularCurve.nuTwo (p 8) = a 8 ∧ ModularCurve.nuThree (p 8) = b 8 := by
  change ModularCurve.nuTwo 23 = _ ∧ ModularCurve.nuThree 23 = _; rw [r2, r3]
  decide +kernel

private theorem leaves9 : ModularCurve.nuTwo (p 9) = a 9 ∧ ModularCurve.nuThree (p 9) = b 9 := by
  change ModularCurve.nuTwo 29 = _ ∧ ModularCurve.nuThree 29 = _; rw [r2, r3]
  decide +kernel

private theorem leaves10 :
    ModularCurve.nuTwo (p 10) = a 10 ∧ ModularCurve.nuThree (p 10) = b 10 := by
  change ModularCurve.nuTwo 31 = _ ∧ ModularCurve.nuThree 31 = _; rw [r2, r3]; decide +kernel

private theorem leaves11 :
    ModularCurve.nuTwo (p 11) = a 11 ∧ ModularCurve.nuThree (p 11) = b 11 := by
  change ModularCurve.nuTwo 37 = _ ∧ ModularCurve.nuThree 37 = _; rw [r2, r3]; decide +kernel

private theorem leaves12 :
    ModularCurve.nuTwo (p 12) = a 12 ∧ ModularCurve.nuThree (p 12) = b 12 := by
  change ModularCurve.nuTwo 41 = _ ∧ ModularCurve.nuThree 41 = _; rw [r2, r3]; decide +kernel

private theorem leaves13 :
    ModularCurve.nuTwo (p 13) = a 13 ∧ ModularCurve.nuThree (p 13) = b 13 := by
  change ModularCurve.nuTwo 43 = _ ∧ ModularCurve.nuThree 43 = _; rw [r2, r3]; decide +kernel

private theorem leaves14 :
    ModularCurve.nuTwo (p 14) = a 14 ∧ ModularCurve.nuThree (p 14) = b 14 := by
  change ModularCurve.nuTwo 47 = _ ∧ ModularCurve.nuThree 47 = _; rw [r2, r3]; decide +kernel

private theorem leaves15 :
    ModularCurve.nuTwo (p 15) = a 15 ∧ ModularCurve.nuThree (p 15) = b 15 := by
  change ModularCurve.nuTwo 53 = _ ∧ ModularCurve.nuThree 53 = _; rw [r2, r3]; decide +kernel

private theorem leaves16 :
    ModularCurve.nuTwo (p 16) = a 16 ∧ ModularCurve.nuThree (p 16) = b 16 := by
  change ModularCurve.nuTwo 59 = _ ∧ ModularCurve.nuThree 59 = _; rw [r2, r3]; decide +kernel

private theorem leaves17 :
    ModularCurve.nuTwo (p 17) = a 17 ∧ ModularCurve.nuThree (p 17) = b 17 := by
  change ModularCurve.nuTwo 61 = _ ∧ ModularCurve.nuThree 61 = _; rw [r2, r3]; decide +kernel

private theorem leaves18 :
    ModularCurve.nuTwo (p 18) = a 18 ∧ ModularCurve.nuThree (p 18) = b 18 := by
  change ModularCurve.nuTwo 67 = _ ∧ ModularCurve.nuThree 67 = _; rw [r2, r3]; decide +kernel

private theorem leaves19 :
    ModularCurve.nuTwo (p 19) = a 19 ∧ ModularCurve.nuThree (p 19) = b 19 := by
  change ModularCurve.nuTwo 71 = _ ∧ ModularCurve.nuThree 71 = _; rw [r2, r3]; decide +kernel

private theorem leaves20 :
    ModularCurve.nuTwo (p 20) = a 20 ∧ ModularCurve.nuThree (p 20) = b 20 := by
  change ModularCurve.nuTwo 73 = _ ∧ ModularCurve.nuThree 73 = _; rw [r2, r3]; decide +kernel

private theorem leaves21 :
    ModularCurve.nuTwo (p 21) = a 21 ∧ ModularCurve.nuThree (p 21) = b 21 := by
  change ModularCurve.nuTwo 79 = _ ∧ ModularCurve.nuThree 79 = _; rw [r2, r3]; decide +kernel

private theorem leaves22 :
    ModularCurve.nuTwo (p 22) = a 22 ∧ ModularCurve.nuThree (p 22) = b 22 := by
  change ModularCurve.nuTwo 83 = _ ∧ ModularCurve.nuThree 83 = _; rw [r2, r3]; decide +kernel

private theorem leaves23 :
    ModularCurve.nuTwo (p 23) = a 23 ∧ ModularCurve.nuThree (p 23) = b 23 := by
  change ModularCurve.nuTwo 89 = _ ∧ ModularCurve.nuThree 89 = _; rw [r2, r3]; decide +kernel

private theorem leaves24 :
    ModularCurve.nuTwo (p 24) = a 24 ∧ ModularCurve.nuThree (p 24) = b 24 := by
  change ModularCurve.nuTwo 97 = _ ∧ ModularCurve.nuThree 97 = _; rw [r2, r3]; decide +kernel

private theorem leaves25 :
    ModularCurve.nuTwo (p 25) = a 25 ∧ ModularCurve.nuThree (p 25) = b 25 := by
  change ModularCurve.nuTwo 101 = _ ∧ ModularCurve.nuThree 101 = _; rw [r2, r3];
  decide +kernel

private theorem leaves26 :
    ModularCurve.nuTwo (p 26) = a 26 ∧ ModularCurve.nuThree (p 26) = b 26 := by
  change ModularCurve.nuTwo 103 = _ ∧ ModularCurve.nuThree 103 = _; rw [r2, r3];
  decide +kernel

private theorem leaves27 :
    ModularCurve.nuTwo (p 27) = a 27 ∧ ModularCurve.nuThree (p 27) = b 27 := by
  change ModularCurve.nuTwo 107 = _ ∧ ModularCurve.nuThree 107 = _; rw [r2, r3];
  decide +kernel

private theorem leaves28 :
    ModularCurve.nuTwo (p 28) = a 28 ∧ ModularCurve.nuThree (p 28) = b 28 := by
  change ModularCurve.nuTwo 109 = _ ∧ ModularCurve.nuThree 109 = _; rw [r2, r3];
  decide +kernel

private theorem leaves29 :
    ModularCurve.nuTwo (p 29) = a 29 ∧ ModularCurve.nuThree (p 29) = b 29 := by
  change ModularCurve.nuTwo 113 = _ ∧ ModularCurve.nuThree 113 = _; rw [r2, r3];
  decide +kernel

private theorem leaves30 :
    ModularCurve.nuTwo (p 30) = a 30 ∧ ModularCurve.nuThree (p 30) = b 30 := by
  change ModularCurve.nuTwo 127 = _ ∧ ModularCurve.nuThree 127 = _; rw [r2, r3];
  decide +kernel

private theorem leaves31 :
    ModularCurve.nuTwo (p 31) = a 31 ∧ ModularCurve.nuThree (p 31) = b 31 := by
  change ModularCurve.nuTwo 131 = _ ∧ ModularCurve.nuThree 131 = _; rw [r2, r3];
  decide +kernel

private theorem leaves32 :
    ModularCurve.nuTwo (p 32) = a 32 ∧ ModularCurve.nuThree (p 32) = b 32 := by
  change ModularCurve.nuTwo 137 = _ ∧ ModularCurve.nuThree 137 = _; rw [r2, r3];
  decide +kernel

private theorem leaves33 :
    ModularCurve.nuTwo (p 33) = a 33 ∧ ModularCurve.nuThree (p 33) = b 33 := by
  change ModularCurve.nuTwo 139 = _ ∧ ModularCurve.nuThree 139 = _; rw [r2, r3];
  decide +kernel

private theorem leaves34 :
    ModularCurve.nuTwo (p 34) = a 34 ∧ ModularCurve.nuThree (p 34) = b 34 := by
  change ModularCurve.nuTwo 149 = _ ∧ ModularCurve.nuThree 149 = _; rw [r2, r3];
  decide +kernel

private theorem leaves35 :
    ModularCurve.nuTwo (p 35) = a 35 ∧ ModularCurve.nuThree (p 35) = b 35 := by
  change ModularCurve.nuTwo 151 = _ ∧ ModularCurve.nuThree 151 = _; rw [r2, r3];
  decide +kernel

private theorem leaves36 :
    ModularCurve.nuTwo (p 36) = a 36 ∧ ModularCurve.nuThree (p 36) = b 36 := by
  change ModularCurve.nuTwo 157 = _ ∧ ModularCurve.nuThree 157 = _; rw [r2, r3];
  decide +kernel

private theorem leaves37 :
    ModularCurve.nuTwo (p 37) = a 37 ∧ ModularCurve.nuThree (p 37) = b 37 := by
  change ModularCurve.nuTwo 163 = _ ∧ ModularCurve.nuThree 163 = _; rw [r2, r3];
  decide +kernel

private theorem leaves38 :
    ModularCurve.nuTwo (p 38) = a 38 ∧ ModularCurve.nuThree (p 38) = b 38 := by
  change ModularCurve.nuTwo 167 = _ ∧ ModularCurve.nuThree 167 = _; rw [r2, r3];
  decide +kernel

private theorem leaves39 :
    ModularCurve.nuTwo (p 39) = a 39 ∧ ModularCurve.nuThree (p 39) = b 39 := by
  change ModularCurve.nuTwo 173 = _ ∧ ModularCurve.nuThree 173 = _; rw [r2, r3];
  decide +kernel

private theorem leaves40 :
    ModularCurve.nuTwo (p 40) = a 40 ∧ ModularCurve.nuThree (p 40) = b 40 := by
  change ModularCurve.nuTwo 179 = _ ∧ ModularCurve.nuThree 179 = _; rw [r2, r3];
  decide +kernel

private theorem leaves41 :
    ModularCurve.nuTwo (p 41) = a 41 ∧ ModularCurve.nuThree (p 41) = b 41 := by
  change ModularCurve.nuTwo 181 = _ ∧ ModularCurve.nuThree 181 = _; rw [r2, r3];
  decide +kernel

private theorem leaves42 :
    ModularCurve.nuTwo (p 42) = a 42 ∧ ModularCurve.nuThree (p 42) = b 42 := by
  change ModularCurve.nuTwo 191 = _ ∧ ModularCurve.nuThree 191 = _; rw [r2, r3];
  decide +kernel

private theorem leaves43 :
    ModularCurve.nuTwo (p 43) = a 43 ∧ ModularCurve.nuThree (p 43) = b 43 := by
  change ModularCurve.nuTwo 193 = _ ∧ ModularCurve.nuThree 193 = _; rw [r2, r3];
  decide +kernel

private theorem leaves44 :
    ModularCurve.nuTwo (p 44) = a 44 ∧ ModularCurve.nuThree (p 44) = b 44 := by
  change ModularCurve.nuTwo 197 = _ ∧ ModularCurve.nuThree 197 = _; rw [r2, r3];
  decide +kernel

private theorem leaves45 :
    ModularCurve.nuTwo (p 45) = a 45 ∧ ModularCurve.nuThree (p 45) = b 45 := by
  change ModularCurve.nuTwo 199 = _ ∧ ModularCurve.nuThree 199 = _; rw [r2, r3];
  decide +kernel

private theorem leaves46 :
    ModularCurve.nuTwo (p 46) = a 46 ∧ ModularCurve.nuThree (p 46) = b 46 := by
  change ModularCurve.nuTwo 211 = _ ∧ ModularCurve.nuThree 211 = _; rw [r2, r3];
  decide +kernel

private theorem leaves47 :
    ModularCurve.nuTwo (p 47) = a 47 ∧ ModularCurve.nuThree (p 47) = b 47 := by
  change ModularCurve.nuTwo 223 = _ ∧ ModularCurve.nuThree 223 = _; rw [r2, r3];
  decide +kernel

private theorem leaves48 :
    ModularCurve.nuTwo (p 48) = a 48 ∧ ModularCurve.nuThree (p 48) = b 48 := by
  change ModularCurve.nuTwo 227 = _ ∧ ModularCurve.nuThree 227 = _; rw [r2, r3];
  decide +kernel

private theorem leaves49 :
    ModularCurve.nuTwo (p 49) = a 49 ∧ ModularCurve.nuThree (p 49) = b 49 := by
  change ModularCurve.nuTwo 229 = _ ∧ ModularCurve.nuThree 229 = _; rw [r2, r3];
  decide +kernel

private theorem leaves50 :
    ModularCurve.nuTwo (p 50) = a 50 ∧ ModularCurve.nuThree (p 50) = b 50 := by
  change ModularCurve.nuTwo 233 = _ ∧ ModularCurve.nuThree 233 = _; rw [r2, r3];
  decide +kernel

private theorem leaves51 :
    ModularCurve.nuTwo (p 51) = a 51 ∧ ModularCurve.nuThree (p 51) = b 51 := by
  change ModularCurve.nuTwo 239 = _ ∧ ModularCurve.nuThree 239 = _; rw [r2, r3];
  decide +kernel

private theorem leaves52 :
    ModularCurve.nuTwo (p 52) = a 52 ∧ ModularCurve.nuThree (p 52) = b 52 := by
  change ModularCurve.nuTwo 241 = _ ∧ ModularCurve.nuThree 241 = _; rw [r2, r3];
  decide +kernel

private theorem leaves53 :
    ModularCurve.nuTwo (p 53) = a 53 ∧ ModularCurve.nuThree (p 53) = b 53 := by
  change ModularCurve.nuTwo 251 = _ ∧ ModularCurve.nuThree 251 = _; rw [r2, r3];
  decide +kernel

private theorem leaves54 :
    ModularCurve.nuTwo (p 54) = a 54 ∧ ModularCurve.nuThree (p 54) = b 54 := by
  change ModularCurve.nuTwo 257 = _ ∧ ModularCurve.nuThree 257 = _; rw [r2, r3];
  decide +kernel

private theorem leaves55 :
    ModularCurve.nuTwo (p 55) = a 55 ∧ ModularCurve.nuThree (p 55) = b 55 := by
  change ModularCurve.nuTwo 263 = _ ∧ ModularCurve.nuThree 263 = _; rw [r2, r3];
  decide +kernel

private theorem leaves56 :
    ModularCurve.nuTwo (p 56) = a 56 ∧ ModularCurve.nuThree (p 56) = b 56 := by
  change ModularCurve.nuTwo 269 = _ ∧ ModularCurve.nuThree 269 = _; rw [r2, r3];
  decide +kernel

private theorem leaves57 :
    ModularCurve.nuTwo (p 57) = a 57 ∧ ModularCurve.nuThree (p 57) = b 57 := by
  change ModularCurve.nuTwo 271 = _ ∧ ModularCurve.nuThree 271 = _; rw [r2, r3];
  decide +kernel

private theorem leaves58 :
    ModularCurve.nuTwo (p 58) = a 58 ∧ ModularCurve.nuThree (p 58) = b 58 := by
  change ModularCurve.nuTwo 277 = _ ∧ ModularCurve.nuThree 277 = _; rw [r2, r3];
  decide +kernel

private theorem leaves59 :
    ModularCurve.nuTwo (p 59) = a 59 ∧ ModularCurve.nuThree (p 59) = b 59 := by
  change ModularCurve.nuTwo 281 = _ ∧ ModularCurve.nuThree 281 = _; rw [r2, r3];
  decide +kernel

private theorem leaves60 :
    ModularCurve.nuTwo (p 60) = a 60 ∧ ModularCurve.nuThree (p 60) = b 60 := by
  change ModularCurve.nuTwo 283 = _ ∧ ModularCurve.nuThree 283 = _; rw [r2, r3];
  decide +kernel

private theorem leaves61 :
    ModularCurve.nuTwo (p 61) = a 61 ∧ ModularCurve.nuThree (p 61) = b 61 := by
  change ModularCurve.nuTwo 293 = _ ∧ ModularCurve.nuThree 293 = _; rw [r2, r3];
  decide +kernel

private theorem leaves62 :
    ModularCurve.nuTwo (p 62) = a 62 ∧ ModularCurve.nuThree (p 62) = b 62 := by
  change ModularCurve.nuTwo 307 = _ ∧ ModularCurve.nuThree 307 = _; rw [r2, r3];
  decide +kernel

private theorem leaves63 :
    ModularCurve.nuTwo (p 63) = a 63 ∧ ModularCurve.nuThree (p 63) = b 63 := by
  change ModularCurve.nuTwo 311 = _ ∧ ModularCurve.nuThree 311 = _; rw [r2, r3];
  decide +kernel

private theorem leaves64 :
    ModularCurve.nuTwo (p 64) = a 64 ∧ ModularCurve.nuThree (p 64) = b 64 := by
  change ModularCurve.nuTwo 313 = _ ∧ ModularCurve.nuThree 313 = _; rw [r2, r3];
  decide +kernel

private theorem leaves65 :
    ModularCurve.nuTwo (p 65) = a 65 ∧ ModularCurve.nuThree (p 65) = b 65 := by
  change ModularCurve.nuTwo 317 = _ ∧ ModularCurve.nuThree 317 = _; rw [r2, r3];
  decide +kernel

private theorem leaves66 :
    ModularCurve.nuTwo (p 66) = a 66 ∧ ModularCurve.nuThree (p 66) = b 66 := by
  change ModularCurve.nuTwo 331 = _ ∧ ModularCurve.nuThree 331 = _; rw [r2, r3];
  decide +kernel

private theorem leaves67 :
    ModularCurve.nuTwo (p 67) = a 67 ∧ ModularCurve.nuThree (p 67) = b 67 := by
  change ModularCurve.nuTwo 337 = _ ∧ ModularCurve.nuThree 337 = _; rw [r2, r3];
  decide +kernel

private theorem leaves68 :
    ModularCurve.nuTwo (p 68) = a 68 ∧ ModularCurve.nuThree (p 68) = b 68 := by
  change ModularCurve.nuTwo 347 = _ ∧ ModularCurve.nuThree 347 = _; rw [r2, r3];
  decide +kernel

private theorem leaves69 :
    ModularCurve.nuTwo (p 69) = a 69 ∧ ModularCurve.nuThree (p 69) = b 69 := by
  change ModularCurve.nuTwo 349 = _ ∧ ModularCurve.nuThree 349 = _; rw [r2, r3];
  decide +kernel

private theorem leaves70 :
    ModularCurve.nuTwo (p 70) = a 70 ∧ ModularCurve.nuThree (p 70) = b 70 := by
  change ModularCurve.nuTwo 353 = _ ∧ ModularCurve.nuThree 353 = _; rw [r2, r3];
  decide +kernel

private theorem leaves71 :
    ModularCurve.nuTwo (p 71) = a 71 ∧ ModularCurve.nuThree (p 71) = b 71 := by
  change ModularCurve.nuTwo 359 = _ ∧ ModularCurve.nuThree 359 = _; rw [r2, r3];
  decide +kernel

private theorem leaves72 :
    ModularCurve.nuTwo (p 72) = a 72 ∧ ModularCurve.nuThree (p 72) = b 72 := by
  change ModularCurve.nuTwo 367 = _ ∧ ModularCurve.nuThree 367 = _; rw [r2, r3];
  decide +kernel

private theorem leaves73 :
    ModularCurve.nuTwo (p 73) = a 73 ∧ ModularCurve.nuThree (p 73) = b 73 := by
  change ModularCurve.nuTwo 373 = _ ∧ ModularCurve.nuThree 373 = _; rw [r2, r3];
  decide +kernel

private theorem leaves74 :
    ModularCurve.nuTwo (p 74) = a 74 ∧ ModularCurve.nuThree (p 74) = b 74 := by
  change ModularCurve.nuTwo 379 = _ ∧ ModularCurve.nuThree 379 = _; rw [r2, r3];
  decide +kernel

private theorem leaves75 :
    ModularCurve.nuTwo (p 75) = a 75 ∧ ModularCurve.nuThree (p 75) = b 75 := by
  change ModularCurve.nuTwo 383 = _ ∧ ModularCurve.nuThree 383 = _; rw [r2, r3];
  decide +kernel

private theorem leaves76 :
    ModularCurve.nuTwo (p 76) = a 76 ∧ ModularCurve.nuThree (p 76) = b 76 := by
  change ModularCurve.nuTwo 389 = _ ∧ ModularCurve.nuThree 389 = _; rw [r2, r3];
  decide +kernel

private theorem leaves77 :
    ModularCurve.nuTwo (p 77) = a 77 ∧ ModularCurve.nuThree (p 77) = b 77 := by
  change ModularCurve.nuTwo 397 = _ ∧ ModularCurve.nuThree 397 = _; rw [r2, r3];
  decide +kernel

private theorem leaves78 :
    ModularCurve.nuTwo (p 78) = a 78 ∧ ModularCurve.nuThree (p 78) = b 78 := by
  change ModularCurve.nuTwo 401 = _ ∧ ModularCurve.nuThree 401 = _; rw [r2, r3];
  decide +kernel

private theorem leaves79 :
    ModularCurve.nuTwo (p 79) = a 79 ∧ ModularCurve.nuThree (p 79) = b 79 := by
  change ModularCurve.nuTwo 409 = _ ∧ ModularCurve.nuThree 409 = _; rw [r2, r3];
  decide +kernel

private theorem leaves80 :
    ModularCurve.nuTwo (p 80) = a 80 ∧ ModularCurve.nuThree (p 80) = b 80 := by
  change ModularCurve.nuTwo 419 = _ ∧ ModularCurve.nuThree 419 = _; rw [r2, r3];
  decide +kernel

private theorem leaves81 :
    ModularCurve.nuTwo (p 81) = a 81 ∧ ModularCurve.nuThree (p 81) = b 81 := by
  change ModularCurve.nuTwo 421 = _ ∧ ModularCurve.nuThree 421 = _; rw [r2, r3];
  decide +kernel

private theorem leaves82 :
    ModularCurve.nuTwo (p 82) = a 82 ∧ ModularCurve.nuThree (p 82) = b 82 := by
  change ModularCurve.nuTwo 431 = _ ∧ ModularCurve.nuThree 431 = _; rw [r2, r3];
  decide +kernel

private theorem leaves83 :
    ModularCurve.nuTwo (p 83) = a 83 ∧ ModularCurve.nuThree (p 83) = b 83 := by
  change ModularCurve.nuTwo 433 = _ ∧ ModularCurve.nuThree 433 = _; rw [r2, r3];
  decide +kernel

private theorem leaves84 :
    ModularCurve.nuTwo (p 84) = a 84 ∧ ModularCurve.nuThree (p 84) = b 84 := by
  change ModularCurve.nuTwo 439 = _ ∧ ModularCurve.nuThree 439 = _; rw [r2, r3];
  decide +kernel

private theorem leaves85 :
    ModularCurve.nuTwo (p 85) = a 85 ∧ ModularCurve.nuThree (p 85) = b 85 := by
  change ModularCurve.nuTwo 443 = _ ∧ ModularCurve.nuThree 443 = _; rw [r2, r3];
  decide +kernel

private theorem leaves86 :
    ModularCurve.nuTwo (p 86) = a 86 ∧ ModularCurve.nuThree (p 86) = b 86 := by
  change ModularCurve.nuTwo 449 = _ ∧ ModularCurve.nuThree 449 = _; rw [r2, r3];
  decide +kernel

private theorem leaves87 :
    ModularCurve.nuTwo (p 87) = a 87 ∧ ModularCurve.nuThree (p 87) = b 87 := by
  change ModularCurve.nuTwo 457 = _ ∧ ModularCurve.nuThree 457 = _; rw [r2, r3];
  decide +kernel

private theorem leaves88 :
    ModularCurve.nuTwo (p 88) = a 88 ∧ ModularCurve.nuThree (p 88) = b 88 := by
  change ModularCurve.nuTwo 461 = _ ∧ ModularCurve.nuThree 461 = _; rw [r2, r3];
  decide +kernel

private theorem leaves89 :
    ModularCurve.nuTwo (p 89) = a 89 ∧ ModularCurve.nuThree (p 89) = b 89 := by
  change ModularCurve.nuTwo 463 = _ ∧ ModularCurve.nuThree 463 = _; rw [r2, r3];
  decide +kernel

private theorem leaves90 :
    ModularCurve.nuTwo (p 90) = a 90 ∧ ModularCurve.nuThree (p 90) = b 90 := by
  change ModularCurve.nuTwo 467 = _ ∧ ModularCurve.nuThree 467 = _; rw [r2, r3];
  decide +kernel

private theorem leaves91 :
    ModularCurve.nuTwo (p 91) = a 91 ∧ ModularCurve.nuThree (p 91) = b 91 := by
  change ModularCurve.nuTwo 479 = _ ∧ ModularCurve.nuThree 479 = _; rw [r2, r3];
  decide +kernel

private theorem leaves92 :
    ModularCurve.nuTwo (p 92) = a 92 ∧ ModularCurve.nuThree (p 92) = b 92 := by
  change ModularCurve.nuTwo 487 = _ ∧ ModularCurve.nuThree 487 = _; rw [r2, r3];
  decide +kernel

private theorem leaves93 :
    ModularCurve.nuTwo (p 93) = a 93 ∧ ModularCurve.nuThree (p 93) = b 93 := by
  change ModularCurve.nuTwo 491 = _ ∧ ModularCurve.nuThree 491 = _; rw [r2, r3];
  decide +kernel

private theorem leaves94 :
    ModularCurve.nuTwo (p 94) = a 94 ∧ ModularCurve.nuThree (p 94) = b 94 := by
  change ModularCurve.nuTwo 499 = _ ∧ ModularCurve.nuThree 499 = _; rw [r2, r3];
  decide +kernel

private theorem rootsC (i : Fin 95) :
    ModularCurve.nuTwo (p i) = a i ∧ ModularCurve.nuThree (p i) = b i := by
  fin_cases i
  · exact leaves0
  · exact leaves1
  · exact leaves2
  · exact leaves3
  · exact leaves4
  · exact leaves5
  · exact leaves6
  · exact leaves7
  · exact leaves8
  · exact leaves9
  · exact leaves10
  · exact leaves11
  · exact leaves12
  · exact leaves13
  · exact leaves14
  · exact leaves15
  · exact leaves16
  · exact leaves17
  · exact leaves18
  · exact leaves19
  · exact leaves20
  · exact leaves21
  · exact leaves22
  · exact leaves23
  · exact leaves24
  · exact leaves25
  · exact leaves26
  · exact leaves27
  · exact leaves28
  · exact leaves29
  · exact leaves30
  · exact leaves31
  · exact leaves32
  · exact leaves33
  · exact leaves34
  · exact leaves35
  · exact leaves36
  · exact leaves37
  · exact leaves38
  · exact leaves39
  · exact leaves40
  · exact leaves41
  · exact leaves42
  · exact leaves43
  · exact leaves44
  · exact leaves45
  · exact leaves46
  · exact leaves47
  · exact leaves48
  · exact leaves49
  · exact leaves50
  · exact leaves51
  · exact leaves52
  · exact leaves53
  · exact leaves54
  · exact leaves55
  · exact leaves56
  · exact leaves57
  · exact leaves58
  · exact leaves59
  · exact leaves60
  · exact leaves61
  · exact leaves62
  · exact leaves63
  · exact leaves64
  · exact leaves65
  · exact leaves66
  · exact leaves67
  · exact leaves68
  · exact leaves69
  · exact leaves70
  · exact leaves71
  · exact leaves72
  · exact leaves73
  · exact leaves74
  · exact leaves75
  · exact leaves76
  · exact leaves77
  · exact leaves78
  · exact leaves79
  · exact leaves80
  · exact leaves81
  · exact leaves82
  · exact leaves83
  · exact leaves84
  · exact leaves85
  · exact leaves86
  · exact leaves87
  · exact leaves88
  · exact leaves89
  · exact leaves90
  · exact leaves91
  · exact leaves92
  · exact leaves93
  · exact leaves94

private def score (i : Fin 95) : ℤ :=
  (p i : ℤ) - 3 * ((a i : ℤ) - 1) - 4 * ((b i : ℤ) - 1)

private theorem scoreEq (i : Fin 95) : f i = score i := by
  unfold f score
  rw [(rootsC i).1, (rootsC i).2]

private theorem diff (i j : Fin 95) :
    6 * (valC i j - valC j i) = ((f i : ℤ) : ℚ) - ((f j : ℤ) : ℚ) := by
  unfold valC f
  push_cast; ring

private theorem eqC (i j : Fin 95) : valC i j = valC j i ↔ score i = score j := by
  have h := diff i j; rw [scoreEq, scoreEq] at h; constructor
  · intro e; rw [e, sub_self, mul_zero] at h;
    exact_mod_cast (show (score i : ℚ) = score j by linarith)
  · intro e; rw [e, sub_self] at h; linarith

private def fiberT (i : Fin 95) : Finset (Fin 95) :=
  Finset.univ.filter (fun j ↦ score j = score i)

private theorem fiberEq (i : Fin 95) : fib i = fiberT i := by
  unfold fib fiberT
  simp only [scoreEq]

private def eqpairs : Finset (Fin 95 × Fin 95) :=
  Finset.univ.filter (fun z ↦ p z.1 < p z.2 ∧ score z.1 = score z.2)

private def sizes (j : Fin 5) : ℕ :=
  ((Finset.univ.image fiberT).filter (fun l ↦ l.card = j.val + 1)).card

private def s4a : Finset ℕ :=
  { 23, 29, 31, 37 }

private def s4b : Finset ℕ :=
  { 263, 269, 271, 277 }

private def s5 : Finset ℕ :=
  { 2, 3, 5, 7, 13 }

private theorem classN : ∀ j : Fin 5, sizes j = ![9, 17, 13, 2, 1] j := by decide +kernel

private theorem sizesC (i : Fin 95) :
    ((fiberT i).card = 5 ↔ primeset (fiberT i) = s5) ∧
      ((fiberT i).card = 4 ↔ primeset (fiberT i) = s4a ∨ primeset (fiberT i) = s4b) := by
  exact
    (by decide +kernel :
        ∀ i : Fin 95,
          ((fiberT i).card = 5 ↔ primeset (fiberT i) = s5) ∧
            ((fiberT i).card = 4 ↔ primeset (fiberT i) = s4a ∨ primeset (fiberT i) = s4b))
      i

private theorem gapC :
    ∀ i j : Fin 95,
      p i < p j →
        score i = score j →
          p j - p i ≤ 14 ∧
            (p j - p i = 14 ↔
              (p i, p j) ∈
                ([(23, 37), (47, 61), (59, 73), (83, 97), (167, 181), (179, 193), (227, 241),
                    (263, 277), (359, 373), (383, 397), (419, 433), (443, 457)] :
                  List (ℕ × ℕ))) :=
  by decide +kernel

set_option maxHeartbeats 1600000 in
-- The finite census compares the level and discriminant in both orders at 95 primes.
private theorem combinedC :
    Finset.univ.image p = (Finset.Icc 2 499).filter Nat.Prime ∧
      (∀ i j : Fin 95,
          ∀ h : Fact (p i).Prime, valC i j = @ModularCurve.ssCountFormula (p j) (p i) h) ∧
        (∀ i j : Fin 95, 6 * (valC i j - valC j i) = ((f i : ℤ) : ℚ) - ((f j : ℤ) : ℚ)) ∧
          (((Finset.univ : Finset (Fin 95 × Fin 95)).filter
                  (fun z ↦ p z.1 < p z.2 ∧ valC z.1 z.2 = valC z.2 z.1)).card =
              78) ∧
            (∀ j : Fin 5,
                ((Finset.univ.image fib).filter (fun l ↦ l.card = j.val + 1)).card =
                  ![9, 17, 13, 2, 1] j) ∧
              (∀ i : Fin 95,
                  ((fib i).card = 5 ↔ primeset (fib i) = { 2, 3, 5, 7, 13 }) ∧
                    ((fib i).card = 4 ↔
                      primeset (fib i) = { 23, 29, 31, 37 } ∨
                        primeset (fib i) = { 263, 269, 271, 277 })) ∧
                (∀ i j : Fin 95,
                    p i < p j →
                      valC i j = valC j i →
                        p j - p i ≤ 14 ∧
                          (p j - p i = 14 ↔
                            (p i, p j) ∈
                              ([(23, 37), (47, 61), (59, 73), (83, 97), (167, 181),
                                  (179, 193), (227, 241), (263, 277), (359, 373), (383, 397),
                                  (419, 433), (443, 457)] :
                                List (ℕ × ℕ)))) ∧
                  valC 1 2 = 2 ∧ valC 2 1 = 2 := by
  refine ⟨by decide +kernel, ?_, diff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h;
    unfold MetaMathlibExt.valC ModularCurve.ssCountFormula ModularCurve.eichlerMass;
    rw [ArithmeticFunction.dedekindPsi_prime (primesC j), Nat.cast_add, Nat.cast_one]
  · simp only [eqC]; decide +kernel
  · intro j; rw [show MetaMathlibExt.fib = fiberT from funext fiberEq]; exact classN j
  · intro i; simp only [fiberEq]; exact sizesC i
  · intro i j hij h; exact gapC i j hij ((eqC i j).mp h)
  · unfold MetaMathlibExt.valC; rw [(rootsC _).1, (rootsC _).1, (rootsC _).2, (rootsC _).2];
    decide +kernel
  · unfold MetaMathlibExt.valC; rw [(rootsC _).1, (rootsC _).1, (rootsC _).2, (rootsC _).2];
    decide +kernel

set_option maxHeartbeats 1600000 in
-- The statement identifies the finite census with the existing Eichler expression.
/-- **Classify equal class numbers after interchanging prime discriminant and Eichler level**

Let $p_0,\ldots,p_{94}$ be the 95 numbers listed in the statement. For a natural number $n$
let $\nu_2(n)$ and $\nu_3(n)$ be the numbers of roots of $x^2+1$ and of $x^2+x+1$ in
$\mathbb Z/n\mathbb Z$. Put
$C(p,q)=\frac{(p-1)(q+1)}{12}+\frac{(2-\nu_2(p))\,\nu_2(q)}{4}+\frac{(2-\nu_3(p))\,\nu_3(q)}{3}$
and $g(p)=p-3(\nu_2(p)-1)-4(\nu_3(p)-1)$. Call the fiber of $i$ the set of indices $j$ with
$g(p_j)=g(p_i)$. Then:

1. the set of the $p_i$ is the set of primes up to 499;
2. for all $i,j$, $C(p_i,p_j)$ equals `ModularCurve.ssCountFormula` at level $p_j$ and
   prime $p_i$. Only for $i\ne j$ do we interpret this as the Eichler class number for
   quaternion discriminant $p_i$ and level $p_j$;
3. for all $i,j$, $6(C(p_i,p_j)-C(p_j,p_i))=g(p_i)-g(p_j)$;
4. there are exactly 78 index pairs $(i,j)$ with $p_i<p_j$ and $C(p_i,p_j)=C(p_j,p_i)$;
5. among the distinct fibers, those with $1,2,3,4,5$ elements number $9,17,13,2,1$;
6. a fiber has five elements if and only if its set of primes is $\{2,3,5,7,13\}$, and four
   elements if and only if its set of primes is $\{23,29,31,37\}$ or $\{263,269,271,277\}$;
7. whenever $p_i<p_j$ and $C(p_i,p_j)=C(p_j,p_i)$, we have $p_j-p_i\le 14$, and
   $p_j-p_i=14$ only if $(p_i,p_j)$ is one of $(23,37)$, $(47,61)$, $(59,73)$, $(83,97)$,
   $(167,181)$, $(179,193)$, $(227,241)$, $(263,277)$, $(359,373)$, $(383,397)$,
   $(419,433)$, $(443,457)$;
8. $C(3,5)=C(5,3)=2$.

Source: John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf#page=786)
author edition v1.0.7u (5 August 2026), the level-discriminant 15 calculation is posed as an
exercise in §41, Exercise 41.8(a), pp. 766–767; Theorem 30.1.5, p. 531. The finite interchange
criterion and equality classes are new computations from that formula. -/
public theorem
  when_interchanging_prime_discriminant_and_prime_eichler_level_preserves_the_class_number :
    let p (i : Fin 95) : ℕ :=
      ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
          83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
          173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
          269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
          373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
          467, 479, 487, 491, 499]
        i
    let f (i : Fin 95) : ℤ :=
      (p i : ℤ) - 3 * ((ModularCurve.nuTwo (p i) : ℤ) - 1) -
        4 * ((ModularCurve.nuThree (p i) : ℤ) - 1)
    let valC (i j : Fin 95) : ℚ :=
      ((p i : ℚ) - 1) * ((p j : ℚ) + 1) / 12 +
          (2 - (ModularCurve.nuTwo (p i) : ℚ)) * (ModularCurve.nuTwo (p j) : ℚ) / 4 +
        (2 - (ModularCurve.nuThree (p i) : ℚ)) * (ModularCurve.nuThree (p j) : ℚ) / 3
    let fib (i : Fin 95) : Finset (Fin 95) := Finset.univ.filter (fun j ↦ f j = f i)
    let primeset (s : Finset (Fin 95)) : Finset ℕ := s.image p
    Finset.univ.image p = (Finset.Icc 2 499).filter Nat.Prime ∧
      (∀ i j : Fin 95,
          ∀ h : Fact (p i).Prime, valC i j = @ModularCurve.ssCountFormula (p j) (p i) h) ∧
        (∀ i j : Fin 95, 6 * (valC i j - valC j i) = ((f i : ℤ) : ℚ) - ((f j : ℤ) : ℚ)) ∧
          (((Finset.univ : Finset (Fin 95 × Fin 95)).filter
                  (fun z ↦ p z.1 < p z.2 ∧ valC z.1 z.2 = valC z.2 z.1)).card =
              78) ∧
            (∀ j : Fin 5,
                ((Finset.univ.image fib).filter (fun l ↦ l.card = j.val + 1)).card =
                  ![9, 17, 13, 2, 1] j) ∧
              (∀ i : Fin 95,
                  ((fib i).card = 5 ↔ primeset (fib i) = { 2, 3, 5, 7, 13 }) ∧
                    ((fib i).card = 4 ↔
                      primeset (fib i) = { 23, 29, 31, 37 } ∨
                        primeset (fib i) = { 263, 269, 271, 277 })) ∧
                (∀ i j : Fin 95,
                    p i < p j →
                      valC i j = valC j i →
                        p j - p i ≤ 14 ∧
                          (p j - p i = 14 ↔
                            (p i, p j) ∈
                              ([(23, 37), (47, 61), (59, 73), (83, 97), (167, 181),
                                  (179, 193), (227, 241), (263, 277), (359, 373), (383, 397),
                                  (419, 433), (443, 457)] :
                                List (ℕ × ℕ)))) ∧
                  valC 1 2 = 2 ∧ valC 2 1 = 2 := by
  intro p f valC fib primeset
  exact combinedC

end MetaMathlibExt
