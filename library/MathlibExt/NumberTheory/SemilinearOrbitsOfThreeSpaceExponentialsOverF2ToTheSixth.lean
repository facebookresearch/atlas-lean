/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Semilinear orbits of three-dimensional exponentials over 𝔽₂
-/
namespace SubspaceExponentialsOverSixtyFour
open Finset Polynomial
private abbrev Z :=
  ZMod 63

private structure E where
  val : Fin 64
  deriving DecidableEq, Fintype

private lemma extE {a b : E} (h : a.val.val = b.val.val) : a = b := by
  cases a; cases b
  congr 1; exact Fin.ext h

private def ofN (n : ℕ) : E :=
  ⟨Fin.ofNat 64 n⟩

private def expTable : Array ℕ :=
  #[1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 35, 5, 10, 20, 40, 19, 38, 15, 30, 60, 59, 53,
    41, 17, 34, 7, 14, 28, 56, 51, 37, 9, 18, 36, 11, 22, 44, 27, 54, 47, 29, 58, 55, 45,
    25, 50, 39, 13, 26, 52, 43, 21, 42, 23, 46, 31, 62, 63, 61, 57, 49, 33]

private def logTable : Array ℕ :=
  #[0, 0, 1, 6, 2, 12, 7, 26, 3, 32, 13, 35, 8, 48, 27, 18, 4, 24, 33, 16, 14, 52, 36, 54,
    9, 45, 49, 38, 28, 41, 19, 56, 5, 62, 25, 11, 34, 31, 17, 47, 15, 23, 53, 51, 37, 44,
    55, 40, 10, 61, 46, 30, 50, 22, 39, 43, 29, 60, 42, 21, 20, 59, 57, 58]

private def exp (a : Z) : E :=
  ofN (expTable.getD a.val 1)

private def log (x : E) : Z :=
  (logTable.getD x.val.val 0 : ℕ)

private instance instSubspaceZero : Zero E :=
  ⟨ofN 0⟩

private instance instSubspaceOne : One E :=
  ⟨ofN 1⟩

private instance instSubspaceAdd : Add E :=
  ⟨fun x y => ofN (x.val.val ^^^ y.val.val)⟩

private instance instSubspaceMul : Mul E :=
  ⟨fun x y => if x = 0 ∨ y = 0 then 0 else exp (log x + log y)⟩

private instance instSubspaceNeg : Neg E :=
  ⟨id⟩

private instance instSubspaceInv : Inv E :=
  ⟨fun x => if x = 0 then 0 else exp (-log x)⟩

private lemma casesE {p : E → Prop} (h : ∀ v : Fin 64, p ⟨v⟩) : ∀ x : E, p x := fun ⟨v⟩ =>
  h v

private lemma exProdAt0 : ∀ b : Z, exp ((0 : Z) + b) = exp (0 : Z) * exp b := by
  decide +kernel

private lemma exProdAt1 : ∀ b : Z, exp ((1 : Z) + b) = exp (1 : Z) * exp b := by
  decide +kernel

private lemma exProdAt2 : ∀ b : Z, exp ((2 : Z) + b) = exp (2 : Z) * exp b := by
  decide +kernel

private lemma exProdAt3 : ∀ b : Z, exp ((3 : Z) + b) = exp (3 : Z) * exp b := by
  decide +kernel

private lemma exProdAt4 : ∀ b : Z, exp ((4 : Z) + b) = exp (4 : Z) * exp b := by
  decide +kernel

private lemma exProdAt5 : ∀ b : Z, exp ((5 : Z) + b) = exp (5 : Z) * exp b := by
  decide +kernel

private lemma exProdAt6 : ∀ b : Z, exp ((6 : Z) + b) = exp (6 : Z) * exp b := by
  decide +kernel

private lemma exProdAt7 : ∀ b : Z, exp ((7 : Z) + b) = exp (7 : Z) * exp b := by
  decide +kernel

private lemma exProdAt8 : ∀ b : Z, exp ((8 : Z) + b) = exp (8 : Z) * exp b := by
  decide +kernel

private lemma exProdAt9 : ∀ b : Z, exp ((9 : Z) + b) = exp (9 : Z) * exp b := by
  decide +kernel

private lemma exProdAt10 : ∀ b : Z, exp ((10 : Z) + b) = exp (10 : Z) * exp b := by
  decide +kernel

private lemma exProdAt11 : ∀ b : Z, exp ((11 : Z) + b) = exp (11 : Z) * exp b := by
  decide +kernel

private lemma exProdAt12 : ∀ b : Z, exp ((12 : Z) + b) = exp (12 : Z) * exp b := by
  decide +kernel

private lemma exProdAt13 : ∀ b : Z, exp ((13 : Z) + b) = exp (13 : Z) * exp b := by
  decide +kernel

private lemma exProdAt14 : ∀ b : Z, exp ((14 : Z) + b) = exp (14 : Z) * exp b := by
  decide +kernel

private lemma exProdAt15 : ∀ b : Z, exp ((15 : Z) + b) = exp (15 : Z) * exp b := by
  decide +kernel

private lemma exProdAt16 : ∀ b : Z, exp ((16 : Z) + b) = exp (16 : Z) * exp b := by
  decide +kernel

private lemma exProdAt17 : ∀ b : Z, exp ((17 : Z) + b) = exp (17 : Z) * exp b := by
  decide +kernel

private lemma exProdAt18 : ∀ b : Z, exp ((18 : Z) + b) = exp (18 : Z) * exp b := by
  decide +kernel

private lemma exProdAt19 : ∀ b : Z, exp ((19 : Z) + b) = exp (19 : Z) * exp b := by
  decide +kernel

private lemma exProdAt20 : ∀ b : Z, exp ((20 : Z) + b) = exp (20 : Z) * exp b := by
  decide +kernel

private lemma exProdAt21 : ∀ b : Z, exp ((21 : Z) + b) = exp (21 : Z) * exp b := by
  decide +kernel

private lemma exProdAt22 : ∀ b : Z, exp ((22 : Z) + b) = exp (22 : Z) * exp b := by
  decide +kernel

private lemma exProdAt23 : ∀ b : Z, exp ((23 : Z) + b) = exp (23 : Z) * exp b := by
  decide +kernel

private lemma exProdAt24 : ∀ b : Z, exp ((24 : Z) + b) = exp (24 : Z) * exp b := by
  decide +kernel

private lemma exProdAt25 : ∀ b : Z, exp ((25 : Z) + b) = exp (25 : Z) * exp b := by
  decide +kernel

private lemma exProdAt26 : ∀ b : Z, exp ((26 : Z) + b) = exp (26 : Z) * exp b := by
  decide +kernel

private lemma exProdAt27 : ∀ b : Z, exp ((27 : Z) + b) = exp (27 : Z) * exp b := by
  decide +kernel

private lemma exProdAt28 : ∀ b : Z, exp ((28 : Z) + b) = exp (28 : Z) * exp b := by
  decide +kernel

private lemma exProdAt29 : ∀ b : Z, exp ((29 : Z) + b) = exp (29 : Z) * exp b := by
  decide +kernel

private lemma exProdAt30 : ∀ b : Z, exp ((30 : Z) + b) = exp (30 : Z) * exp b := by
  decide +kernel

private lemma exProdAt31 : ∀ b : Z, exp ((31 : Z) + b) = exp (31 : Z) * exp b := by
  decide +kernel

private lemma exProdAt32 : ∀ b : Z, exp ((32 : Z) + b) = exp (32 : Z) * exp b := by
  decide +kernel

private lemma exProdAt33 : ∀ b : Z, exp ((33 : Z) + b) = exp (33 : Z) * exp b := by
  decide +kernel

private lemma exProdAt34 : ∀ b : Z, exp ((34 : Z) + b) = exp (34 : Z) * exp b := by
  decide +kernel

private lemma exProdAt35 : ∀ b : Z, exp ((35 : Z) + b) = exp (35 : Z) * exp b := by
  decide +kernel

private lemma exProdAt36 : ∀ b : Z, exp ((36 : Z) + b) = exp (36 : Z) * exp b := by
  decide +kernel

private lemma exProdAt37 : ∀ b : Z, exp ((37 : Z) + b) = exp (37 : Z) * exp b := by
  decide +kernel

private lemma exProdAt38 : ∀ b : Z, exp ((38 : Z) + b) = exp (38 : Z) * exp b := by
  decide +kernel

private lemma exProdAt39 : ∀ b : Z, exp ((39 : Z) + b) = exp (39 : Z) * exp b := by
  decide +kernel

private lemma exProdAt40 : ∀ b : Z, exp ((40 : Z) + b) = exp (40 : Z) * exp b := by
  decide +kernel

private lemma exProdAt41 : ∀ b : Z, exp ((41 : Z) + b) = exp (41 : Z) * exp b := by
  decide +kernel

private lemma exProdAt42 : ∀ b : Z, exp ((42 : Z) + b) = exp (42 : Z) * exp b := by
  decide +kernel

private lemma exProdAt43 : ∀ b : Z, exp ((43 : Z) + b) = exp (43 : Z) * exp b := by
  decide +kernel

private lemma exProdAt44 : ∀ b : Z, exp ((44 : Z) + b) = exp (44 : Z) * exp b := by
  decide +kernel

private lemma exProdAt45 : ∀ b : Z, exp ((45 : Z) + b) = exp (45 : Z) * exp b := by
  decide +kernel

private lemma exProdAt46 : ∀ b : Z, exp ((46 : Z) + b) = exp (46 : Z) * exp b := by
  decide +kernel

private lemma exProdAt47 : ∀ b : Z, exp ((47 : Z) + b) = exp (47 : Z) * exp b := by
  decide +kernel

private lemma exProdAt48 : ∀ b : Z, exp ((48 : Z) + b) = exp (48 : Z) * exp b := by
  decide +kernel

private lemma exProdAt49 : ∀ b : Z, exp ((49 : Z) + b) = exp (49 : Z) * exp b := by
  decide +kernel

private lemma exProdAt50 : ∀ b : Z, exp ((50 : Z) + b) = exp (50 : Z) * exp b := by
  decide +kernel

private lemma exProdAt51 : ∀ b : Z, exp ((51 : Z) + b) = exp (51 : Z) * exp b := by
  decide +kernel

private lemma exProdAt52 : ∀ b : Z, exp ((52 : Z) + b) = exp (52 : Z) * exp b := by
  decide +kernel

private lemma exProdAt53 : ∀ b : Z, exp ((53 : Z) + b) = exp (53 : Z) * exp b := by
  decide +kernel

private lemma exProdAt54 : ∀ b : Z, exp ((54 : Z) + b) = exp (54 : Z) * exp b := by
  decide +kernel

private lemma exProdAt55 : ∀ b : Z, exp ((55 : Z) + b) = exp (55 : Z) * exp b := by
  decide +kernel

private lemma exProdAt56 : ∀ b : Z, exp ((56 : Z) + b) = exp (56 : Z) * exp b := by
  decide +kernel

private lemma exProdAt57 : ∀ b : Z, exp ((57 : Z) + b) = exp (57 : Z) * exp b := by
  decide +kernel

private lemma exProdAt58 : ∀ b : Z, exp ((58 : Z) + b) = exp (58 : Z) * exp b := by
  decide +kernel

private lemma exProdAt59 : ∀ b : Z, exp ((59 : Z) + b) = exp (59 : Z) * exp b := by
  decide +kernel

private lemma exProdAt60 : ∀ b : Z, exp ((60 : Z) + b) = exp (60 : Z) * exp b := by
  decide +kernel

private lemma exProdAt61 : ∀ b : Z, exp ((61 : Z) + b) = exp (61 : Z) * exp b := by
  decide +kernel

private lemma exProdAt62 : ∀ b : Z, exp ((62 : Z) + b) = exp (62 : Z) * exp b := by
  decide +kernel

private lemma exProd (a : Z) : ∀ b : Z, exp (a + b) = exp a * exp b := by
  fin_cases a
  · exact exProdAt0
  · exact exProdAt1
  · exact exProdAt2
  · exact exProdAt3
  · exact exProdAt4
  · exact exProdAt5
  · exact exProdAt6
  · exact exProdAt7
  · exact exProdAt8
  · exact exProdAt9
  · exact exProdAt10
  · exact exProdAt11
  · exact exProdAt12
  · exact exProdAt13
  · exact exProdAt14
  · exact exProdAt15
  · exact exProdAt16
  · exact exProdAt17
  · exact exProdAt18
  · exact exProdAt19
  · exact exProdAt20
  · exact exProdAt21
  · exact exProdAt22
  · exact exProdAt23
  · exact exProdAt24
  · exact exProdAt25
  · exact exProdAt26
  · exact exProdAt27
  · exact exProdAt28
  · exact exProdAt29
  · exact exProdAt30
  · exact exProdAt31
  · exact exProdAt32
  · exact exProdAt33
  · exact exProdAt34
  · exact exProdAt35
  · exact exProdAt36
  · exact exProdAt37
  · exact exProdAt38
  · exact exProdAt39
  · exact exProdAt40
  · exact exProdAt41
  · exact exProdAt42
  · exact exProdAt43
  · exact exProdAt44
  · exact exProdAt45
  · exact exProdAt46
  · exact exProdAt47
  · exact exProdAt48
  · exact exProdAt49
  · exact exProdAt50
  · exact exProdAt51
  · exact exProdAt52
  · exact exProdAt53
  · exact exProdAt54
  · exact exProdAt55
  · exact exProdAt56
  · exact exProdAt57
  · exact exProdAt58
  · exact exProdAt59
  · exact exProdAt60
  · exact exProdAt61
  · exact exProdAt62

private lemma exDistAt0 :
    ∀ b : E, (exp 1) * (⟨(0 : Fin 64)⟩ + b) = (exp 1) * ⟨(0 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt1 :
    ∀ b : E, (exp 1) * (⟨(1 : Fin 64)⟩ + b) = (exp 1) * ⟨(1 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt2 :
    ∀ b : E, (exp 1) * (⟨(2 : Fin 64)⟩ + b) = (exp 1) * ⟨(2 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt3 :
    ∀ b : E, (exp 1) * (⟨(3 : Fin 64)⟩ + b) = (exp 1) * ⟨(3 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt4 :
    ∀ b : E, (exp 1) * (⟨(4 : Fin 64)⟩ + b) = (exp 1) * ⟨(4 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt5 :
    ∀ b : E, (exp 1) * (⟨(5 : Fin 64)⟩ + b) = (exp 1) * ⟨(5 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt6 :
    ∀ b : E, (exp 1) * (⟨(6 : Fin 64)⟩ + b) = (exp 1) * ⟨(6 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt7 :
    ∀ b : E, (exp 1) * (⟨(7 : Fin 64)⟩ + b) = (exp 1) * ⟨(7 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt8 :
    ∀ b : E, (exp 1) * (⟨(8 : Fin 64)⟩ + b) = (exp 1) * ⟨(8 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt9 :
    ∀ b : E, (exp 1) * (⟨(9 : Fin 64)⟩ + b) = (exp 1) * ⟨(9 : Fin 64)⟩ + (exp 1) * b := by
  decide +kernel

private lemma exDistAt10 :
    ∀ b : E, (exp 1) * (⟨(10 : Fin 64)⟩ + b) = (exp 1) * ⟨(10 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt11 :
    ∀ b : E, (exp 1) * (⟨(11 : Fin 64)⟩ + b) = (exp 1) * ⟨(11 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt12 :
    ∀ b : E, (exp 1) * (⟨(12 : Fin 64)⟩ + b) = (exp 1) * ⟨(12 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt13 :
    ∀ b : E, (exp 1) * (⟨(13 : Fin 64)⟩ + b) = (exp 1) * ⟨(13 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt14 :
    ∀ b : E, (exp 1) * (⟨(14 : Fin 64)⟩ + b) = (exp 1) * ⟨(14 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt15 :
    ∀ b : E, (exp 1) * (⟨(15 : Fin 64)⟩ + b) = (exp 1) * ⟨(15 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt16 :
    ∀ b : E, (exp 1) * (⟨(16 : Fin 64)⟩ + b) = (exp 1) * ⟨(16 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt17 :
    ∀ b : E, (exp 1) * (⟨(17 : Fin 64)⟩ + b) = (exp 1) * ⟨(17 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt18 :
    ∀ b : E, (exp 1) * (⟨(18 : Fin 64)⟩ + b) = (exp 1) * ⟨(18 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt19 :
    ∀ b : E, (exp 1) * (⟨(19 : Fin 64)⟩ + b) = (exp 1) * ⟨(19 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt20 :
    ∀ b : E, (exp 1) * (⟨(20 : Fin 64)⟩ + b) = (exp 1) * ⟨(20 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt21 :
    ∀ b : E, (exp 1) * (⟨(21 : Fin 64)⟩ + b) = (exp 1) * ⟨(21 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt22 :
    ∀ b : E, (exp 1) * (⟨(22 : Fin 64)⟩ + b) = (exp 1) * ⟨(22 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt23 :
    ∀ b : E, (exp 1) * (⟨(23 : Fin 64)⟩ + b) = (exp 1) * ⟨(23 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt24 :
    ∀ b : E, (exp 1) * (⟨(24 : Fin 64)⟩ + b) = (exp 1) * ⟨(24 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt25 :
    ∀ b : E, (exp 1) * (⟨(25 : Fin 64)⟩ + b) = (exp 1) * ⟨(25 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt26 :
    ∀ b : E, (exp 1) * (⟨(26 : Fin 64)⟩ + b) = (exp 1) * ⟨(26 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt27 :
    ∀ b : E, (exp 1) * (⟨(27 : Fin 64)⟩ + b) = (exp 1) * ⟨(27 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt28 :
    ∀ b : E, (exp 1) * (⟨(28 : Fin 64)⟩ + b) = (exp 1) * ⟨(28 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt29 :
    ∀ b : E, (exp 1) * (⟨(29 : Fin 64)⟩ + b) = (exp 1) * ⟨(29 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt30 :
    ∀ b : E, (exp 1) * (⟨(30 : Fin 64)⟩ + b) = (exp 1) * ⟨(30 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt31 :
    ∀ b : E, (exp 1) * (⟨(31 : Fin 64)⟩ + b) = (exp 1) * ⟨(31 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt32 :
    ∀ b : E, (exp 1) * (⟨(32 : Fin 64)⟩ + b) = (exp 1) * ⟨(32 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt33 :
    ∀ b : E, (exp 1) * (⟨(33 : Fin 64)⟩ + b) = (exp 1) * ⟨(33 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt34 :
    ∀ b : E, (exp 1) * (⟨(34 : Fin 64)⟩ + b) = (exp 1) * ⟨(34 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt35 :
    ∀ b : E, (exp 1) * (⟨(35 : Fin 64)⟩ + b) = (exp 1) * ⟨(35 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt36 :
    ∀ b : E, (exp 1) * (⟨(36 : Fin 64)⟩ + b) = (exp 1) * ⟨(36 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt37 :
    ∀ b : E, (exp 1) * (⟨(37 : Fin 64)⟩ + b) = (exp 1) * ⟨(37 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt38 :
    ∀ b : E, (exp 1) * (⟨(38 : Fin 64)⟩ + b) = (exp 1) * ⟨(38 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt39 :
    ∀ b : E, (exp 1) * (⟨(39 : Fin 64)⟩ + b) = (exp 1) * ⟨(39 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt40 :
    ∀ b : E, (exp 1) * (⟨(40 : Fin 64)⟩ + b) = (exp 1) * ⟨(40 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt41 :
    ∀ b : E, (exp 1) * (⟨(41 : Fin 64)⟩ + b) = (exp 1) * ⟨(41 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt42 :
    ∀ b : E, (exp 1) * (⟨(42 : Fin 64)⟩ + b) = (exp 1) * ⟨(42 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt43 :
    ∀ b : E, (exp 1) * (⟨(43 : Fin 64)⟩ + b) = (exp 1) * ⟨(43 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt44 :
    ∀ b : E, (exp 1) * (⟨(44 : Fin 64)⟩ + b) = (exp 1) * ⟨(44 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt45 :
    ∀ b : E, (exp 1) * (⟨(45 : Fin 64)⟩ + b) = (exp 1) * ⟨(45 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt46 :
    ∀ b : E, (exp 1) * (⟨(46 : Fin 64)⟩ + b) = (exp 1) * ⟨(46 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt47 :
    ∀ b : E, (exp 1) * (⟨(47 : Fin 64)⟩ + b) = (exp 1) * ⟨(47 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt48 :
    ∀ b : E, (exp 1) * (⟨(48 : Fin 64)⟩ + b) = (exp 1) * ⟨(48 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt49 :
    ∀ b : E, (exp 1) * (⟨(49 : Fin 64)⟩ + b) = (exp 1) * ⟨(49 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt50 :
    ∀ b : E, (exp 1) * (⟨(50 : Fin 64)⟩ + b) = (exp 1) * ⟨(50 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt51 :
    ∀ b : E, (exp 1) * (⟨(51 : Fin 64)⟩ + b) = (exp 1) * ⟨(51 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt52 :
    ∀ b : E, (exp 1) * (⟨(52 : Fin 64)⟩ + b) = (exp 1) * ⟨(52 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt53 :
    ∀ b : E, (exp 1) * (⟨(53 : Fin 64)⟩ + b) = (exp 1) * ⟨(53 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt54 :
    ∀ b : E, (exp 1) * (⟨(54 : Fin 64)⟩ + b) = (exp 1) * ⟨(54 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt55 :
    ∀ b : E, (exp 1) * (⟨(55 : Fin 64)⟩ + b) = (exp 1) * ⟨(55 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt56 :
    ∀ b : E, (exp 1) * (⟨(56 : Fin 64)⟩ + b) = (exp 1) * ⟨(56 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt57 :
    ∀ b : E, (exp 1) * (⟨(57 : Fin 64)⟩ + b) = (exp 1) * ⟨(57 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt58 :
    ∀ b : E, (exp 1) * (⟨(58 : Fin 64)⟩ + b) = (exp 1) * ⟨(58 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt59 :
    ∀ b : E, (exp 1) * (⟨(59 : Fin 64)⟩ + b) = (exp 1) * ⟨(59 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt60 :
    ∀ b : E, (exp 1) * (⟨(60 : Fin 64)⟩ + b) = (exp 1) * ⟨(60 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt61 :
    ∀ b : E, (exp 1) * (⟨(61 : Fin 64)⟩ + b) = (exp 1) * ⟨(61 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt62 :
    ∀ b : E, (exp 1) * (⟨(62 : Fin 64)⟩ + b) = (exp 1) * ⟨(62 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDistAt63 :
    ∀ b : E, (exp 1) * (⟨(63 : Fin 64)⟩ + b) = (exp 1) * ⟨(63 : Fin 64)⟩ + (exp 1) * b :=
  by decide +kernel

private lemma exDist (a : Fin 64) :
    ∀ b : E, (exp 1) * (⟨a⟩ + b) = (exp 1) * ⟨a⟩ + (exp 1) * b := by
  fin_cases a
  · exact exDistAt0
  · exact exDistAt1
  · exact exDistAt2
  · exact exDistAt3
  · exact exDistAt4
  · exact exDistAt5
  · exact exDistAt6
  · exact exDistAt7
  · exact exDistAt8
  · exact exDistAt9
  · exact exDistAt10
  · exact exDistAt11
  · exact exDistAt12
  · exact exDistAt13
  · exact exDistAt14
  · exact exDistAt15
  · exact exDistAt16
  · exact exDistAt17
  · exact exDistAt18
  · exact exDistAt19
  · exact exDistAt20
  · exact exDistAt21
  · exact exDistAt22
  · exact exDistAt23
  · exact exDistAt24
  · exact exDistAt25
  · exact exDistAt26
  · exact exDistAt27
  · exact exDistAt28
  · exact exDistAt29
  · exact exDistAt30
  · exact exDistAt31
  · exact exDistAt32
  · exact exDistAt33
  · exact exDistAt34
  · exact exDistAt35
  · exact exDistAt36
  · exact exDistAt37
  · exact exDistAt38
  · exact exDistAt39
  · exact exDistAt40
  · exact exDistAt41
  · exact exDistAt42
  · exact exDistAt43
  · exact exDistAt44
  · exact exDistAt45
  · exact exDistAt46
  · exact exDistAt47
  · exact exDistAt48
  · exact exDistAt49
  · exact exDistAt50
  · exact exDistAt51
  · exact exDistAt52
  · exact exDistAt53
  · exact exDistAt54
  · exact exDistAt55
  · exact exDistAt56
  · exact exDistAt57
  · exact exDistAt58
  · exact exDistAt59
  · exact exDistAt60
  · exact exDistAt61
  · exact exDistAt62
  · exact exDistAt63

private lemma tables :
    (∀ x : E, x ≠ 0 → exp (log x) = x) ∧
      (∀ a : Z, log (exp a) = a ∧ exp a ≠ 0) ∧
        (∀ a b : Z, exp (a + b) = exp a * exp b) ∧
          (exp 0 = 1) ∧ ∀ x y : E, (exp 1) * (x + y) = (exp 1) * x + (exp 1) * y :=
  ⟨by decide +kernel, by decide +kernel, exProd, by decide, fun x => exDist x.val⟩

private lemma zm (v : E) : (0 : E) * v = 0 := by
  change (if (0 : E) = 0 ∨ v = 0 then _ else _) = _; simp

private lemma mz (v : E) : v * (0 : E) = 0 := by
  change (if v = 0 ∨ (0 : E) = 0 then _ else _) = _; simp

private lemma assocM (a b c : E) : a * b * c = a * (b * c) := by
  by_cases ha : a = 0
  · subst a; simp only [zm]
  by_cases hb : b = 0
  · subst b; simp only [zm, mz]
  by_cases hc : c = 0
  · subst c; simp only [mz]
  rw [← tables.1 a ha, ← tables.1 b hb, ← tables.1 c hc]
  simp only [← tables.2.2.1, add_assoc]

private lemma distE (a b c : E) : a * (b + c) = a * b + a * c := by
  have one : ∀ a : E, 1 * a = a := by decide +kernel
  have zero : (0 : E) + 0 = 0 := by decide
  by_cases ha : a = 0
  · subst a; simp only [zm, zero]
  have ind (k : ℕ) : exp (k : Z) * (b + c) = exp (k : Z) * b + exp (k : Z) * c := by
    induction k with
    | zero => simp only [Nat.cast_zero, tables.2.2.2.1, one]
    | succ k ih =>
      rw [Nat.cast_succ, add_comm (k : Z), tables.2.2.1, assocM, ih, tables.2.2.2.2, ←
        assocM, ← assocM]
  rw [← tables.1 a ha]; simpa only [ZMod.natCast_zmod_val] using ind (log a).val

private lemma assocA (a b c : E) : a + b + c = a + (b + c) := by
  have e (x y : E) : (x + y).val.val = x.val.val ^^^ y.val.val :=
    (by decide +kernel : ∀ x y : E, (x + y).val.val = x.val.val ^^^ y.val.val) x y
  apply extE; rw [e, e, e, e, Nat.xor_assoc]

private instance instSubspaceField : Field E :=
  Field.ofMinimalAxioms E assocA (by decide +kernel) (by decide +kernel) assocM
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) distE
    ⟨0, 1, by decide⟩

private def span {K : Type*} [Field K] [DecidableEq K] (x y z : K) : Finset K :=
  {0, x, y, z, x + y, y + z, x + z, x + y + z}

private def scale {K : Type*} [Field K] [DecidableEq K] (a : K) (W : Finset K) :
    Finset K :=
  W.image (a * ·)

private lemma ss {K : Type*} [Field K] [DecidableEq K] (a b : K) (W : Finset K) :
    scale a (scale b W) = scale (a * b) W := by
  simp only [scale, image_image, Function.comp_def, mul_assoc]

private lemma scSpan {K : Type*} [Field K] [DecidableEq K] (s a b c : K) :
    scale s (span a b c) = span (s * a) (s * b) (s * c) := by simp [scale, span, mul_add]

private def raw : Fin 23 → Fin 8 → ℕ :=
  ![![0, 1, 14, 15, 22, 23, 24, 25], ![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 1, 2, 3, 8, 9, 10, 11], ![0, 1, 2, 3, 12, 13, 14, 15],
    ![0, 1, 2, 3, 16, 17, 18, 19], ![0, 1, 2, 3, 20, 21, 22, 23],
    ![0, 1, 2, 3, 24, 25, 26, 27], ![0, 1, 2, 3, 28, 29, 30, 31],
    ![0, 1, 2, 3, 36, 37, 38, 39], ![0, 1, 2, 3, 40, 41, 42, 43],
    ![0, 1, 2, 3, 44, 45, 46, 47], ![0, 1, 2, 3, 48, 49, 50, 51],
    ![0, 1, 2, 3, 52, 53, 54, 55], ![0, 1, 2, 3, 56, 57, 58, 59],
    ![0, 1, 4, 5, 16, 17, 20, 21], ![0, 1, 4, 5, 18, 19, 22, 23],
    ![0, 1, 4, 5, 24, 25, 28, 29], ![0, 1, 4, 5, 26, 27, 30, 31],
    ![0, 1, 4, 5, 40, 41, 44, 45], ![0, 1, 4, 5, 50, 51, 54, 55],
    ![0, 1, 6, 7, 40, 41, 46, 47], ![0, 1, 6, 7, 50, 51, 52, 53],
    ![0, 1, 8, 9, 20, 21, 28, 29]]

private def rep (i : Fin 23) : Finset E :=
  univ.image fun j : Fin 8 => ofN (raw i j)

private def family (i : Fin 23) (k : Z) : Finset E :=
  scale (exp k) (rep i)

private def basisVals : Fin 23 → Fin 3 → ℕ :=
  ![![1, 14, 22], ![1, 2, 4], ![1, 2, 8], ![1, 2, 12], ![1, 2, 16], ![1, 2, 20],
    ![1, 2, 24], ![1, 2, 28], ![1, 2, 36], ![1, 2, 40], ![1, 2, 44], ![1, 2, 48],
    ![1, 2, 52], ![1, 2, 56], ![1, 4, 16], ![1, 4, 18], ![1, 4, 24], ![1, 4, 26],
    ![1, 4, 40], ![1, 4, 50], ![1, 6, 40], ![1, 6, 50], ![1, 8, 20]]

private def sz (i : Fin 23) : ℕ :=
  if i = 0 then 9 else 63

private def tickets : Array (Array ℕ) :=
  #[#[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0],
    #[151189550474512690053120, 453568651423555258421250, 755947752372597826789380,
      1058326853321640395157510, 1209516403808365345283475, 1511895504745204247709705,
      1814274605694246816077835, 198360690222560761073395725],
    #[151189550474512690053120, 453568651423555258421250, 755947752372597826789380,
      1058326853321640395157510, 1209516403808365345283475, 1511895504745204247709705,
      1814274605694246816077835, 198360690222560761073395725],
    #[151189514428132079173632, 43089013666661827250079801, 2267843221071430057750542,
      2570222322020472626118672, 39006946196701861181695380, 179461954275027783669288978,
      2872651851868013004082569, 198663071017701260053351761],
    #[151189514428132079173632, 43089013666661827250079801, 2267843221071430057750542,
      2570222322020472626118672, 39006946196701861181695380, 179461954275027783669288978,
      2872651851868013004082569, 198663071017701260053351761],
    #[36046397799137280, 91923230828093909163508320, 86329224958187363869252155,
      26911755772787024606892210, 216049837060745581430615445, 3023833183775850674298900,
      214537921730481579063270795, 198511849458025897059224865],
    #[36046397799137280, 91923230828093909163508320, 86329224958187363869252155,
      26911755772787024606892210, 216049837060745581430615445, 3023833183775850674298900,
      214537921730481579063270795, 198511849458025897059224865],
    #[91923226826943280780935168, 91923226826943280780935168, 190196409943606300728528978,
      190196409943606300728528978, 142118169335614593133491606,
      142118169335614593133491606, 199116607768065117866636646,
      199116607768065117866636646],
    #[91923226826943280780935168, 91923226826943280780935168, 190196409943606300728528978,
      190196409943606300728528978, 142118169335614593133491606,
      142118169335614593133491606, 199116607768065117866636646,
      199116607768065117866636646],
    #[25399848697145686103162880, 43089017667808579679162370, 122765896926069998847908667,
      47019968256821545661911818, 124126620002371093838740887,
      120195693564456006121445643, 48380692126146288455282061,
      199267791551123511150189219],
    #[25399848697145686103162880, 43089017667808579679162370, 122765896926069998847908667,
      47019968256821545661911818, 124126620002371093838740887,
      120195693564456006121445643, 48380692126146288455282061,
      199267791551123511150189219],
    #[25399840478568955955380224, 453568543285814268905529, 168273936551512185748988868,
      197755919620714277332455618, 164040630507987038899062168,
      169937065835649463392559308, 148014575069192889754639707,
      198965450407018520039855202],
    #[25399840478568955955380224, 453568543285814268905529, 168273936551512185748988868,
      197755919620714277332455618, 164040630507987038899062168,
      169937065835649463392559308, 148014575069192889754639707,
      198965450407018520039855202],
    #[91923235045520028116975616, 108141616943006304, 41417306576480182692,
      63499618624861380708139008, 60778227767406661085220249, 216654595514973607636537746,
      96156549055299277650730275, 198814226972934003676668540],
    #[91923235045520028116975616, 108141616943006304, 41417306576480182692,
      63499618624861380708139008, 60778227767406661085220249, 216654595514973607636537746,
      96156549055299277650730275, 198814226972934003676668540],
    #[86329213243107993207177216, 63499630808538164691636306, 86329213243107993207177216,
      63499630808538164691636306, 62290098760606887944381820, 199872569506440843822684699,
      62290098760606887944381820, 199872569506440843822684699],
    #[86329213243107993207177216, 63499630808538164691636306, 86329213243107993207177216,
      63499630808538164691636306, 62290098760606887944381820, 199872569506440843822684699,
      62290098760606887944381820, 199872569506440843822684699],
    #[51253245931829733881806848, 94644683180689068022776552, 2267854936147792773521412,
      197755907437031554807255818, 56847285180696172233020826,
      117927868943319454980956508, 116415939663109748548925679,
      200023755704593941380017317],
    #[51253245931829733881806848, 94644683180689068022776552, 2267854936147792773521412,
      197755907437031554807255818, 56847285180696172233020826,
      117927868943319454980956508, 116415939663109748548925679,
      200023755704593941380017317],
    #[51253245895783353270927360, 173716759070916062862159894, 755947572143530834948110,
      47019939780176841013596354, 161168073494161891147963803,
      141815795929994916042260808, 41577168194311628918642058,
      177496501761840691979959143],
    #[51253245895783353270927360, 173716759070916062862159894, 755947572143530834948110,
      47019939780176841013596354, 161168073494161891147963803,
      141815795929994916042260808, 41577168194311628918642058,
      177496501761840691979959143],
    #[86329213279154391006314496, 40119638163609572586, 180232074938145339,
      190196438420256943918546944, 214689135504133994742343068,
      188684543960858109479052588, 217108161751284789097031052,
      200174961439901358083212512],
    #[86329213279154391006314496, 40119638163609572586, 180232074938145339,
      190196438420256943918546944, 214689135504133994742343068,
      188684543960858109479052588, 217108161751284789097031052,
      200174961439901358083212512],
    #[26911734144948259182870528, 6993006192004075602, 6993006192004075602,
      26911734144948259182870528, 199570185539220973839773085,
      136221789231018780635078868, 136221789231018780635078868,
      199570185539220973839773085],
    #[26911734144948259182870528, 6993006192004075602, 6993006192004075602,
      26911734144948259182870528, 199570185539220973839773085,
      136221789231018780635078868, 136221789231018780635078868,
      199570185539220973839773085],
    #[93132741500512734837473280, 173716792197552176836854504,
      168273970975809029443017531, 2570243949853849530937350, 165703755430515528396764574,
      171146561044169193639979557, 128813507097278507506707573,
      199721388066406050793510266],
    #[93132741500512734837473280, 173716792197552176836854504,
      168273970975809029443017531, 2570243949853849530937350, 165703755430515528396764574,
      171146561044169193639979557, 128813507097278507506707573,
      199721388066406050793510266],
    #[93132741464466354226593792, 94644670780731473698795542, 122765886508662212293174212,
      1058326601002158378745872, 144386009564836690312101279, 140455110161699996380957185,
      137733666135826140993713550, 199419021401457150175490694],
    #[93132741464466354226593792, 94644670780731473698795542, 122765886508662212293174212,
      1058326601002158378745872, 144386009564836690312101279, 140455110161699996380957185,
      137733666135826140993713550, 199419021401457150175490694],
    #[26911734180994656982007808, 63499643208491616646419690, 190196420361017628065341860,
      252324870535614642, 61987717316641558725414153, 191708341386604971429522717,
      197907115911862849454449908, 194883300210591057190900122],
    #[26911734180994656982007808, 63499643208491616646419690, 190196420361017628065341860,
      252324870535614642, 61987717316641558725414153, 191708341386604971429522717,
      197907115911862849454449908, 194883300210591057190900122],
    #[216049867592044508702834688, 216654625793942593842492822,
      217108194445366157694985596, 194883335968617596590026141,
      216049867592044508702834688, 216654625793942593842492822,
      217108194445366157694985596, 194883335968617596590026141],
    #[216049867592044508702834688, 216654625793942593842492822,
      217108194445366157694985596, 194883335968617596590026141,
      216049867592044508702834688, 216654625793942593842492822,
      217108194445366157694985596, 194883335968617596590026141],
    #[87841117182720423525089280, 89504233057592864210762919, 79828073530808285478887988,
      67581760494570608190222558, 39006915665407987254336915, 169937035556683442163308811,
      41577135500232305720916207, 199418985643432759312242042],
    #[87841117182720423525089280, 89504233057592864210762919, 79828073530808285478887988,
      67581760494570608190222558, 39006915665407987254336915, 169937035556683442163308811,
      41577135500232305720916207, 199418985643432759312242042],
    #[87841159356983598315995136, 180217908551793424328973003,
      104925574126904208803254794, 68791252350774964976548575, 1209516115429981072172436,
      120195689743536696393621708, 116415944925876212827182474,
      199721375053651099755229830],
    #[87841159356983598315995136, 180217908551793424328973003,
      104925574126904208803254794, 68791252350774964976548575, 1209516115429981072172436,
      120195689743536696393621708, 116415944925876212827182474,
      199721375053651099755229830],
    #[216049825417756943774121984, 60778223910444984203830188,
      214689148913389472695771548, 61987735339841738819323176, 288373330928250261,
      142118173156530937884610962, 62290093497838378265896332,
      199570198551973776342176154],
    #[216049825417756943774121984, 60778223910444984203830188,
      214689148913389472695771548, 61987735339841738819323176, 288373330928250261,
      142118173156530937884610962, 62290093497838378265896332,
      199570198551973776342176154],
    #[3023790937397552738205696, 60778192153571333445039510, 200174928926054144199940635,
      197907092878216022270058708, 60778192153571333445039510, 3023790937397552738205696,
      197907092878216022270058708, 200174928926054144199940635],
    #[3023790937397552738205696, 60778192153571333445039510, 200174928926054144199940635,
      197907092878216022270058708, 60778192153571333445039510, 3023790937397552738205696,
      197907092878216022270058708, 200174928926054144199940635],
    #[179915564956531010895347712, 180217940308667779808312487,
      185963145065063031706559652, 174170353459468626437370894,
      164040666121820149253979543, 179461996521385730708097033,
      137733689169469779753544821, 177496534275685903430397093],
    #[179915564956531010895347712, 180217940308667779808312487,
      185963145065063031706559652, 174170353459468626437370894,
      164040666121820149253979543, 179461996521385730708097033,
      137733689169469779753544821, 177496534275685903430397093],
    #[179915522818302038834675712, 89504244159885500499778251,
      125638517886186983668794216, 155574061604511837832862715,
      124126617118662750529963416, 1511895144291461863870482, 128813503024040652523206030,
      200023759020865899204393831],
    #[179915522818302038834675712, 89504244159885500499778251,
      125638517886186983668794216, 155574061604511837832862715,
      124126617118662750529963416, 1511895144291461863870482, 128813503024040652523206030,
      200023759020865899204393831],
    #[3023833075626541987135488, 216654614691649252832928684, 188684547817817887056942378,
      191708337781965879045270405, 142118172219325153727532441, 360474093281124372,
      136221793304259824043140340, 199872566190170888431142112],
    #[3023833075626541987135488, 216654614691649252832928684, 188684547817817887056942378,
      191708337781965879045270405, 142118172219325153727532441, 360474093281124372,
      136221793304259824043140340, 199872566190170888431142112],
    #[214537972051240823310778368, 198814260892594195160315238,
      214689161601717295465096572, 191708355552835834460152020,
      214689161601717295465096572, 191708355552835834460152020,
      214537972051240823310778368, 198814260892594195160315238],
    #[214537972051240823310778368, 198814260892594195160315238,
      214689161601717295465096572, 191708355552835834460152020,
      214689161601717295465096572, 191708355552835834460152020,
      214537972051240823310778368, 198814260892594195160315238],
    #[3174980487872082616516608, 65011538641147093398719169, 104925561438580915141976628,
      155574043833639355742712846, 161168047396578590425142682,
      140455095995470130267105829, 2872601531108519521048587,
      198965416487363923334732451],
    #[3174980487872082616516608, 65011538641147093398719169, 104925561438580915141976628,
      155574043833639355742712846, 161168047396578590425142682,
      140455095995470130267105829, 2872601531108519521048587,
      198965416487363923334732451],
    #[3175030880724199812366336, 74990039600409263664462303, 79828115344620940684186122,
      174170339113005645496835067, 56847276241194133094194587,
      171146567063916285411723777, 1814274173137662300147081,
      199267797282491445178209378],
    #[3175030880724199812366336, 74990039600409263664462303, 79828115344620940684186122,
      174170339113005645496835067, 56847276241194133094194587,
      171146567063916285411723777, 1814274173137662300147081,
      199267797282491445178209378],
    #[214537921658388723303186432, 96156566465704318315605285,
      217108152631548973381640604, 197907107224681529885862789,
      62290107700108927083275676, 136221783211270691946556701, 432556833751457163,
      199116602036691589060092540],
    #[214537921658388723303186432, 96156566465704318315605285,
      217108152631548973381640604, 197907107224681529885862789,
      62290107700108927083275676, 136221783211270691946556701, 432556833751457163,
      199116602036691589060092540],
    #[198511881503261955603824640, 96156571620341025547695462,
      188684545402713325318494747, 61987724201510104275414429, 61987724201510104275414429,
      188684545402713325318494747, 96156571620341025547695462,
      198511881503261955603824640],
    #[198511881503261955603824640, 96156571620341025547695462,
      188684545402713325318494747, 61987724201510104275414429, 61987724201510104275414429,
      188684545402713325318494747, 96156571620341025547695462,
      198511881503261955603824640],
    #[71361498175029812045807616, 74990034445776492544002753, 125638520301286681129329828,
      68791263489110234836168926, 144386002679966924396098974,
      141815794488139468159770972, 148014552504147996406738317,
      198663038972449964112766989],
    #[71361498175029812045807616, 74990034445776492544002753, 125638520301286681129329828,
      68791263489110234836168926, 144386002679966924396098974,
      141815794488139468159770972, 148014552504147996406738317,
      198663038972449964112766989],
    #[71361499869221268454637568, 65011540623695448757959135, 185963114569814249270100840,
      67581764820134682988837599, 165703734307323246868757919,
      117927852686398275881419080, 48380661883223639891565915,
      198360642929702068810321233],
    #[71361499869221268454637568, 65011540623695448757959135, 185963114569814249270100840,
      67581764820134682988837599, 165703734307323246868757919,
      117927852686398275881419080, 48380661883223639891565915,
      198360642929702068810321233],
    #[198511879809092826741866496, 198814258910041903689444645,
      200174959421307790914311466, 194883331643049886475699496,
      199570206662414475733781769, 199872585763362254965269804,
      199116638010990911881288995, 47292873929659059489],
    #[198511879809092826741866496, 198814258910041903689444645,
      200174959421307790914311466, 194883331643049886475699496,
      199570206662414475733781769, 199872585763362254965269804,
      199116638010990911881288995, 47292873929659059489]]

private def ticket (a b : E) : ℕ :=
  ((tickets.getD a.val.val #[]).getD (b.val.val / 8) 0 >>> (11 * (b.val.val % 8))) % 2048

private def index (a b : E) : Fin 23 :=
  Fin.ofNat 23 (ticket a b % 23)

private def phase (a b : E) : Z :=
  (ticket a b / 23 : ℕ)

private def bit (x : E) : ℕ :=
  1 <<< x.val.val

private def bits : List E → ℕ
  | [] => 0
  | x :: l => bit x ||| bits l

private lemma memBits (l : List E) (x : E) : x ∈ l ↔ (bits l).testBit x.val.val = true := by
  induction l with
  | nil => simp [bits]
  | cons y l ih =>
    simp only [bits, List.mem_cons, ih, Nat.testBit_or, Bool.or_eq_true, bit,
      Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
    exact
      or_congr ⟨fun e => congrArg (fun t : E => t.val.val) e.symm, fun e => (extE e).symm⟩
        Iff.rfl

private lemma bits_eq (a b : List E) : a.toFinset = b.toFinset ↔ bits a = bits b := by
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < 64
    · have eq : ((bits a).testBit k = true) ↔ ((bits b).testBit k = true) := by
        let x : E := ⟨⟨k, hk⟩⟩
        rw [← show (bits a).testBit x.val.val = (bits a).testBit k from rfl, ← memBits, ←
          show (bits b).testBit x.val.val = (bits b).testBit k from rfl, ← memBits]
        simp only [← List.mem_toFinset, h]
      cases ea : (bits a).testBit k <;> cases eb : (bits b).testBit k <;>
        simp_all only [Bool.false_eq_true, iff_false, iff_true, not_true_eq_false]
    · have zero (l : List E) : (bits l).testBit k = false := by
        induction l with
        | nil => simp [bits]
        | cons x l
          ih =>
          have ne : x.val.val ≠ k := by have := x.val.isLt; omega
          simp [bits, bit, Nat.one_shiftLeft, ne, ih]
      rw [zero, zero]
  · intro h; ext x; simp only [List.mem_toFinset, memBits, h]

private def seq (i : Fin 23) (k : Z) : List E :=
  List.ofFn fun j : Fin 8 => exp k * ofN (raw i j)

private lemma seqSet (i : Fin 23) (k : Z) : (seq i k).toFinset = family i k := by
  ext x
  simp only [seq, List.mem_toFinset, List.mem_ofFn, family, scale, rep,
    Finset.image_image, mem_image, mem_univ, true_and, Function.comp_apply]

private def triple (a b c : E) : List E :=
  [0, a, b, c, a + b, b + c, a + c, a + b + c]

private lemma tripleSet (a b c : E) : (triple a b c).toFinset = span a b c := by
  simp [triple, span]

private def sig0 : Array ℕ :=
  #[0x3c0c003, 0x5500050000005, 0x1100008888000011, 0x4848000000002121,
    0x8020802004010401, 0x2010020120100201, 0x600090000060009, 0x82001400280041,
    0x244200001881, 0x3c0c003, 0x5500050000005, 0x1100008888000011, 0x4848000000002121,
    0x8020802004010401, 0x2010020120100201, 0x600090000060009, 0x82001400280041,
    0x244200001881, 0x3c0c003, 0x5500050000005, 0x1100008888000011, 0x4848000000002121,
    0x8020802004010401, 0x2010020120100201, 0x600090000060009, 0x82001400280041,
    0x244200001881, 0x3c0c003, 0x5500050000005, 0x1100008888000011, 0x4848000000002121,
    0x8020802004010401, 0x2010020120100201, 0x600090000060009, 0x82001400280041,
    0x244200001881, 0x3c0c003, 0x5500050000005, 0x1100008888000011, 0x4848000000002121,
    0x8020802004010401, 0x2010020120100201, 0x600090000060009, 0x82001400280041,
    0x244200001881, 0x3c0c003, 0x5500050000005, 0x1100008888000011, 0x4848000000002121,
    0x8020802004010401, 0x2010020120100201, 0x600090000060009, 0x82001400280041,
    0x244200001881, 0x3c0c003, 0x5500050000005, 0x1100008888000011, 0x4848000000002121,
    0x8020802004010401, 0x2010020120100201, 0x600090000060009, 0x82001400280041,
    0x244200001881]

private def sig1 : Array ℕ :=
  #[0xff, 0x5555, 0x11111111, 0x101010101010101, 0x9000900090009, 0x6900000069, 0x9669,
    0x41141441, 0x1001011001101001, 0x801010801080801, 0x21004800480021, 0x124800008421,
    0x48128421, 0x1040010440100401, 0x1800810000180081, 0x820014020084001,
    0x420024010088001, 0x180024040028001, 0x1008200440028001, 0x1800002442000081,
    0x1824000000004281, 0x820028010044001, 0x120021010022001, 0x108020404020801,
    0x18002400420081, 0x182400004281, 0x18244281, 0x140041010044001, 0x108801010800801,
    0x108402020400801, 0x408102080400201, 0x4080102008040201, 0x8040201008040201,
    0x2040801002040801, 0x204801020400801, 0x402108020400801, 0x480100208402001,
    0xc030000c000003, 0x50a0000a000005, 0x44880022000011, 0x404808020200101,
    0x480048020012001, 0x480200104802001, 0x90600006000009, 0x14280082000041,
    0x4004088002201001, 0x8004048001202001, 0x2001048004802001, 0x210400804802001,
    0x12480084000021, 0x4010080280200401, 0xc0000c0000300003, 0xa000050000a00005,
    0x2200440000880011, 0x202404080800101, 0x4002400280018001, 0xc0000003c0000003,
    0xf00000000000000f, 0xaa00000000000055, 0x2222000000001111, 0x202020201010101,
    0x3000300030003, 0xf0000000f]

private def sig2 : Array ℕ :=
  #[0xf0f, 0x550055, 0x111100001111, 0x9090909, 0x41004100410041, 0x900900009009,
    0x69000069, 0x1441000000001441, 0x880800801101001, 0x21210021000021,
    0x401020802080401, 0x84004800120021, 0x218400008421, 0x42182481, 0x1004014004104001,
    0x810018010088001, 0x120084040082001, 0x1008024004208001, 0x810042040028001,
    0x1020080440800201, 0x1800420000240081, 0x820041080024001, 0x4020020410800801,
    0x8100420000420081, 0x2008100480024001, 0x4200002418000081, 0x8142000000004281,
    0x2008800210044001, 0x300003030000003, 0x50a000000000a05, 0x88002200440011,
    0x303000000303, 0xa050a05, 0x44001100440011, 0x909000000909, 0x28412841,
    0x440100104401001, 0x90900009000009, 0x41280028000041, 0x440800802201001,
    0x84840021000021, 0x401208020800401, 0x480400802102001, 0x84210084000021,
    0x4010208002080401, 0x8004084002102001, 0x2004018004208001, 0x210048040082001,
    0x1002084004802001, 0x810400204208001, 0x300c00c0000003, 0x50000a0000a00005,
    0x8800440000220011, 0x2020040480800101, 0x4200420000810081, 0x8002400180024001,
    0x6000000690000009, 0xc3000000000000c3, 0xa00a000000005005, 0x2200002211000011,
    0x303000000000303, 0xa000a00050005, 0x3300000033]

private def sig3 : Array ℕ :=
  #[0xf00f, 0x55000055, 0x1111000000001111, 0x808080801010101, 0x21002100210021,
    0x60900000609, 0x960069, 0x411400001441, 0x81181881, 0x4001014001404001,
    0x8001100810088001, 0x2100004848000021, 0x1248000000008421, 0x802802040100401,
    0x1020010220100201, 0xc000300000c0003, 0xa00050000a0005, 0x224400008811, 0x42428181,
    0x1004100440014001, 0x1800008118000081, 0x960000000006009, 0x28820014000041,
    0x110022020021001, 0x408080401020201, 0x81002400240081, 0x241800004281, 0x12844821,
    0x104401010400401, 0x108108080100801, 0x4008012008402001, 0x8040102004080201,
    0x2010804008040201, 0x240081020048001, 0x402801040200801, 0x1080040220400801,
    0xc00300000c00003, 0xa050000a000005, 0x44220088000011, 0x4040808002020101,
    0x8004800420012001, 0x2400008124000081, 0x690000000006009, 0x82280014000041,
    0x110200202201001, 0xc0c0003000003, 0x500a000a00005, 0x448800002211, 0x84842121,
    0x4010401004010401, 0x8010080180100801, 0x6000090000600009, 0x8200140000280041,
    0x2002044008801001, 0x240400201808001, 0x3c000c0000003, 0x5000000aa0000005,
    0xcc00000000000033, 0xa0a0000000000505, 0x2200220000110011, 0x202010102020101,
    0x6000600090009, 0xc3000000c3]

private def sig4 : Array ℕ :=
  #[0xf000f, 0x5500000055, 0x9999, 0x41414141, 0x1001100110011001, 0x900000909000009,
    0x69000000000069, 0x822800001441, 0x21121221, 0x401010401040401, 0x81001800180081,
    0x214800004821, 0x12488421, 0x104104040100401, 0x1008018008108001, 0x840012040082001,
    0x1020804004080201, 0x810024020048001, 0x420081040028001, 0x1080020440200801,
    0x1800240000420081, 0x820100402804001, 0x24420018000081, 0x140028080024001,
    0x4008800410022001, 0x8100002424000081, 0x2418000000004281, 0x280082010044001,
    0x102201010200201, 0x108040202040801, 0xc003000c00003, 0x50a000000a05, 0x88442211,
    0x4040101004040101, 0x8010801008010801, 0x2040080120400801, 0x600900000600009,
    0x82140028000041, 0x440200208801001, 0xc0c00003000003, 0x5a000a0000005,
    0x4400008822000011, 0x8484000000002121, 0x2080208004010401, 0x210200102102001,
    0x6090006000009, 0x14008200280041, 0xcc000003003, 0x5a0a005, 0x11440044000011,
    0x1010080880800101, 0x4800480000210021, 0x8020040180200401, 0x6000060000900009,
    0x8200410000820041, 0x2002400480081001, 0x4200004281000081, 0xc00300000000c003,
    0xa000000a50000005, 0x3300000000000033, 0xa0a000000000505, 0x22002200110011,
    0x30300000303]

private def sig5 : Array ℕ :=
  #[0xf0000f, 0x550000000055, 0x88881111, 0x4040404001010101, 0x8001800180018001,
    0x6000000960000009, 0x9600000000000069, 0x2882000000001441, 0x220200201101001,
    0x3030003000003, 0x5000a000a0005, 0xcc00000033, 0xa5a5, 0x44114411,
    0x1010010110100101, 0x900090000090009, 0x28004100280041, 0x66000009009, 0x41828241,
    0x1001400440041001, 0x1800001881000081, 0x4821000000004821, 0x8020020810400401,
    0x2100120000120021, 0x208010408020401, 0x42002400180081, 0x814200004281, 0x300cc003,
    0x500005050000005, 0x1188000000008811, 0x808202040400101, 0x1020102002010201,
    0x804020108040201, 0x60009000060009, 0x821400002841, 0x24421881, 0x410100401404001,
    0x81180018000081, 0x140200808204001, 0x48840012000021, 0x104802020800401,
    0x408408020100201, 0x480012080042001, 0x4080201004080201, 0x8010204002040801,
    0x2004081002408001, 0x204108040200801, 0x1002048008402001, 0x840100204802001,
    0x30c0000c000003, 0x500a00a0000005, 0x4400880000220011, 0x8080040420200101,
    0x2400240000810081, 0x280400102804001, 0x6600090000009, 0x4100008282000041,
    0xc00c000000003003, 0xa00000a005000005, 0x2211000000002211, 0x202080804040101,
    0x12001200210021, 0xc0300000c03]

private def sig6 : Array ℕ :=
  #[0xf00000f, 0x55000000000055, 0x888800001111, 0x21212121, 0x401040104010401,
    0x90000900900009, 0x690000000069, 0x82281441, 0x4004044001101001, 0x8001018001808001,
    0x2001400840082001, 0x1200004884000021, 0x4812000000008421, 0x8020080240100401,
    0x3000030000300003, 0xa000500000a0005, 0x22004400880011, 0x424200008181, 0xc003c003,
    0x5000000550000005, 0x9900000000000099, 0x2828000000004141, 0x220022010011001,
    0x102020101020201, 0x9000600060009, 0x3c000000c3, 0x5aa5, 0x11444411,
    0x101101010100101, 0x108010808010801, 0x48002100480021, 0x906000000609, 0x28148241,
    0x440011040041001, 0x1080801001080801, 0x801204020400801, 0x420100802408001,
    0x84120048000021, 0x1040208008020401, 0x840800402102001, 0x24810024000081,
    0x410028020084001, 0x480084010022001, 0x180200404208001, 0x18240042000081,
    0x1004082002804001, 0x804408010200201, 0x120048080042001, 0x4008021004802001,
    0x8010402004020801, 0x2010080480400201, 0x4200180000240081, 0x8002041008204001,
    0x2040040210800801, 0x300c00000c00003, 0xa5000a0000005, 0x4400002288000011,
    0xc0c0000000000303, 0xa000a00000050005, 0x2200001122000011, 0x606000000000909,
    0x82008200410041, 0x300300003003]

private def sig7 : Array ℕ :=
  #[0xf000000f, 0x5500000000000055, 0x8888000000001111, 0x2020202001010101,
    0x201020102010201, 0x6000900060009, 0x9600000069, 0x3cc3, 0x5505005, 0x11110011000011,
    0x101080808080101, 0x48004800210021, 0x842100008421, 0x60900609, 0x1400410000140041,
    0x880011080081001, 0x4020204001080801, 0x8001024002408001, 0x2004100840028001,
    0x1200008448000021, 0x1842000000002481, 0x820800204104001, 0x30030030000003,
    0x5000a00000a0005, 0x88004400220011, 0x242400008181, 0x42814281, 0x1004400110044001,
    0x900009090000009, 0x4128000000002841, 0x8008022004401001, 0x2010102001020201,
    0x201080408040201, 0x42001800240081, 0x841200004821, 0x30c00c03, 0x500500000500005,
    0x88110088000011, 0x4040202008080101, 0x8040804002010201, 0x2004800120048001,
    0x600009060000009, 0x1482000000002841, 0x880200204401001, 0x30300003000003,
    0x50a000a000005, 0x44008800220011, 0x848400002121, 0x24812481, 0x410400104104001,
    0x90090090000009, 0x4100280000280041, 0x8008044002201001, 0x2004042001808001,
    0x201408040800201, 0x1002400880042001, 0x4800001284000021, 0xc030000000000c03,
    0xa0000a0000500005, 0x2200110000220011, 0x202040408080101, 0x42004200810081,
    0xc0030000c003]

private def sig8 : Array ℕ :=
  #[0xf00000000f, 0xaa55, 0x44441111, 0x1010101001010101, 0x801080108010801,
    0x60000900600009, 0x960000000069, 0x28821441, 0x440400401101001, 0x81810081000081,
    0x4001200820084001, 0x8400004812000021, 0x2184000000008421, 0x208208040100401,
    0x1002012002102001, 0x804010204080201, 0x3000c0000c0003, 0xa500000a005, 0x44228811,
    0x1010040440400101, 0x1800180000810081, 0x820400108204001, 0x60060090000009,
    0x4100820000820041, 0x8008400420021001, 0x2400002481000081, 0x4281000000004281,
    0x8002200810044001, 0x2100001212000021, 0x30c000000000c03, 0xa00a000500005,
    0x112200002211, 0xc0c0303, 0x50005000050005, 0x881100008811, 0x60600909,
    0x1400140000410041, 0x880100108801001, 0x60600009000009, 0x41820082000041,
    0x4004800820021001, 0x8400008421000021, 0x2481000000002481, 0x280200804104001,
    0x12210012000021, 0x104080202080401, 0xc00c000300003, 0x5a00000a005, 0x44882211,
    0x1010404004040101, 0x810081080018001, 0x4020080140200801, 0x9000060000600009,
    0x2800140000820041, 0x220400408801001, 0x42420081000081, 0x4001800280024001,
    0xc000000c30000003, 0xa5000000000000a5, 0x2288000000004411, 0x202202010100101,
    0x102010202010201, 0xc0003000c0003]

private def sig9 : Array ℕ :=
  #[0xf000000000f, 0xaa0055, 0x444400001111, 0x81818181, 0x4001400140014001,
    0x9000000990000009, 0x6900000000000069, 0x8228000000001441, 0x2002022001101001,
    0x201010201020201, 0x3000c000c0003, 0x5a000000a5, 0xcc33, 0x50500505,
    0x1100110000110011, 0x808010108080101, 0x60006000090009, 0x824100008241, 0x60069009,
    0x1400001441000041, 0x1881000000001881, 0x820200801404001, 0x21120012000021,
    0x104020808020401, 0x48008400120021, 0x812400002481, 0x24184281, 0x410014010044001,
    0x180081010088001, 0x108204040200801, 0x1008042002408001, 0x804102040800201,
    0x1020408008040201, 0x840021080042001, 0x4020801004020801, 0x8010020420400801,
    0x2400180000420081, 0x280100408204001, 0x42240018000081, 0x140800202804001,
    0xcc00030000003, 0x50000a0a0000005, 0x4488000000002211, 0x8080202004040101,
    0x2010201002010201, 0x204080102040801, 0x6009000600009, 0x148200002841, 0xcc03003,
    0x50500005000005, 0x11880088000011, 0x4040080820200101, 0x8400840000210021,
    0x2080040120800401, 0x600600000900009, 0x82410082000041, 0x4004200280081001,
    0xc00000c003000003, 0xa00500000000a005, 0x2200008844000011, 0x1212000000002121,
    0x802080204010401, 0x30000300300003]

private def sig10 : Array ℕ :=
  #[0xf0000000000f, 0xaa000055, 0x4444000000001111, 0x8080808001010101,
    0x2001200120012001, 0x600000906000009, 0x96000000000069, 0x288200001441, 0x3303003,
    0x5050005000005, 0x11008800880011, 0x484800002121, 0x84218421, 0x4010040140100401,
    0x9000090000900009, 0x2800410000280041, 0x220044080081001, 0x4002024001808001,
    0x8001400240028001, 0x3000000cc0000003, 0x5a000000000000a5, 0x8822000000004411,
    0x2020020210100101, 0x300030000030003, 0xa0005000a0005, 0x6600000099, 0xc3c3,
    0x50055005, 0x1100001111000011, 0x909000000000909, 0x28002800410041, 0x122100001221,
    0x9060609, 0x41001400140041, 0x811800001881, 0x21484821, 0x401104010400401,
    0x180100808108001, 0x48210048000021, 0x1040802002080401, 0x804804020100201,
    0x420018020048001, 0x480021040082001, 0x1080204004020801, 0x810200402408001,
    0x24180042000081, 0x1004028008204001, 0x840048010022001, 0x120800404802001,
    0x18420024000081, 0x410082080024001, 0x4080080410200201, 0x8100240000240081,
    0x2008041002804001, 0x204402010800801, 0x102408080400201, 0x4008100280042001,
    0xc00000300c000003, 0xa050000000000a05, 0x2200880000440011, 0x202101020200101,
    0x402040208010801, 0xc0000300c00003]

private def sig11 : Array ℕ :=
  #[0xf00000000000f, 0xaa00000055, 0x3333, 0x5050505, 0x11001100110011, 0x90900000909,
    0x690069, 0x144100001441, 0x9909009, 0x41410041000041, 0x1001800880081001,
    0x4800004821000021, 0x8421000000008421, 0x2080020840100401, 0x1200210000120021,
    0x802010402080401, 0x24004200180081, 0x3c00000c003, 0x500aa005, 0x1100004444000011,
    0x1818000000008181, 0x820082040014001, 0x1020020110200201, 0x900060000060009,
    0x28001400820041, 0x422400001881, 0x81424281, 0x4001100410044001, 0x8100001818000081,
    0x2148000000004821, 0x208802010400401, 0x102102020100201, 0x408010208040201,
    0xc00030000c0003, 0xa05000000a05, 0x22448811, 0x404101040400101, 0x1080108008010801,
    0x840200108402001, 0x60900006000009, 0x14820028000041, 0x440088020021001,
    0x480800401202001, 0x81240024000081, 0x410200802804001, 0x84480012000021,
    0x104208080200401, 0x4008048002102001, 0x8004012004802001, 0x2010408004080201,
    0x210084080042001, 0x4002081004208001, 0x8010040240200801, 0x30000c0000c00003,
    0xa00500000a00005, 0x22440088000011, 0x4040020280800101, 0xc000c00000030003,
    0xa0000005a0000005, 0x6600000000000099, 0x8282000000004141, 0x2002200210011001,
    0x300000303000003]

private def sig12 : Array ℕ :=
  #[0xf000000000000f, 0xaa0000000055, 0x22221111, 0x404040401010101, 0x81008100810081,
    0x600900006009, 0x96000069, 0x4114000000001441, 0x8008088001101001,
    0x2001012001202001, 0x201040804080201, 0x12004800840021, 0x481200008421, 0xc0300c03,
    0x5000050000500005, 0x8800110000880011, 0x2020404008080101, 0x240024080018001,
    0x4002800140028001, 0x9000000660000009, 0x3c000000000000c3, 0xaa0000000005005,
    0x22220011000011, 0x101020202020101, 0xc000c00030003, 0xa5000000a5, 0x6699,
    0x14144141, 0x110011010011001, 0x108080101080801, 0x9006000600009, 0x142800008241,
    0x48841221, 0x1040401001040401, 0x801801080100801, 0x4020010820400801,
    0x8400120000480021, 0x2080104008020401, 0x240200408108001, 0x42810042000081,
    0x1004800220084001, 0xc0000c030000003, 0x5a000000000a005, 0x88220044000011,
    0x1010202002020101, 0x804080402010201, 0x24008100240081, 0x69000006009, 0x14822841,
    0x110400404401001, 0x18180081000081, 0x4001082008204001, 0x8040040810200201,
    0x2100840000840021, 0x208401020800401, 0x402402080100801, 0x4080010280400201,
    0xc0003000000c0003, 0xa00000500a000005, 0x2244000000008811, 0x202808040400101,
    0x1002100220012001, 0xc0000030c000003]

private def sig13 : Array ℕ :=
  #[0xf0000000000000f, 0xaa000000000055, 0x222200001111, 0x3030303, 0x5000500050005,
    0x9900000099, 0x6969, 0x14411441, 0x110100101101001, 0x9090009000009,
    0x41002800280041, 0x844800001221, 0x21848421, 0x401401040100401, 0x1080010880100801,
    0x4800210000480021, 0x8020104002080401, 0x2004024008108001, 0x240018040028001,
    0x1002800440082001, 0x1800004224000081, 0xc3000000000c003, 0xa00a0050000005,
    0x1100220000220011, 0x808040402020101, 0x24002400810081, 0x428100004281, 0x90066009,
    0x4100001414000041, 0x8118000000001881, 0x2008082001404001, 0x201102010200201,
    0x102040808040201, 0x48001200840021, 0xc03000000c03, 0xa0500a05, 0x4400110000440011,
    0x8080101008080101, 0x2040204008010801, 0x240800102408001, 0x6900060000009,
    0x1400008228000041, 0xcc0000000003003, 0xa0a00005000005, 0x11220022000011,
    0x404080802020101, 0x84008400210021, 0x248100002481, 0x6906009, 0x14410014000041,
    0x110088080081001, 0x4008084001202001, 0x8001042004208001, 0x2010040840800201,
    0x1200480000840021, 0x802401080200401, 0x4020040280100801, 0xc000030000c00003,
    0xa0005000000a0005, 0x2200004488000011, 0x4242000000008181, 0x8002800240014001,
    0x3000000330000003]

private def sig14 : Array ℕ :=
  #[0x330033, 0x50500000505, 0x990099, 0x414100004141, 0x90099009, 0x4100004141000041,
    0x9009000000009009, 0x2800002841000041, 0x1221000000001221, 0x802020801040401,
    0x21001200120021, 0x30c00000c03, 0x5a00a5, 0x114400004411, 0x18188181,
    0x140014040014001, 0x1008800110088001, 0x900006060000009, 0x1428000000008241,
    0x880022040041001, 0x1020201001020201, 0x801020402040801, 0x24001800420081,
    0x128400004821, 0x18422481, 0x140100404104001, 0x18810018000081, 0x140082020084001,
    0x408804010200201, 0x180042020048001, 0x408201040800201, 0x1080402002040801,
    0x804201080400201, 0x4020108002040801, 0x8004021008402001, 0x2040108004020801,
    0x210800408402001, 0x42180024000081, 0x410800208204001, 0xc00c0030000003,
    0x500a00000a00005, 0x88440022000011, 0x404202080800101, 0x4080408002010201,
    0x8004200180042001, 0x6000009006000009, 0x8214000000002841, 0x2002088004401001,
    0x210100201202001, 0x30c000c000003, 0x50000a00a00005, 0xcc0000000033, 0xa0a00505,
    0x4400440000110011, 0x8080010180800101, 0x6000600000090009, 0x8200004182000041,
    0x6006000000009009, 0x8200008241000041, 0x3003000000003003, 0xa00000a05000005,
    0x33000000000033, 0xa0a00000505]

private def sig15 : Array ℕ :=
  #[0xcc0033, 0x505000000505, 0x88118811, 0x4040010140400101, 0x9000900000090009,
    0x2800004128000041, 0x660000000009009, 0x82820041000041, 0x1001200220021001,
    0xc00000c03000003, 0xa50000000000a5, 0x228800004411, 0x12122121, 0x104010404010401,
    0x18008100180081, 0x96000006009, 0x14288241, 0x110044040041001, 0x1008081001808001,
    0x801402040200801, 0x1020040880400201, 0x4800120000840021, 0x8020401008020401,
    0x2040020480100801, 0x4200810000420081, 0x8002100420084001, 0x2400004218000081,
    0x3c000000000c003, 0xaa00050000005, 0x1100002222000011, 0xc0c000000000303,
    0xa000a000050005, 0x221100002211, 0x6060909, 0x14001400410041, 0x188100001881,
    0x9606009, 0x41140014000041, 0x110800808801001, 0x48480021000021, 0x401802080200401,
    0x4080040820100201, 0x8400210000840021, 0x2080401002080401, 0x204204080100801,
    0x4002018002408001, 0x8004100240082001, 0x300000c00c000003, 0xa5000000000a005,
    0x22880044000011, 0x1010020220200101, 0xc000c0000030003, 0xa0000500a00005,
    0x660000000099, 0x82824141, 0x4004400410011001, 0x8100008181000081,
    0x6009000000006009, 0x8200002814000041, 0x2112000000001221, 0x208080201040401,
    0x3003000300003, 0x50a00000a05]

private def sig16 : Array ℕ :=
  #[0x33000033, 0x505000000000505, 0x88008800110011, 0x212100002121, 0x6090609,
    0x14004100140041, 0x99000009009, 0x41282841, 0x1001044004401001, 0x810100801808001,
    0x21480048000021, 0x1040020880200401, 0x4800840000120021, 0x8020010420800401,
    0x2400420000180081, 0x280014080024001, 0x4002200410088001, 0x8100004242000081,
    0x300c00000000c003, 0xa0000a050000005, 0x1122000000002211, 0x808020204040101,
    0x30003000030003, 0xa0500000a05, 0x660099, 0x141400004141, 0x18811881,
    0x140400101404001, 0x9900090000009, 0x4100002828000041, 0x8448000000001221,
    0x2080802001040401, 0x201201020100201, 0x402010802040801, 0x84001200480021,
    0x30c000000c03, 0xa50a005, 0x44110044000011, 0x1010808008080101, 0x840084020012001,
    0x420800104208001, 0x90060060000009, 0x1400280000820041, 0x880400402201001,
    0x24240081000081, 0x4001028002804001, 0x8004400810022001, 0x2100008484000021,
    0x4218000000002481, 0x8002082004104001, 0x2010010210200201, 0x3000c00000c0003,
    0xa005000a00005, 0x442200008811, 0xc0c00303, 0x5000500000050005, 0x8800001188000011,
    0x6060000000000909, 0x8200820000410041, 0x2002100120021001, 0x600000609000009,
    0xc30000000000c3, 0xa00a00005005]

private def sig17 : Array ℕ :=
  #[0xcc000033, 0x5050000000000505, 0x8800880000110011, 0x2020010120200101,
    0x600060000090009, 0x82004100820041, 0x600600009009, 0xc30000c3, 0x5005000000005005,
    0x8800008811000011, 0x2121000000002121, 0x208020804010401, 0x12002100120021,
    0x90600000609, 0x3c00c3, 0x55000005005, 0x11888811, 0x101404040400101,
    0x1008100880018001, 0x4800002148000021, 0x9060000000000609, 0x2800820000140041,
    0x220011020021001, 0x402020401080801, 0x81004200420081, 0x300c0000c003, 0x5a0000a5,
    0x1144000000004411, 0x808808010100101, 0x120012020012001, 0x408020104080201,
    0x90006000060009, 0x281400008241, 0x42241881, 0x1004041001404001, 0x801108010800801,
    0x120400808402001, 0x48120084000021, 0x4010802008020401, 0x8040080420100201,
    0x2400810000240081, 0x280041020084001, 0x402204010800801, 0x180400202408001,
    0xc3000c0000003, 0x500000a00a000005, 0x8844000000002211, 0x2020808004040101,
    0x210021020012001, 0x402080104020801, 0x90000600600009, 0x3c00000000c3, 0xaa05005,
    0x44440011000011, 0x101808080800101, 0x4008400820012001, 0x8400002184000021,
    0x6090000000000609, 0x8200280000140041, 0x2002011002201001, 0x204040201080801,
    0x300c000c00003, 0x500a0000a005]

private def sig18 : Array ℕ :=
  #[0x330000000033, 0xa0a0505, 0x44004400110011, 0x818100008181, 0x60096009,
    0x1400004114000041, 0x990000000009009, 0x28280041000041, 0x1001022002201001,
    0x804040801020201, 0x21008400840021, 0x421800002481, 0x84124821, 0x4010010410400401,
    0x8100180000180081, 0x2008014008204001, 0x240042010088001, 0x102804040800201,
    0x1008400220048001, 0xc000030c0000003, 0x50a0000000000a05, 0x8800220000440011,
    0x2020101002020101, 0x204020408010801, 0x42008100420081, 0x900600006009, 0x3c0000c3,
    0x550000000005005, 0x88880011000011, 0x101202020200101, 0x408040802010201,
    0x84002100840021, 0x609000000609, 0x82142841, 0x4004011004401001, 0x8010108001080801,
    0x2001084008402001, 0x240100804208001, 0x12840048000021, 0x1040080220800401,
    0xc00c00000300003, 0xa00500a0000005, 0x4400220000880011, 0x8080404002020101,
    0x2004200480018001, 0x4200008142000081, 0x9006000000006009, 0x2800008214000041,
    0x330000000003003, 0xa0a0005000005, 0x11002200220011, 0xc0c00000303, 0xa500a5,
    0x441100004411, 0x90900909, 0x4100410000410041, 0x8008100180081001,
    0x6000006009000009, 0x8241000000008241, 0x2002800840041001, 0x1200001221000021,
    0xc03000000000c03, 0xa0000a00500005]

private def sig19 : Array ℕ :=
  #[0xcc000000000033, 0xa0a000000505, 0x22112211, 0x404010104040101, 0x90009000090009,
    0x284100002841, 0x6609009, 0x14140041000041, 0x1001088008801001, 0x840400801202001,
    0x21840084000021, 0x4010020820800401, 0x8400480000120021, 0x2080010480200401,
    0x4200240000180081, 0x8002014002804001, 0x2004400210088001, 0x30000c0c0000003,
    0x500a00000000a005, 0x8800002244000011, 0x3030000000000303, 0xa000a0000050005,
    0x22001100220011, 0x60600000909, 0xc300c3, 0x500500005005, 0x99000099,
    0x4141000000004141, 0x8008800810011001, 0x2100002121000021, 0x609000000000609,
    0x82002800140041, 0x211200001221, 0x30c0c03, 0x5005000500005, 0x118800008811,
    0x48482121, 0x1040104004010401, 0x810800108108001, 0x60090060000009,
    0x1400820000280041, 0x880044020021001, 0x420200401808001, 0x81420042000081,
    0x1004200880024001, 0x4800008412000021, 0x8124000000002481, 0x2008028004104001,
    0x210012010022001, 0x102080404080201, 0x18004200240081, 0xc300000c003, 0x50a00a05,
    0x1100440000440011, 0x808101080800101, 0x4020402008010801, 0x8040020180400201,
    0x6000900000060009, 0x8200001428000041, 0x2442000000001881, 0x280800201404001,
    0x3300030000003, 0x500000a0a000005]

private def sig20 : Array ℕ :=
  #[0xc300000000c3, 0xa00a5005, 0x4400004411000011, 0x8181000000008181,
    0x2008200840014001, 0x1200002112000021, 0x906000000000609, 0x28008200140041,
    0x33000003003, 0x50a0a05, 0x11004400440011, 0x181800008181, 0x48214821,
    0x1040040110400401, 0x900900000900009, 0x28410028000041, 0x440022080081001,
    0x4080804001020201, 0x8001200420048001, 0x2400001842000081, 0x1284000000004821,
    0x802208010400401, 0x120100202102001, 0xc03000c000003, 0x5000a0000a0005,
    0x884400002211, 0x24248181, 0x410041040014001, 0x1080080110800801, 0x900600000600009,
    0x28140082000041, 0x4004022008801001, 0x8040408001020201, 0x2001800480042001,
    0x4200001824000081, 0x8412000000004821, 0x2080080210400401, 0x300300000300003,
    0xa05000a000005, 0x44002200880011, 0xc0c000000303, 0xa005a005, 0x4400001144000011,
    0x9090000000000909, 0x2800280000410041, 0x220100102201001, 0x6060009000009,
    0x41008200820041, 0xc00c00003003, 0xa50000a5, 0x4411000000004411, 0x8080080810100101,
    0x2100210000210021, 0x208040102080401, 0x6006000900009, 0x418200008241, 0xc00c3003,
    0x5000005005000005, 0x8811000000008811, 0x2020080840400101, 0x1200120000210021,
    0x802040108020401, 0x60000600900009]

private def sig21 : Array ℕ :=
  #[0x3c0000000000c3, 0xaa000005005, 0x11222211, 0x101040404040101, 0x18001800810081,
    0x482100004821, 0x90600609, 0x4100140000140041, 0x8008011008801001,
    0x2040402001080801, 0x201804080400201, 0x4002100820048001, 0x8400001248000021,
    0x30c0000000000c03, 0xa00a00000500005, 0x22110022000011, 0x404020208080101,
    0xc000c000030003, 0xa0050000a005, 0x66000099, 0x1414000000004141, 0x880088010011001,
    0x120200101202001, 0x9060006000009, 0x14002800820041, 0x488400001221, 0x81242481,
    0x4001041004104001, 0x8010010810800801, 0x2100480000480021, 0x208104080200401,
    0x4002042008108001, 0x8040010240800201, 0x3000c000000c0003, 0xa000050a0000005,
    0x4422000000008811, 0x8080020240400101, 0x3000300000030003, 0xa0000050a000005,
    0x66000000000099, 0x828200004141, 0x30033003, 0x500000505000005, 0x99000000000099,
    0x282800004141, 0x12211221, 0x104040101040401, 0x9009000900009, 0x412800002841,
    0x84481221, 0x4010104001040401, 0x8001081008108001, 0x2040010840200801,
    0x1200840000480021, 0x802104020800401, 0x420400208108001, 0xc00300c0000003,
    0x5000a000000a0005, 0x8800004422000011, 0x2424000000008181, 0x280028040014001,
    0x1002200110022001, 0x900000606000009]

private def sig22 : Array ℕ :=
  #[0x30300303, 0x500050000050005, 0x88001100880011, 0x606000000909, 0x82418241,
    0x4004100140041001, 0x9000009009000009, 0x2841000000002841, 0x220800804401001,
    0x12120021000021, 0x401080208020401, 0xc0000c00300003, 0xa500000000a5, 0x22884411,
    0x404404010100101, 0x180018080018001, 0x4008200140082001, 0x9000006006000009,
    0x2814000000008241, 0x220088040041001, 0x1002021001202001, 0x801040204020801,
    0x30000c00c00003, 0x5a00000000a5, 0x88224411, 0x4040040410100101, 0x8100810000810081,
    0x2008400120084001, 0x600006090000009, 0x4182000000008241, 0x8008200240041001,
    0x3000003003000003, 0xa05000000000a05, 0x22008800440011, 0x121200002121, 0xc030c03,
    0x50000500500005, 0x990000000099, 0x28284141, 0x440044010011001, 0x180800101808001,
    0x9600060000009, 0x1400002882000041, 0x4884000000001221, 0x8020208001040401,
    0x2001021002102001, 0x204010804020801, 0x12008400480021, 0x184200002481, 0xc30c003,
    0x50050050000005, 0x1100880000880011, 0x808404020200101, 0x420042080018001,
    0x4080020140800201, 0x9000600000060009, 0x2800001482000041, 0x4224000000001881,
    0x8002028001404001, 0x2001100210022001, 0x300000c0c000003, 0x5a0000000000a5,
    0x882200004411]

private def sig (i : Fin 23) (k : Z) : ℕ :=
  (#[sig0, sig1, sig2, sig3, sig4, sig5, sig6, sig7, sig8, sig9, sig10, sig11, sig12,
          sig13, sig14, sig15, sig16, sig17, sig18, sig19, sig20, sig21,
          sig22][i.val]!).getD
    k.val 0

private def proofAt (i : Fin 23) (k : Z) : Prop :=
  bits (seq i k) = sig i k ∧ ∀ j : Fin 23, sig i k = sig j 0 ↔ i = j ∧ k.val % sz i = 0

private instance instSubspaceSignatures (i : Fin 23) (k : Z) : Decidable (proofAt i k) :=
  by unfold proofAt; infer_instance

private lemma sigAt0 : ∀ k : Z, proofAt 0 k := by decide +kernel

private lemma sigAt1 : ∀ k : Z, proofAt 1 k := by decide +kernel

private lemma sigAt2 : ∀ k : Z, proofAt 2 k := by decide +kernel

private lemma sigAt3 : ∀ k : Z, proofAt 3 k := by decide +kernel

private lemma sigAt4 : ∀ k : Z, proofAt 4 k := by decide +kernel

private lemma sigAt5 : ∀ k : Z, proofAt 5 k := by decide +kernel

private lemma sigAt6 : ∀ k : Z, proofAt 6 k := by decide +kernel

private lemma sigAt7 : ∀ k : Z, proofAt 7 k := by decide +kernel

private lemma sigAt8 : ∀ k : Z, proofAt 8 k := by decide +kernel

private lemma sigAt9 : ∀ k : Z, proofAt 9 k := by decide +kernel

private lemma sigAt10 : ∀ k : Z, proofAt 10 k := by decide +kernel

private lemma sigAt11 : ∀ k : Z, proofAt 11 k := by decide +kernel

private lemma sigAt12 : ∀ k : Z, proofAt 12 k := by decide +kernel

private lemma sigAt13 : ∀ k : Z, proofAt 13 k := by decide +kernel

private lemma sigAt14 : ∀ k : Z, proofAt 14 k := by decide +kernel

private lemma sigAt15 : ∀ k : Z, proofAt 15 k := by decide +kernel

private lemma sigAt16 : ∀ k : Z, proofAt 16 k := by decide +kernel

private lemma sigAt17 : ∀ k : Z, proofAt 17 k := by decide +kernel

private lemma sigAt18 : ∀ k : Z, proofAt 18 k := by decide +kernel

private lemma sigAt19 : ∀ k : Z, proofAt 19 k := by decide +kernel

private lemma sigAt20 : ∀ k : Z, proofAt 20 k := by decide +kernel

private lemma sigAt21 : ∀ k : Z, proofAt 21 k := by decide +kernel

private lemma sigAt22 : ∀ k : Z, proofAt 22 k := by decide +kernel

private lemma sigOK (i : Fin 23) : ∀ k : Z, proofAt i k := by
  fin_cases i
  · exact sigAt0
  · exact sigAt1
  · exact sigAt2
  · exact sigAt3
  · exact sigAt4
  · exact sigAt5
  · exact sigAt6
  · exact sigAt7
  · exact sigAt8
  · exact sigAt9
  · exact sigAt10
  · exact sigAt11
  · exact sigAt12
  · exact sigAt13
  · exact sigAt14
  · exact sigAt15
  · exact sigAt16
  · exact sigAt17
  · exact sigAt18
  · exact sigAt19
  · exact sigAt20
  · exact sigAt21
  · exact sigAt22

private lemma zeroRep (i : Fin 23) : family i 0 = rep i := by
  simp [family, scale, tables.2.2.2.1]

private lemma orderOK (i j : Fin 23) (k : Z) :
    family i k = rep j ↔ i = j ∧ k.val % sz i = 0 := by
  rw [← zeroRep j, ← seqSet, ← seqSet, bits_eq, (sigOK i k).1, (sigOK j 0).1]
  exact (sigOK i k).2 j

private def mark (b c : E) : Prop :=
  let f := triple 1 b c
  b = 0 ∨ c = 0 ∨ b = 1 ∨ c = 1 ∨ b = c ∨ b + c = 1 ∨ bits f = sig (index b c) (phase b c)

private instance instSubspaceCoverTest (b c : E) : Decidable (mark b c) := by
  unfold mark
  infer_instance

private lemma mark0 : ∀ b : E, mark (ofN 0) b := by decide +kernel

private lemma mark1 : ∀ b : E, mark (ofN 1) b := by decide +kernel

private lemma mark2 : ∀ b : E, mark (ofN 2) b := by decide +kernel

private lemma mark3 : ∀ b : E, mark (ofN 3) b := by decide +kernel

private lemma mark4 : ∀ b : E, mark (ofN 4) b := by decide +kernel

private lemma mark5 : ∀ b : E, mark (ofN 5) b := by decide +kernel

private lemma mark6 : ∀ b : E, mark (ofN 6) b := by decide +kernel

private lemma mark7 : ∀ b : E, mark (ofN 7) b := by decide +kernel

private lemma mark8 : ∀ b : E, mark (ofN 8) b := by decide +kernel

private lemma mark9 : ∀ b : E, mark (ofN 9) b := by decide +kernel

private lemma mark10 : ∀ b : E, mark (ofN 10) b := by decide +kernel

private lemma mark11 : ∀ b : E, mark (ofN 11) b := by decide +kernel

private lemma mark12 : ∀ b : E, mark (ofN 12) b := by decide +kernel

private lemma mark13 : ∀ b : E, mark (ofN 13) b := by decide +kernel

private lemma mark14 : ∀ b : E, mark (ofN 14) b := by decide +kernel

private lemma mark15 : ∀ b : E, mark (ofN 15) b := by decide +kernel

private lemma mark16 : ∀ b : E, mark (ofN 16) b := by decide +kernel

private lemma mark17 : ∀ b : E, mark (ofN 17) b := by decide +kernel

private lemma mark18 : ∀ b : E, mark (ofN 18) b := by decide +kernel

private lemma mark19 : ∀ b : E, mark (ofN 19) b := by decide +kernel

private lemma mark20 : ∀ b : E, mark (ofN 20) b := by decide +kernel

private lemma mark21 : ∀ b : E, mark (ofN 21) b := by decide +kernel

private lemma mark22 : ∀ b : E, mark (ofN 22) b := by decide +kernel

private lemma mark23 : ∀ b : E, mark (ofN 23) b := by decide +kernel

private lemma mark24 : ∀ b : E, mark (ofN 24) b := by decide +kernel

private lemma mark25 : ∀ b : E, mark (ofN 25) b := by decide +kernel

private lemma mark26 : ∀ b : E, mark (ofN 26) b := by decide +kernel

private lemma mark27 : ∀ b : E, mark (ofN 27) b := by decide +kernel

private lemma mark28 : ∀ b : E, mark (ofN 28) b := by decide +kernel

private lemma mark29 : ∀ b : E, mark (ofN 29) b := by decide +kernel

private lemma mark30 : ∀ b : E, mark (ofN 30) b := by decide +kernel

private lemma mark31 : ∀ b : E, mark (ofN 31) b := by decide +kernel

private lemma mark32 : ∀ b : E, mark (ofN 32) b := by decide +kernel

private lemma mark33 : ∀ b : E, mark (ofN 33) b := by decide +kernel

private lemma mark34 : ∀ b : E, mark (ofN 34) b := by decide +kernel

private lemma mark35 : ∀ b : E, mark (ofN 35) b := by decide +kernel

private lemma mark36 : ∀ b : E, mark (ofN 36) b := by decide +kernel

private lemma mark37 : ∀ b : E, mark (ofN 37) b := by decide +kernel

private lemma mark38 : ∀ b : E, mark (ofN 38) b := by decide +kernel

private lemma mark39 : ∀ b : E, mark (ofN 39) b := by decide +kernel

private lemma mark40 : ∀ b : E, mark (ofN 40) b := by decide +kernel

private lemma mark41 : ∀ b : E, mark (ofN 41) b := by decide +kernel

private lemma mark42 : ∀ b : E, mark (ofN 42) b := by decide +kernel

private lemma mark43 : ∀ b : E, mark (ofN 43) b := by decide +kernel

private lemma mark44 : ∀ b : E, mark (ofN 44) b := by decide +kernel

private lemma mark45 : ∀ b : E, mark (ofN 45) b := by decide +kernel

private lemma mark46 : ∀ b : E, mark (ofN 46) b := by decide +kernel

private lemma mark47 : ∀ b : E, mark (ofN 47) b := by decide +kernel

private lemma mark48 : ∀ b : E, mark (ofN 48) b := by decide +kernel

private lemma mark49 : ∀ b : E, mark (ofN 49) b := by decide +kernel

private lemma mark50 : ∀ b : E, mark (ofN 50) b := by decide +kernel

private lemma mark51 : ∀ b : E, mark (ofN 51) b := by decide +kernel

private lemma mark52 : ∀ b : E, mark (ofN 52) b := by decide +kernel

private lemma mark53 : ∀ b : E, mark (ofN 53) b := by decide +kernel

private lemma mark54 : ∀ b : E, mark (ofN 54) b := by decide +kernel

private lemma mark55 : ∀ b : E, mark (ofN 55) b := by decide +kernel

private lemma mark56 : ∀ b : E, mark (ofN 56) b := by decide +kernel

private lemma mark57 : ∀ b : E, mark (ofN 57) b := by decide +kernel

private lemma mark58 : ∀ b : E, mark (ofN 58) b := by decide +kernel

private lemma mark59 : ∀ b : E, mark (ofN 59) b := by decide +kernel

private lemma mark60 : ∀ b : E, mark (ofN 60) b := by decide +kernel

private lemma mark61 : ∀ b : E, mark (ofN 61) b := by decide +kernel

private lemma mark62 : ∀ b : E, mark (ofN 62) b := by decide +kernel

private lemma mark63 : ∀ b : E, mark (ofN 63) b := by decide +kernel

private lemma markedAt (a : Fin 64) : ∀ b : E, mark ⟨a⟩ b := by
  fin_cases a
  · exact mark0
  · exact mark1
  · exact mark2
  · exact mark3
  · exact mark4
  · exact mark5
  · exact mark6
  · exact mark7
  · exact mark8
  · exact mark9
  · exact mark10
  · exact mark11
  · exact mark12
  · exact mark13
  · exact mark14
  · exact mark15
  · exact mark16
  · exact mark17
  · exact mark18
  · exact mark19
  · exact mark20
  · exact mark21
  · exact mark22
  · exact mark23
  · exact mark24
  · exact mark25
  · exact mark26
  · exact mark27
  · exact mark28
  · exact mark29
  · exact mark30
  · exact mark31
  · exact mark32
  · exact mark33
  · exact mark34
  · exact mark35
  · exact mark36
  · exact mark37
  · exact mark38
  · exact mark39
  · exact mark40
  · exact mark41
  · exact mark42
  · exact mark43
  · exact mark44
  · exact mark45
  · exact mark46
  · exact mark47
  · exact mark48
  · exact mark49
  · exact mark50
  · exact mark51
  · exact mark52
  · exact mark53
  · exact mark54
  · exact mark55
  · exact mark56
  · exact mark57
  · exact mark58
  · exact mark59
  · exact mark60
  · exact mark61
  · exact mark62
  · exact mark63

private lemma dep (a b : E) (h : (span 1 a b).card = 8) :
    ¬(a = 0 ∨ b = 0 ∨ a = 1 ∨ b = 1 ∨ a = b ∨ a + b = 1) := by
  have hb :
    ∀ x : E,
      (span 1 0 x).card ≠ 8 ∧
        (span 1 x 0).card ≠ 8 ∧
          (span 1 1 x).card ≠ 8 ∧
            (span 1 x 1).card ≠ 8 ∧ (span 1 x x).card ≠ 8 ∧ (span 1 x (1 - x)).card ≠ 8 :=
    by decide +kernel
  rintro (rfl | rfl | rfl | rfl | rfl | e)
  · exact (hb b).1 h
  · exact (hb a).2.1 h
  · exact (hb b).2.2.1 h
  · exact (hb a).2.2.2.1 h
  · exact (hb a).2.2.2.2.1 h
  · have hb' : b = 1 - a := by linear_combination e
    exact (hb a).2.2.2.2.2 (hb' ▸ h)

private lemma normalized (a : Fin 64) (b : E) (h : (span 1 ⟨a⟩ b).card = 8) :
    span 1 ⟨a⟩ b = family (index ⟨a⟩ b) (phase ⟨a⟩ b) := by
  have q := markedAt a b; have nd := dep _ _ h
  rw [← tripleSet, ← seqSet, bits_eq, (sigOK _ _).1]
  rcases q with e | e | e | e | e | e | e
  · exact False.elim (nd (Or.inl e))
  · exact False.elim (nd (Or.inr (Or.inl e)))
  · exact False.elim (nd (Or.inr (Or.inr (Or.inl e))))
  · exact False.elim (nd (Or.inr (Or.inr (Or.inr (Or.inl e)))))
  · exact False.elim (nd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
  · exact False.elim (nd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))
  · exact e

private lemma baseOK :
    (∀ i : Fin 23,
        (rep i).card = 8 ∧
          rep i =
            span (ofN (basisVals i 0)) (ofN (basisVals i 1)) (ofN (basisVals i 2))) ∧
      ∀ b c : E, (span 0 b c).card ≠ 8 := by
  refine ⟨by decide +kernel, ?_⟩; intro b c
  have h : span 0 b c = {0, b, c, b + c} := by ext x; simp [span]
  rw [h]; have h1 := Finset.card_insert_le 0 ({b, c, b + c} : Finset E)
  have h2 := Finset.card_insert_le b ({c, b + c} : Finset E)
  have h3 := Finset.card_insert_le c ({b + c} : Finset E)
  simp only [card_singleton] at h3; omega

private lemma covers (x y z : E) (h : (span x y z).card = 8) :
    ∃ i k, span x y z = family i k := by
  have hx : x ≠ 0 := fun e => (baseOK.2 y z) (e ▸ h)
  have inj : Function.Injective (x⁻¹ * ·) := mul_right_injective₀ (inv_ne_zero hx)
  have eq := scSpan x⁻¹ x y z; rw [inv_mul_cancel₀ hx] at eq
  have hc : (span 1 (x⁻¹ * y) (x⁻¹ * z)).card = 8 := by
    rw [← eq, scale, card_image_of_injective _ inj, h]
  have normed := normalized (x⁻¹ * y).val (x⁻¹ * z) hc
  let i := index (x⁻¹ * y) (x⁻¹ * z); let k := phase (x⁻¹ * y) (x⁻¹ * z)
  refine ⟨i, log x + k, ?_⟩; rw [← eq] at normed
  calc
    _ = scale (1 : E) (span x y z) := by simp [scale]
    _ = scale x (scale x⁻¹ (span x y z)) := by rw [ss, mul_inv_cancel₀ hx]
    _ = scale x (family i k) := (congrArg (scale x) normed)
    _ = family i (log x + k) := by unfold family; rw [ss, tables.2.2.1, tables.1 x hx]

private lemma transport (i : Fin 23) (a b : Z) :
    scale (exp a) (family i b) = family i (a + b) := by
  unfold family
  rw [ss, tables.2.2.1]

private lemma trivial (i : Fin 23) : family i 0 = rep i := by
  rw [family, tables.2.2.2.1]
  simp [scale]

private lemma sameFamily (i j : Fin 23) (k l : Z) :
    family i k = family j l ↔ i = j ∧ (k - l).val % sz i = 0 := by
  refine Iff.trans ?_ (orderOK i j (k - l)); constructor
  · intro h; have y := congrArg (scale (exp (-l))) h
    rw [transport, transport, neg_add_cancel, trivial, add_comm (-l), ←
      sub_eq_add_neg] at y
    exact y
  · intro h; have y := congrArg (scale (exp l)) h
    rw [← trivial j, transport, transport, add_zero, show l + (k - l) = k by
    abel] at y
    exact y

private abbrev J :=
  Fin 1395

private def cls (x : J) : Fin 23 :=
  if x.val < 9 then 0 else Fin.ofNat 23 ((x.val - 9) / 63 + 1)

private def rot (x : J) : Z :=
  if x.val < 9 then (x.val : ℕ) else ((x.val - 9) % 63 : ℕ)

private def space (x : J) : Finset E :=
  family (cls x) (rot x)

private def pack (i : Fin 23) (k : Z) : J :=
  Fin.ofNat 1395 (if i = 0 then k.val % 9 else 9 + 63 * (i.val - 1) + k.val)

private lemma packOK :
    (∀ i : Fin 23, ∀ k : Z, cls (pack i k) = i ∧ (rot (pack i k) - k).val % sz i = 0) ∧
      (∀ x : J, pack (cls x) (rot x) = x) ∧
        (∀ i : Fin 23, ∀ k l : Z, (k - l).val % sz i = 0 → pack i k = pack i l) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩; intro i; by_cases h : i = 0
  · subst i; decide +kernel
  · have e : sz i = 63 := by simp [sz, h]
    intro k l he; rw [e, Nat.mod_eq_of_lt (ZMod.val_lt (k - l))] at he
    have hh : k - l = 0 := ZMod.val_injective 63 he; rw [sub_eq_zero.mp hh]

private lemma common (i : Fin 23) (k : Z) : space (pack i k) = family i k := by
  have e := packOK.1 i k; apply (sameFamily ..).mpr; exact ⟨e.1, by rw [e.1]; exact e.2⟩

private lemma injSpace : Function.Injective space := by
  intro x y he
  obtain ⟨hc, hr⟩ := (sameFamily ..).mp he; rw [← packOK.2.1 x, ← packOK.2.1 y, hc]
  rw [hc] at hr; exact packOK.2.2 _ _ _ hr

private lemma spaces (V : Finset E) :
    (∃ a b c : E, V = span a b c ∧ V.card = 8) ↔ ∃! x : J, space x = V := by
  constructor
  · rintro ⟨a, b, c, rfl, h⟩; obtain ⟨i, k, e⟩ := covers a b c h
    exact
      ⟨pack i k, (common i k).trans e.symm, fun j hj =>
        injSpace (hj.trans (e.trans (common i k).symm))⟩
  · rintro ⟨x, rfl, _⟩; let i := cls x; let u := exp (rot x); have hr := baseOK.1 i
    refine
      ⟨u * ofN (basisVals i 0), u * ofN (basisVals i 1), u * ofN (basisVals i 2), ?_, ?_⟩
    · change scale u (rep i) = _; rw [hr.2, scSpan]
    · exact
        (card_image_of_injective _ (mul_right_injective₀ (tables.2.1 (rot x)).2)).trans
          hr.1

private def twist (V : Finset E) : Finset E :=
  V.image (fun x => x * x)

private def nxt : Fin 23 → Fin 23 :=
  ![0, 14, 1, 15, 11, 16, 9, 17, 2, 19, 5, 4, 18, 3, 21, 13, 6, 22, 12, 10, 8, 20, 7]

private def adjPhase : Fin 23 → Z :=
  ![0, 0, 0, 0, 2, 0, 12, 0, 62, 0, 11, 59, 0, 57, 41, 3, 18, 35, 24, 23, 46, 37, 0]

private def sector : Fin 23 → Fin 7 :=
  ![0, 1, 1, 2, 3, 4, 4, 5, 1, 4, 4, 3, 6, 2, 1, 2, 4, 5, 6, 4, 1, 1, 5]

private def semisize : Fin 7 → ℕ :=
  ![9, 378, 189, 126, 378, 189, 126]

private def sqList (i : Fin 23) : List E :=
  List.ofFn fun j : Fin 8 => ofN (raw i j) * ofN (raw i j)

private lemma sqSet (i : Fin 23) : (sqList i).toFinset = twist (rep i) := by
  ext x
  simp only [sqList, List.mem_toFinset, List.mem_ofFn, twist, rep, Finset.image_image,
    mem_image, mem_univ, true_and, Function.comp_apply]

private lemma tw0 : bits (sqList 0) = sig (nxt 0) (adjPhase 0) := by decide +kernel

private lemma tw1 : bits (sqList 1) = sig (nxt 1) (adjPhase 1) := by decide +kernel

private lemma tw2 : bits (sqList 2) = sig (nxt 2) (adjPhase 2) := by decide +kernel

private lemma tw3 : bits (sqList 3) = sig (nxt 3) (adjPhase 3) := by decide +kernel

private lemma tw4 : bits (sqList 4) = sig (nxt 4) (adjPhase 4) := by decide +kernel

private lemma tw5 : bits (sqList 5) = sig (nxt 5) (adjPhase 5) := by decide +kernel

private lemma tw6 : bits (sqList 6) = sig (nxt 6) (adjPhase 6) := by decide +kernel

private lemma tw7 : bits (sqList 7) = sig (nxt 7) (adjPhase 7) := by decide +kernel

private lemma tw8 : bits (sqList 8) = sig (nxt 8) (adjPhase 8) := by decide +kernel

private lemma tw9 : bits (sqList 9) = sig (nxt 9) (adjPhase 9) := by decide +kernel

private lemma tw10 : bits (sqList 10) = sig (nxt 10) (adjPhase 10) := by decide +kernel

private lemma tw11 : bits (sqList 11) = sig (nxt 11) (adjPhase 11) := by decide +kernel

private lemma tw12 : bits (sqList 12) = sig (nxt 12) (adjPhase 12) := by decide +kernel

private lemma tw13 : bits (sqList 13) = sig (nxt 13) (adjPhase 13) := by decide +kernel

private lemma tw14 : bits (sqList 14) = sig (nxt 14) (adjPhase 14) := by decide +kernel

private lemma tw15 : bits (sqList 15) = sig (nxt 15) (adjPhase 15) := by decide +kernel

private lemma tw16 : bits (sqList 16) = sig (nxt 16) (adjPhase 16) := by decide +kernel

private lemma tw17 : bits (sqList 17) = sig (nxt 17) (adjPhase 17) := by decide +kernel

private lemma tw18 : bits (sqList 18) = sig (nxt 18) (adjPhase 18) := by decide +kernel

private lemma tw19 : bits (sqList 19) = sig (nxt 19) (adjPhase 19) := by decide +kernel

private lemma tw20 : bits (sqList 20) = sig (nxt 20) (adjPhase 20) := by decide +kernel

private lemma tw21 : bits (sqList 21) = sig (nxt 21) (adjPhase 21) := by decide +kernel

private lemma tw22 : bits (sqList 22) = sig (nxt 22) (adjPhase 22) := by decide +kernel

private lemma twistedRep (i : Fin 23) : twist (rep i) = family (nxt i) (adjPhase i) := by
  rw [← sqSet, ← seqSet, bits_eq, (sigOK ..).1]; fin_cases i
  · exact tw0
  · exact tw1
  · exact tw2
  · exact tw3
  · exact tw4
  · exact tw5
  · exact tw6
  · exact tw7
  · exact tw8
  · exact tw9
  · exact tw10
  · exact tw11
  · exact tw12
  · exact tw13
  · exact tw14
  · exact tw15
  · exact tw16
  · exact tw17
  · exact tw18
  · exact tw19
  · exact tw20
  · exact tw21
  · exact tw22

private lemma squareScale (a : E) (V : Finset E) :
    twist (scale a V) = scale (a * a) (twist V) := by
  simp only [twist, scale, image_image]; congr 1; funext x
  dsimp only [Function.comp_apply]; ring

private lemma iterateFamily (i : Fin 23) (k : Z) (m : ℕ) :
    ∃ u : Z, twist^[m] (family i k) = family (nxt^[m] i) u := by
  induction m with
  | zero => exact ⟨k, rfl⟩
  | succ m ih =>
    obtain ⟨u, he⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he]
    let j := nxt^[m] i
    exact
      ⟨u + u + adjPhase j, by
        change twist (scale (exp u) (rep j)) = _
        rw [squareScale, twistedRep, ← tables.2.2.1, transport]⟩

private lemma iterSector (i : Fin 23) (m : ℕ) : sector (nxt^[m] i) = sector i := by
  have s : ∀ j : Fin 23, sector (nxt j) = sector j := by decide +kernel
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', s, ih]

private lemma gap :
    ∀ i j : Fin 23, sector i = sector j → ∃ m : Fin 6, nxt^[m.val] i = j := by
  decide +kernel

private lemma scalar (i j : Fin 23) (k l : Z) :
    (∃ a : E, a ≠ 0 ∧ scale a (family i k) = family j l) ↔ i = j := by
  constructor
  · rintro ⟨a, ha, h⟩; rw [← tables.1 a ha, transport] at h
    exact ((sameFamily ..).mp h).1
  · rintro rfl; exact ⟨exp (l - k), (tables.2.1 _).2, by rw [transport, sub_add_cancel]⟩

private lemma semi (x y : J) :
    (∃ m : ℕ, ∃ a : E, a ≠ 0 ∧ scale a (twist^[m] (space x)) = space y) ↔
      sector (cls x) = sector (cls y) := by
  constructor
  · rintro ⟨m, a, ha, h⟩; obtain ⟨u, he⟩ := iterateFamily (cls x) (rot x) m
    change scale a (twist^[m] (family (cls x) (rot x))) = family (cls y) (rot y) at h
    rw [he] at h; have eq := (scalar ..).mp ⟨a, ha, h⟩
    exact (iterSector _ _).symm.trans (congrArg sector eq)
  · intro h; obtain ⟨m, hm⟩ := gap _ _ h
    obtain ⟨u, he⟩ := iterateFamily (cls x) (rot x) m.val
    obtain ⟨a, ha, h⟩ := (scalar _ _ u (rot y)).mpr hm
    exact
      ⟨m.val, a, ha, by
        change scale a (twist^[m.val] (family (cls x) (rot x))) = _
        rw [he]; exact h⟩

private lemma census :
    (∀ i : Fin 23, (univ.filter fun x : J => cls x = i).card = sz i) ∧
      ∀ g : Fin 7, (univ.filter fun x : J => sector (cls x) = g).card = semisize g := by
  constructor
  · intro i; fin_cases i <;> decide +kernel
  · intro g; fin_cases g <;> decide +kernel

private def coeffs : Fin 23 → Fin 3 → ℕ :=
  ![![0, 0, 1], ![50, 36, 23], ![41, 38, 14], ![14, 22, 25], ![1, 59, 59], ![38, 11, 44],
    ![61, 9, 53], ![26, 57, 34], ![29, 44, 48], ![6, 46, 41], ![33, 30, 62],
    ![46, 51, 28], ![9, 3, 11], ![18, 1, 18], ![56, 32, 25], ![23, 24, 14], ![36, 6, 35],
    ![11, 62, 52], ![2, 5, 6], ![20, 39, 50], ![15, 33, 47], ![60, 19, 46], ![31, 51, 45]]

private def A (i : Fin 23) : E :=
  ofN (coeffs i 0)

private def B (i : Fin 23) : E :=
  ofN (coeffs i 1)

private def D (i : Fin 23) : E :=
  ofN (coeffs i 2)

private noncomputable def Pspace (V : Finset E) : E[X] :=
  ∏ x ∈ V, (X - C x)

private noncomputable def linearized (a b c : E) : E[X] :=
  X ^ 8 + C a * X ^ 4 + C b * X ^ 2 + C c * X

private def valueOK (i : Fin 23) : Prop :=
  ∀ x : E, ∏ y ∈ rep i, (x - y) = x ^ 8 + A i * x ^ 4 + B i * x ^ 2 + D i * x

private instance instSubspaceValue (i : Fin 23) : Decidable (valueOK i) := by
  unfold valueOK
  infer_instance

private lemma pv0 : valueOK 0 := by decide +kernel

private lemma pv1 : valueOK 1 := by decide +kernel

private lemma pv2 : valueOK 2 := by decide +kernel

private lemma pv3 : valueOK 3 := by decide +kernel

private lemma pv4 : valueOK 4 := by decide +kernel

private lemma pv5 : valueOK 5 := by decide +kernel

private lemma pv6 : valueOK 6 := by decide +kernel

private lemma pv7 : valueOK 7 := by decide +kernel

private lemma pv8 : valueOK 8 := by decide +kernel

private lemma pv9 : valueOK 9 := by decide +kernel

private lemma pv10 : valueOK 10 := by decide +kernel

private lemma pv11 : valueOK 11 := by decide +kernel

private lemma pv12 : valueOK 12 := by decide +kernel

private lemma pv13 : valueOK 13 := by decide +kernel

private lemma pv14 : valueOK 14 := by decide +kernel

private lemma pv15 : valueOK 15 := by decide +kernel

private lemma pv16 : valueOK 16 := by decide +kernel

private lemma pv17 : valueOK 17 := by decide +kernel

private lemma pv18 : valueOK 18 := by decide +kernel

private lemma pv19 : valueOK 19 := by decide +kernel

private lemma pv20 : valueOK 20 := by decide +kernel

private lemma pv21 : valueOK 21 := by decide +kernel

private lemma pv22 : valueOK 22 := by decide +kernel

private lemma allValues (i : Fin 23) : valueOK i := by
  fin_cases i
  · exact pv0
  · exact pv1
  · exact pv2
  · exact pv3
  · exact pv4
  · exact pv5
  · exact pv6
  · exact pv7
  · exact pv8
  · exact pv9
  · exact pv10
  · exact pv11
  · exact pv12
  · exact pv13
  · exact pv14
  · exact pv15
  · exact pv16
  · exact pv17
  · exact pv18
  · exact pv19
  · exact pv20
  · exact pv21
  · exact pv22

private lemma repValue (i : Fin 23) (x : E) :
    ∏ y ∈ rep i, (x - y) = x ^ 8 + A i * x ^ 4 + B i * x ^ 2 + D i * x := allValues i x

private lemma identPoly (V : Finset E) (hV : V.card = 8) (a b c : E)
    (h : ∀ x : E, ∏ w ∈ V, (x - w) = x ^ 8 + a * x ^ 4 + b * x ^ 2 + c * x) :
    Pspace V = linearized a b c := by
  apply
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := (id : E → E))
      Function.injective_id
  · intro x
    simpa only [Pspace, linearized, eval_prod, eval_sub, eval_X, eval_C, eval_add,
      eval_pow, eval_mul, id_eq] using h x
  · have hp : (Pspace V).natDegree = 8 := by
      rw [Pspace, natDegree_finsetProd_X_sub_C_eq_card, hV]
    have hq : (linearized a b c).natDegree ≤ 8 := by unfold linearized; compute_degree
    have card : Fintype.card E = 64 := by decide +kernel
    exact lt_of_le_of_lt (max_le hp.le hq) (by omega)

private lemma scaledValue (i : Fin 23) (u : E) (hu : u ≠ 0) (x : E) :
    ∏ y ∈ scale u (rep i), (x - y) =
      x ^ 8 + (u ^ 4 * A i) * x ^ 4 + (u ^ 6 * B i) * x ^ 2 + (u ^ 7 * D i) * x := by
  rw [scale, prod_image (fun a _ b _ h => mul_left_cancel₀ hu h)]
  have prod : ∏ y ∈ rep i, (x - u * y) = u ^ 8 * ∏ y ∈ rep i, (x / u - y) := by
    simp_rw [show ∀ y : E, x - u * y = u * (x / u - y) from fun y => by
    field_simp]
    rw [prod_mul_distrib, prod_const, (baseOK.1 i).1]
  rw [prod, repValue]; field_simp

private lemma scaledPoly (x : J) :
    let i := cls x
    let u := exp (rot x)
    Pspace (space x) = linearized (u ^ 4 * A i) (u ^ 6 * B i) (u ^ 7 * D i) := by
  dsimp only
  have c : (space x).card = 8 :=
    (card_image_of_injective _ (mul_right_injective₀ (tables.2.1 (rot x)).2)).trans
      (baseOK.1 _).1
  exact identPoly _ c _ _ _ (scaledValue _ _ (tables.2.1 _).2)

private lemma vanishing :
    (∀ i : Fin 23, D i ≠ 0 ∧ (A i = 0 ↔ i = 0) ∧ (B i = 0 ↔ i = 0)) ∧
      rep 0 = univ.filter (fun z : E => z ^ 8 = z) :=
  by decide +kernel

private lemma fEight (x : J) :
    (∃ s : E, s ≠ 0 ∧ scale s (univ.filter fun z : E => z ^ 8 = z) = space x) ↔
      cls x = 0 := by
  rw [← vanishing.2, ← zeroRep (0 : Fin 23)]
  exact (scalar 0 (cls x) 0 (rot x)).trans eq_comm

private lemma nonzero (x : J) :
    let i := cls x
    let u := exp (rot x)
    u ^ 7 * D i ≠ 0 ∧ (u ^ 4 * A i = 0 ↔ i = 0) ∧ (u ^ 6 * B i = 0 ↔ i = 0) := by
  dsimp only; have hu : exp (rot x) ≠ 0 := (tables.2.1 _).2
  have h := vanishing.1 (cls x)
  exact
    ⟨mul_ne_zero (pow_ne_zero _ hu) h.1, by
      rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hu), h.2.1], by
      rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hu), h.2.2]⟩

/-- **Semilinear orbits of three-dimensional subspace exponentials over 𝔽₂.**
Write $K=\mathbf F_2[\alpha]/(\alpha^6+\alpha+1)$. For every three-dimensional
subspace $W$ over 𝔽₂ the product $P_W(X)=\prod_{w\in W}(X-w)$ has the form
$X^8+aX^4+bX^2+cX$ with $c\ne0$, so $P_W/c$ has linear coefficient one.
Exactly nine of the $1395$ spaces have $a=b=0$: they are the scalar multiples
of $\mathbf F_8=\{x\in K:x^8=x\}$. At every other space both $a$ and $b$ are nonzero.

The scalar orbits have sizes nine once and 63 twenty-two times. Adjoining
Frobenius $x\mapsto x^2$ gives one orbit of size nine and two each of sizes
126, 189 and 378. A basis can be scaled to contain one. Comparing these
normalized spaces gives scalar representatives; squaring permutes their orbits.

Source: posed as an exercise in W. Dale Brownawell and Matthew Papanikolas,
[Transcendence in positive characteristic](https://swc-math.github.io/aws/2008/08BrownawellPapanikolasNotes.pdf#page=3),
§2.3.1 and Exercise 2.3.2, p. 3. The exercise gives the finite normalized product.
The coefficient dichotomy and both orbit counts are derived here. -/
public theorem semilinear_orbits_of_three_space_exponentials_over_f2_to_the_sixth :
    ∃ (K : Type) (F : Field K) (T : Fintype K) (de : DecidableEq K),
      letI := F
      letI := T
      letI := de
      let scale (u : K) (V : Finset K) := V.image (u * ·)
      let twist (V : Finset K) := V.image (fun z => z * z)
      Fintype.card K = 64 ∧
        (2 : K) = 0 ∧
          (∃ a : K, a ^ 6 + a + 1 = 0 ∧ ∀ z : K, z ≠ 0 → ∃ k : Fin 63, a ^ k.val = z) ∧
            ∃ (W : Fin 1395 → Finset K) (s : Fin 1395 → Fin 23) (g : Fin 23 → Fin 7),
              Function.Injective W ∧
                (∀ V : Finset K,
                    (∃ a b c : K,
                        V = {0, a, b, c, a + b, b + c, a + c, a + b + c} ∧ V.card = 8) ↔
                      ∃! x, W x = V) ∧
                  (∀ x y, (∃ u : K, u ≠ 0 ∧ scale u (W x) = W y) ↔ s x = s y) ∧
                    (∀ i,
                        (univ.filter (fun x => s x = i)).card =
                          (if i = 0 then 9 else 63)) ∧
                      (∀ x y,
                          (∃ m : ℕ, ∃ u : K, u ≠ 0 ∧ scale u (twist^[m] (W x)) = W y) ↔
                            g (s x) = g (s y)) ∧
                        (∀ r,
                            (univ.filter (fun x => g (s x) = r)).card =
                              (![9, 378, 189, 126, 378, 189, 126] : Fin 7 → ℕ) r) ∧
                          ∀ x,
                            let V := W x
                            ∃ a b c : K,
                              (∏ w ∈ V, (X - C w)) =
                                  X ^ 8 + C a * X ^ 4 + C b * X ^ 2 + C c * X ∧
                                c ≠ 0 ∧
                                  (a = 0 ↔ s x = 0) ∧
                                    (b = 0 ↔ s x = 0) ∧
                                      ((∃ u : K,
                                          u ≠ 0 ∧
                                            scale u (univ.filter fun z => z ^ 8 = z) =
                                              V) ↔
                                        s x = 0) := by
  refine
    ⟨E, inferInstance, inferInstance, inferInstance, by decide +kernel, by decide +kernel,
      ?_, space, cls, sector, injSpace, spaces, fun x y => scalar .., census.1, semi,
      census.2, ?_⟩
  · exact
      ⟨exp 1, by decide +kernel, fun z hz =>
        ⟨⟨(log z).val, (log z).isLt⟩, by
          rw [show ∀ k : Fin 63, (exp 1) ^ k.val = exp (k.val : ℕ) from by
              decide +kernel]
          simpa using tables.1 z hz⟩⟩
  · intro x; have h := nonzero x
    exact ⟨_, _, _, scaledPoly x, h.1, h.2.1, h.2.2, fEight x⟩


end SubspaceExponentialsOverSixtyFour
