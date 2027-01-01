/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Classify quadratic four-cycle lifts at thirty-one -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def step (m c x : ℕ) : ℕ :=
  (x * x + c) % m

private def four (m c x : ℕ) : ℕ :=
  let f := step m c;
  f (f (f (f x)))

private def basePt (c x : ℕ) : Bool :=
  decide (four 31 c x = x ∧ step 31 c (step 31 c x) ≠ x)

private def mult (c x : ℕ) : ℕ :=
  let f := step 31 c;
  (16 * x * f x * f (f x) * f (f (f x))) % 31

private def liftsAt (c x : ℕ) : List ℕ :=
  (List.range 31).filter
    (fun t ↦
      let y := x + 31 * t;
      decide (four 961 c y = y))

private def countC (c : ℕ) : ℕ :=
  (((List.range 31).filter (basePt (c % 31))).map (fun x ↦ (liftsAt c x).length)).sum

private def special (c x : ℕ) : Bool :=
  decide
    ((c = 17 ∧ x ∈ ([2, 4, 21, 24] : List ℕ)) ∨ (c = 26 ∧ x ∈ ([4, 11, 23, 28] : List ℕ)))

private def valsG0 : Array ℕ :=
  #[12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG1 : Array ℕ :=
  #[0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12]

private def valsG2 : Array ℕ :=
  #[0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG3 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0]

private def valsG4 : Array ℕ :=
  #[0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG5 : Array ℕ :=
  #[0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0]

private def valsG6 : Array ℕ :=
  #[4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG7 : Array ℕ :=
  #[0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4]

private def valsG8 : Array ℕ :=
  #[0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG9 : Array ℕ :=
  #[0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0]

private def valsG10 : Array ℕ :=
  #[0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG11 : Array ℕ :=
  #[4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0]

private def valsG12 : Array ℕ :=
  #[0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

private def valsG13 : Array ℕ :=
  #[0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0]

private def valsG14 : Array ℕ :=
  #[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0]

private def valsG15 : Array ℕ :=
  #[0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4]

private def valsG16 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0]

private def valsG17 : Array ℕ :=
  #[4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0]

private def valsG18 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4]

private def valsG19 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0]

private def valsG20 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0]

private def valsG21 : Array ℕ :=
  #[0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0]

private def valsG22 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0]

private def valsG23 : Array ℕ :=
  #[0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0]

private def valsG24 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0]

private def valsG25 : Array ℕ :=
  #[0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0]

private def valsG26 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0]

private def valsG27 : Array ℕ :=
  #[4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]

private def valsG28 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4]

private def valsG29 : Array ℕ :=
  #[0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]

private def valsG30 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0]

private def valsG31 : Array ℕ :=
  #[12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG32 : Array ℕ :=
  #[0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12]

private def valsG33 : Array ℕ :=
  #[0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG34 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0]

private def valsG35 : Array ℕ :=
  #[0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG36 : Array ℕ :=
  #[0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0]

private def valsG37 : Array ℕ :=
  #[4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG38 : Array ℕ :=
  #[0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4]

private def valsG39 : Array ℕ :=
  #[0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def valsG40 : Array ℕ :=
  #[0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0]

private def valsG41 : Array ℕ :=
  #[0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 124, 0, 0, 0]

private def valsG42 : Array ℕ :=
  #[4, 0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0]

private def valsG43 : Array ℕ :=
  #[0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]

private def valsG44 : Array ℕ :=
  #[0, 0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0]

private def valsG45 : Array ℕ :=
  #[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0]

private def valsG46 : Array ℕ :=
  #[0, 4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4]

private def valsG47 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0]

private def valsG48 : Array ℕ :=
  #[4, 0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0]

private def valsG49 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4]

private def valsG50 : Array ℕ :=
  #[0, 0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0]

private def valsG51 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0]

private def valsG52 : Array ℕ :=
  #[0, 0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0]

private def valsG53 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0]

private def valsG54 : Array ℕ :=
  #[0, 0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0]

private def valsG55 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0]

private def valsG56 : Array ℕ :=
  #[0, 4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0]

private def valsG57 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0]

private def valsG58 : Array ℕ :=
  #[4, 0, 12, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]

private def valsG59 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 124, 0, 0, 4]

private def valsG60 : Array ℕ :=
  #[0]

private def vals (n : ℕ) : ℕ :=
  let bank : Fin 61 → Array ℕ :=
    ![valsG0, valsG1, valsG2, valsG3, valsG4, valsG5, valsG6, valsG7, valsG8, valsG9, valsG10,
      valsG11, valsG12, valsG13, valsG14, valsG15, valsG16, valsG17, valsG18, valsG19,
      valsG20, valsG21, valsG22, valsG23, valsG24, valsG25, valsG26, valsG27, valsG28,
      valsG29, valsG30, valsG31, valsG32, valsG33, valsG34, valsG35, valsG36, valsG37,
      valsG38, valsG39, valsG40, valsG41, valsG42, valsG43, valsG44, valsG45, valsG46,
      valsG47, valsG48, valsG49, valsG50, valsG51, valsG52, valsG53, valsG54, valsG55,
      valsG56, valsG57, valsG58, valsG59, valsG60];
  (bank (Fin.ofNat 61 (n / 16)))[n % 16]!

private def rowC (c : ℕ) : Prop :=
  countC c = vals c ∧
    ((List.range 31).filter (basePt (c % 31))).all
        (fun x ↦
          if mult (c % 31) x = 1 then
            decide (liftsAt c x = (if c = 668 ∨ c = 956 then List.range 31 else []))
          else decide ((liftsAt c x).length = 1)) =
      true

private theorem checkCC0 : ∀ t : Fin 6, rowC (0 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC1 : ∀ t : Fin 6, rowC (6 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC2 : ∀ t : Fin 6, rowC (12 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC3 : ∀ t : Fin 6, rowC (18 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC4 : ∀ t : Fin 6, rowC (24 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC5 : ∀ t : Fin 6, rowC (30 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC6 : ∀ t : Fin 6, rowC (36 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC7 : ∀ t : Fin 6, rowC (42 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC8 : ∀ t : Fin 6, rowC (48 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC9 : ∀ t : Fin 6, rowC (54 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC10 : ∀ t : Fin 6, rowC (60 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC11 : ∀ t : Fin 6, rowC (66 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC12 : ∀ t : Fin 6, rowC (72 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC13 : ∀ t : Fin 6, rowC (78 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC14 : ∀ t : Fin 6, rowC (84 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC15 : ∀ t : Fin 6, rowC (90 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC16 : ∀ t : Fin 6, rowC (96 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC17 : ∀ t : Fin 6, rowC (102 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC18 : ∀ t : Fin 6, rowC (108 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC19 : ∀ t : Fin 6, rowC (114 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC20 : ∀ t : Fin 6, rowC (120 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC21 : ∀ t : Fin 6, rowC (126 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC22 : ∀ t : Fin 6, rowC (132 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC23 : ∀ t : Fin 6, rowC (138 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC24 : ∀ t : Fin 6, rowC (144 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC25 : ∀ t : Fin 6, rowC (150 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC26 : ∀ t : Fin 6, rowC (156 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC27 : ∀ t : Fin 6, rowC (162 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC28 : ∀ t : Fin 6, rowC (168 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC29 : ∀ t : Fin 6, rowC (174 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC30 : ∀ t : Fin 6, rowC (180 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC31 : ∀ t : Fin 6, rowC (186 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC32 : ∀ t : Fin 6, rowC (192 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC33 : ∀ t : Fin 6, rowC (198 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC34 : ∀ t : Fin 6, rowC (204 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC35 : ∀ t : Fin 6, rowC (210 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC36 : ∀ t : Fin 6, rowC (216 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC37 : ∀ t : Fin 6, rowC (222 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC38 : ∀ t : Fin 6, rowC (228 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC39 : ∀ t : Fin 6, rowC (234 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC40 : ∀ t : Fin 6, rowC (240 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC41 : ∀ t : Fin 6, rowC (246 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC42 : ∀ t : Fin 6, rowC (252 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC43 : ∀ t : Fin 6, rowC (258 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC44 : ∀ t : Fin 6, rowC (264 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC45 : ∀ t : Fin 6, rowC (270 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC46 : ∀ t : Fin 6, rowC (276 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC47 : ∀ t : Fin 6, rowC (282 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC48 : ∀ t : Fin 6, rowC (288 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC49 : ∀ t : Fin 6, rowC (294 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC50 : ∀ t : Fin 6, rowC (300 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC51 : ∀ t : Fin 6, rowC (306 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC52 : ∀ t : Fin 6, rowC (312 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC53 : ∀ t : Fin 6, rowC (318 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC54 : ∀ t : Fin 6, rowC (324 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC55 : ∀ t : Fin 6, rowC (330 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC56 : ∀ t : Fin 6, rowC (336 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC57 : ∀ t : Fin 6, rowC (342 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC58 : ∀ t : Fin 6, rowC (348 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC59 : ∀ t : Fin 6, rowC (354 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC60 : ∀ t : Fin 6, rowC (360 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC61 : ∀ t : Fin 6, rowC (366 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC62 : ∀ t : Fin 6, rowC (372 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC63 : ∀ t : Fin 6, rowC (378 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC64 : ∀ t : Fin 6, rowC (384 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC65 : ∀ t : Fin 6, rowC (390 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC66 : ∀ t : Fin 6, rowC (396 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC67 : ∀ t : Fin 6, rowC (402 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC68 : ∀ t : Fin 6, rowC (408 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC69 : ∀ t : Fin 6, rowC (414 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC70 : ∀ t : Fin 6, rowC (420 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC71 : ∀ t : Fin 6, rowC (426 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC72 : ∀ t : Fin 6, rowC (432 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC73 : ∀ t : Fin 6, rowC (438 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC74 : ∀ t : Fin 6, rowC (444 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC75 : ∀ t : Fin 6, rowC (450 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC76 : ∀ t : Fin 6, rowC (456 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC77 : ∀ t : Fin 6, rowC (462 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC78 : ∀ t : Fin 6, rowC (468 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC79 : ∀ t : Fin 6, rowC (474 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC80 : ∀ t : Fin 6, rowC (480 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC81 : ∀ t : Fin 6, rowC (486 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC82 : ∀ t : Fin 6, rowC (492 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC83 : ∀ t : Fin 6, rowC (498 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC84 : ∀ t : Fin 6, rowC (504 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC85 : ∀ t : Fin 6, rowC (510 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC86 : ∀ t : Fin 6, rowC (516 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC87 : ∀ t : Fin 6, rowC (522 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC88 : ∀ t : Fin 6, rowC (528 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC89 : ∀ t : Fin 6, rowC (534 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC90 : ∀ t : Fin 6, rowC (540 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC91 : ∀ t : Fin 6, rowC (546 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC92 : ∀ t : Fin 6, rowC (552 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC93 : ∀ t : Fin 6, rowC (558 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC94 : ∀ t : Fin 6, rowC (564 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC95 : ∀ t : Fin 6, rowC (570 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC96 : ∀ t : Fin 6, rowC (576 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC97 : ∀ t : Fin 6, rowC (582 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC98 : ∀ t : Fin 6, rowC (588 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC99 : ∀ t : Fin 6, rowC (594 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC100 : ∀ t : Fin 6, rowC (600 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC101 : ∀ t : Fin 6, rowC (606 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC102 : ∀ t : Fin 6, rowC (612 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC103 : ∀ t : Fin 6, rowC (618 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC104 : ∀ t : Fin 6, rowC (624 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC105 : ∀ t : Fin 6, rowC (630 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC106 : ∀ t : Fin 6, rowC (636 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC107 : ∀ t : Fin 6, rowC (642 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC108 : ∀ t : Fin 6, rowC (648 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC109 : ∀ t : Fin 6, rowC (654 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC110 : ∀ t : Fin 6, rowC (660 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC111 : ∀ t : Fin 6, rowC (666 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC112 : ∀ t : Fin 6, rowC (672 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC113 : ∀ t : Fin 6, rowC (678 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC114 : ∀ t : Fin 6, rowC (684 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC115 : ∀ t : Fin 6, rowC (690 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC116 : ∀ t : Fin 6, rowC (696 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC117 : ∀ t : Fin 6, rowC (702 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC118 : ∀ t : Fin 6, rowC (708 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC119 : ∀ t : Fin 6, rowC (714 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC120 : ∀ t : Fin 6, rowC (720 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC121 : ∀ t : Fin 6, rowC (726 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC122 : ∀ t : Fin 6, rowC (732 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC123 : ∀ t : Fin 6, rowC (738 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC124 : ∀ t : Fin 6, rowC (744 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC125 : ∀ t : Fin 6, rowC (750 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC126 : ∀ t : Fin 6, rowC (756 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC127 : ∀ t : Fin 6, rowC (762 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC128 : ∀ t : Fin 6, rowC (768 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC129 : ∀ t : Fin 6, rowC (774 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC130 : ∀ t : Fin 6, rowC (780 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC131 : ∀ t : Fin 6, rowC (786 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC132 : ∀ t : Fin 6, rowC (792 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC133 : ∀ t : Fin 6, rowC (798 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC134 : ∀ t : Fin 6, rowC (804 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC135 : ∀ t : Fin 6, rowC (810 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC136 : ∀ t : Fin 6, rowC (816 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC137 : ∀ t : Fin 6, rowC (822 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC138 : ∀ t : Fin 6, rowC (828 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC139 : ∀ t : Fin 6, rowC (834 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC140 : ∀ t : Fin 6, rowC (840 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC141 : ∀ t : Fin 6, rowC (846 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC142 : ∀ t : Fin 6, rowC (852 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC143 : ∀ t : Fin 6, rowC (858 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC144 : ∀ t : Fin 6, rowC (864 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC145 : ∀ t : Fin 6, rowC (870 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC146 : ∀ t : Fin 6, rowC (876 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC147 : ∀ t : Fin 6, rowC (882 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC148 : ∀ t : Fin 6, rowC (888 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC149 : ∀ t : Fin 6, rowC (894 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC150 : ∀ t : Fin 6, rowC (900 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC151 : ∀ t : Fin 6, rowC (906 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC152 : ∀ t : Fin 6, rowC (912 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC153 : ∀ t : Fin 6, rowC (918 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC154 : ∀ t : Fin 6, rowC (924 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC155 : ∀ t : Fin 6, rowC (930 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC156 : ∀ t : Fin 6, rowC (936 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC157 : ∀ t : Fin 6, rowC (942 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC158 : ∀ t : Fin 6, rowC (948 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC159 : ∀ t : Fin 6, rowC (954 + t.val) := by unfold rowC; decide +kernel

private theorem checkCC160 : ∀ t : Fin 1, rowC (960 + t.val) := by unfold rowC; decide +kernel

/-- If every row of each of `k` consecutive blocks of width `w` starting at `a` satisfies
`rowC`, then so does every row in their combined range. -/
private theorem checkBlocks {a k w : ℕ}
    (h : ∀ b : Fin k, ∀ t : Fin w, rowC (a + w * b.val + t.val))
    (i : Fin (k * w)) : rowC (a + i.val) := by
  rw [← Nat.div_add_mod i.val w, ← Nat.add_assoc]
  exact h i.divNat i.modNat

/-- Five six-row certificates starting at `a`, `a + 6`, `a + 12`, `a + 18` and `a + 24`
certify all thirty rows starting at `a`. -/
private theorem checkThirty {a : ℕ} (h₀ : ∀ t : Fin 6, rowC (a + t.val))
    (h₁ : ∀ t : Fin 6, rowC (a + 6 + t.val)) (h₂ : ∀ t : Fin 6, rowC (a + 12 + t.val))
    (h₃ : ∀ t : Fin 6, rowC (a + 18 + t.val)) (h₄ : ∀ t : Fin 6, rowC (a + 24 + t.val)) :
    ∀ i : Fin 30, rowC (a + i.val) := by
  apply checkBlocks (k := 5) (w := 6)
  intro b
  fin_cases b
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

private theorem checkC (n : ℕ) (hn : n ≤ 960) : rowC n := by
  have h : ∀ b : Fin 32, ∀ t : Fin 30, rowC (0 + 30 * b.val + t.val) := by
    intro b
    fin_cases b
    · exact checkThirty checkCC0 checkCC1 checkCC2 checkCC3 checkCC4
    · exact checkThirty checkCC5 checkCC6 checkCC7 checkCC8 checkCC9
    · exact checkThirty checkCC10 checkCC11 checkCC12 checkCC13 checkCC14
    · exact checkThirty checkCC15 checkCC16 checkCC17 checkCC18 checkCC19
    · exact checkThirty checkCC20 checkCC21 checkCC22 checkCC23 checkCC24
    · exact checkThirty checkCC25 checkCC26 checkCC27 checkCC28 checkCC29
    · exact checkThirty checkCC30 checkCC31 checkCC32 checkCC33 checkCC34
    · exact checkThirty checkCC35 checkCC36 checkCC37 checkCC38 checkCC39
    · exact checkThirty checkCC40 checkCC41 checkCC42 checkCC43 checkCC44
    · exact checkThirty checkCC45 checkCC46 checkCC47 checkCC48 checkCC49
    · exact checkThirty checkCC50 checkCC51 checkCC52 checkCC53 checkCC54
    · exact checkThirty checkCC55 checkCC56 checkCC57 checkCC58 checkCC59
    · exact checkThirty checkCC60 checkCC61 checkCC62 checkCC63 checkCC64
    · exact checkThirty checkCC65 checkCC66 checkCC67 checkCC68 checkCC69
    · exact checkThirty checkCC70 checkCC71 checkCC72 checkCC73 checkCC74
    · exact checkThirty checkCC75 checkCC76 checkCC77 checkCC78 checkCC79
    · exact checkThirty checkCC80 checkCC81 checkCC82 checkCC83 checkCC84
    · exact checkThirty checkCC85 checkCC86 checkCC87 checkCC88 checkCC89
    · exact checkThirty checkCC90 checkCC91 checkCC92 checkCC93 checkCC94
    · exact checkThirty checkCC95 checkCC96 checkCC97 checkCC98 checkCC99
    · exact checkThirty checkCC100 checkCC101 checkCC102 checkCC103 checkCC104
    · exact checkThirty checkCC105 checkCC106 checkCC107 checkCC108 checkCC109
    · exact checkThirty checkCC110 checkCC111 checkCC112 checkCC113 checkCC114
    · exact checkThirty checkCC115 checkCC116 checkCC117 checkCC118 checkCC119
    · exact checkThirty checkCC120 checkCC121 checkCC122 checkCC123 checkCC124
    · exact checkThirty checkCC125 checkCC126 checkCC127 checkCC128 checkCC129
    · exact checkThirty checkCC130 checkCC131 checkCC132 checkCC133 checkCC134
    · exact checkThirty checkCC135 checkCC136 checkCC137 checkCC138 checkCC139
    · exact checkThirty checkCC140 checkCC141 checkCC142 checkCC143 checkCC144
    · exact checkThirty checkCC145 checkCC146 checkCC147 checkCC148 checkCC149
    · exact checkThirty checkCC150 checkCC151 checkCC152 checkCC153 checkCC154
    · exact checkThirty checkCC155 checkCC156 checkCC157 checkCC158 checkCC159
  have rows : ∀ i : Fin 960, rowC i.val := by
    simpa only [Nat.zero_add] using checkBlocks h
  exact Fin.addCases (m := 960) (n := 1) (motive := fun i ↦ rowC i.val) rows checkCC160
    ⟨n, Nat.lt_succ_of_le hn⟩

private theorem pointC (C : Fin 961) (x : Fin 31) (h : basePt (C.val % 31) x = true) :
    if mult (C.val % 31) x = 1 then
      liftsAt C x = (if C.val = 668 ∨ C.val = 956 then List.range 31 else [])
    else (liftsAt C x).length = 1 := by
  have r := checkC C (by
  omega)
  have z :=
    List.all_eq_true.mp r.2 x.val (List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt, h⟩);
  by_cases hm : mult (C.val % 31) x = 1
  · simp only [hm, ite_true, decide_eq_true_eq] at z; rw [ite_eq_left hm]; exact z
  · simp only [hm, ite_false, decide_eq_true_eq] at z; rw [ite_eq_right hm]; exact z

private theorem eqCount (C : Fin 961) : countC C = vals C :=
  (checkC C (by omega)).1

private theorem histC :
    ∀ j : Fin 4,
      (List.finRange 961).countP (fun c : Fin 961 ↦ decide (countC c = ![0, 4, 12, 124] j)) =
        ![773, 155, 31, 2] j :=
  by simp only [eqCount]; decide +kernel

private theorem totalC : ((List.finRange 961).map (fun c : Fin 961 ↦ countC c)).sum = 1240 :=
  by simp only [eqCount]; decide +kernel

/-- **Classify quadratic four-cycle lifts at thirty-one**

Let $F_c(x)=x^2+c$. Exactly 40 pairs $(c,x)$ modulo 31 have $x$ of exact period four. For 32
of them the multiplier of the fourth iterate is not one; every lift of $c$ modulo $31^2$ has a
unique period-four lift of $x$. For $c=17$ and $x=2,4,21,24$ only the parameter 668 works. For
$c=26$ and $x=4,11,23,28$ only the parameter 956 works. At these two parameters every one of
the 31 lifts of each respective point works.

Across the 961 parameters, the numbers giving $0,4,12,124$ such points are $773,155,31,2$.
This gives 1240 pairs. Only points whose reduction already has exact period four are counted;
no assertion about rational cycles is needed.

Source: Joseph H. Silverman, [*The Arithmetic of Dynamical Systems*](https://www.math.brown.edu/johsilve/Presentations/KuwaitLecture2007.pdf#page=16)
Kuwait Lecture, Cambridge, 20 February 2007, printed slides 11–12, “Uniform Boundedness” and
“Dynamical Modular Curves,” for pairs with a point of exact period under $x^2+c$. The finite
lifting problem, residue classes and counts are derived here. -/
public theorem quadratic_four_cycle_lifts_at_thirty_one :
    let step (m c x : ℕ) : ℕ := (x * x + c) % m
    let four (m c x : ℕ) : ℕ :=
      let f := step m c;
      f (f (f (f x)))
    let basePt (c x : ℕ) : Bool := decide (four 31 c x = x ∧ step 31 c (step 31 c x) ≠ x)
    let mult (c x : ℕ) : ℕ :=
      let f := step 31 c;
      (16 * x * f x * f (f x) * f (f (f x))) % 31
    let liftsAt (c x : ℕ) : List ℕ :=
      (List.range 31).filter
        (fun t ↦
          let y := x + 31 * t;
          decide (four 961 c y = y))
    let countC (c : ℕ) : ℕ :=
      (((List.range 31).filter (basePt (c % 31))).map (fun x ↦ (liftsAt c x).length)).sum
    let special (c x : ℕ) : Bool :=
      decide
        ((c = 17 ∧ x ∈ ([2, 4, 21, 24] : List ℕ)) ∨ (c = 26 ∧ x ∈ ([4, 11, 23, 28] : List ℕ)))
    ((List.range 31).map (fun c ↦ ((List.range 31).filter (basePt c)).length)).sum = 40 ∧
      (∀ c x : Fin 31, (basePt c x = true ∧ mult c x = 1) ↔ special c x = true) ∧
        (∀ C : Fin 961,
            ∀ x : Fin 31,
              basePt (C.val % 31) x = true →
                if mult (C.val % 31) x = 1 then
                  liftsAt C x = (if C.val = 668 ∨ C.val = 956 then List.range 31 else [])
                else (liftsAt C x).length = 1) ∧
          (∀ j : Fin 4,
              (List.finRange 961).countP
                  (fun c : Fin 961 ↦ decide (countC c = ![0, 4, 12, 124] j)) =
                ![773, 155, 31, 2] j) ∧
            ((List.finRange 961).map (fun c : Fin 961 ↦ countC c)).sum = 1240 := by
  intro step four basePt mult liftsAt countC special
  exact ⟨by decide +kernel, by decide +kernel, pointC, histC, totalC⟩

end MetaMathlibExt
