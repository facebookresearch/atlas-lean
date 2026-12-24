/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Frobenius orbit sums on the flex configuration of a diagonal cubic
-/
namespace DiagonalCubicFlexOrbits
open Finset Polynomial Matrix
private abbrev K :=
  ZMod 19

private instance inst19 : Fact (Nat.Prime 19) :=
  ⟨by decide⟩

private abbrev J :=
  Fin 9

private abbrev L :=
  Fin 21

private abbrev I :=
  Fin 9

private abbrev C3 :=
  Fin 3

private def coord (j : J) (u : C3) : K :=
  ((![#[0, 18, 1], #[18, 0, 1], #[18, 1, 0], #[0, 12, 1], #[12, 0, 1], #[12, 1, 0],
            #[0, 8, 1], #[8, 0, 1], #[8, 1, 0]]
          j).getD
      u.val 0 :
    ℕ)

private def sec (l : L) (j : J) : ℤ :=
  (![#[1, 1, 1, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 1, 0, 0, 1, 0, 0],
          #[1, 0, 0, 0, 1, 1, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0, 1, 1],
          #[0, 1, 0, 1, 0, 0, 0, 0, 1], #[0, 1, 0, 0, 1, 0, 0, 1, 0],
          #[0, 1, 0, 0, 0, 1, 1, 0, 0], #[0, 0, 1, 1, 1, 0, 0, 0, 0],
          #[0, 0, 1, 0, 0, 1, 0, 0, 1], #[0, 0, 1, 0, 0, 0, 1, 1, 0],
          #[0, 0, 0, 1, 0, 1, 0, 1, 0], #[0, 0, 0, 0, 1, 0, 1, 0, 1],
          #[3, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 3, 0, 0, 0, 0, 0, 0, 0],
          #[0, 0, 3, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 3, 0, 0, 0, 0, 0],
          #[0, 0, 0, 0, 3, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 3, 0, 0, 0],
          #[0, 0, 0, 0, 0, 0, 3, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 3, 0],
          #[0, 0, 0, 0, 0, 0, 0, 0, 3]]
        l).getD
    j.val 0

private def axis (j : J) : ℤ :=
  if coord j 2 = 0 then 1 else 0

private def det (v : J → C3 → K) (x y z : J) : K :=
  v x 0 * (v y 1 * v z 2 - v y 2 * v z 1) - v x 1 * (v y 0 * v z 2 - v y 2 * v z 0) +
    v x 2 * (v y 0 * v z 1 - v y 1 * v z 0)

private def trip (x y z j : J) : ℤ :=
  (if j = x then 1 else 0) + (if j = y then 1 else 0) + (if j = z then 1 else 0)

private lemma incidence :
    (∀ x y z : J,
        x < y →
          y < z →
            (det coord x y z = 0 ↔
              ∃ k : Fin 12, ∀ j : J, sec (Fin.ofNat 21 k.val) j = trip x y z j)) ∧
      (∀ k : Fin 12,
          ∃ x y z : J,
            x < y ∧
              y < z ∧
                det coord x y z = 0 ∧
                  ∀ j : J, sec (Fin.ofNat 21 k.val) j = trip x y z j) ∧
        (∀ j u : J, sec (Fin.ofNat 21 (12 + j.val)) u = if u = j then 3 else 0) ∧
          Function.Injective sec :=
  by decide +kernel

private def a (i : I) : ℕ :=
  i.val / 3

private def b (i : I) : ℕ :=
  i.val % 3

private def grid (l : Array (Array ℤ)) (r c : ℕ) : ℤ :=
  (l.getD r #[]).getD c 0

private def g0m0 : Array (Array ℤ) :=
  #[#[(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)], #[1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 1, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1]]

private def g0m1 : Array (Array ℤ) :=
  #[#[0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def g0m2 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0],
    #[0, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, (-1), (-1), (-1), (-1), 2, (-1),
      (-1), (-1), (-1), (-1), (-1)],
    #[0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    #[(-1), (-1), 0, (-1), (-1), (-1), 0, (-1), 0, (-1), 0, (-1), (-1), (-1), (-1), (-1),
      (-1), 2, (-1), (-1), (-1)],
    #[0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0],
    #[0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0],
    #[(-1), (-1), (-1), 0, 0, (-1), (-1), (-1), 0, (-1), (-1), 0, (-1), (-1), (-1), (-1),
      (-1), (-1), (-1), (-1), 2]]

private def g0m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0],
    #[2, 1, 1, 1, 2, (-1), 3, 0], #[(-1), (-2), 0, (-1), (-2), 0, (-1), 1]]

private def g0m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0], #[2, 1, 1, 1, 2, 3, (-1), 0],
    #[0, 0, 0, 0, 0, 1, 0, 0], #[1, 2, 0, 1, 2, 1, 0, 1]]

private def g0m5 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0],
    #[0, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, (-1), (-1), (-1), (-1), 2, (-1),
      (-1), (-1), (-1), (-1), (-1)],
    #[0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    #[(-1), (-1), 0, (-1), (-1), (-1), 0, (-1), 0, (-1), 0, (-1), (-1), (-1), (-1), (-1),
      (-1), 2, (-1), (-1), (-1)],
    #[0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0],
    #[0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 1, (-1), (-1), 1, 0, 0, 0, 1, (-2), 2, (-1)],
    #[0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, (-1), 1, 0, (-1), 1, 0, 2]]

private def g0m6 : Array (Array ℤ) :=
  #[#[(-1), (-1), (-1), (-1), (-2), (-2), 1, (-1)],
    #[(-1), (-2), 1, (-2), (-1), 0, 0, (-3)], #[(-1), (-1), (-1), 0, (-1), (-2), 1, 0],
    #[(-1), 0, (-1), 0, (-1), (-1), 1, 1], #[1, 1, 0, 1, 1, 0, 0, 2],
    #[1, 0, 1, 0, 1, 2, (-1), (-1)], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 1, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, 0, 1, 1, 1, (-1), 1], #[0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0]]

private def block0 : Array (Array (Array ℤ)) :=
  #[g0m0, g0m1, g0m2, g0m3, g0m4, g0m5, g0m6]

private def g1m0 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[(-3), (-3), (-1), (-1)], #[0, 1, 0, 0], #[1, 0, 0, 0], #[0, 0, 1, 0],
    #[0, 1, 0, 0], #[1, 0, 0, 0], #[0, 0, 0, 1], #[0, 1, 0, 0]]

private def g1m1 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0]]

private def g1m2 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[3, 0, 0, 0, 3, 1, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-1), 0,
      (-3), (-1), 0, (-3), (-1), 0],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[0, 0, 3, 0, 0, 1, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-1), 0,
      (-3), (-1), 0, (-3), (-1), 0],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[0, 0, 0, 3, 0, 1, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-1), 0,
      (-3), (-1), 0, (-3), (-1), 0]]

private def g1m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, (-1), 1]]

private def g1m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, 1, 1]]

private def g1m5 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-1), 0,
      (-3), (-1), 0, (-3), (-1), 0],
    #[0, 0, 3, 0, 0, 1, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    #[0, 0, (-1), 1, 0, 0, 0, (-1), 0, 1, 1, (-1), 0, 0, 0, 0, (-1), 0, 0, 1, 0]]

private def g1m6 : Array (Array ℤ) :=
  #[#[(-1), (-1), (-1), (-1)], #[2, 1, 1, 0], #[0, 0, 0, 0], #[0, 0, 0, 1], #[0, 0, 0, 0],
    #[0, 0, 1, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0]]

private def block1 : Array (Array (Array ℤ)) :=
  #[g1m0, g1m1, g1m2, g1m3, g1m4, g1m5, g1m6]

private def g2m0 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[(-3), (-3), (-1), (-1)], #[0, 1, 0, 0], #[1, 0, 0, 0], #[0, 0, 1, 0],
    #[0, 1, 0, 0], #[1, 0, 0, 0], #[0, 0, 0, 1], #[0, 1, 0, 0]]

private def g2m1 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0]]

private def g2m2 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[3, 0, 0, 0, 3, 1, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-1), 0,
      (-3), (-1), 0, (-3), (-1), 0],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[0, 0, 3, 0, 0, 1, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-1), 0,
      (-3), (-1), 0, (-3), (-1), 0],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[0, 0, 0, 3, 0, 1, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-1), 0,
      (-3), (-1), 0, (-3), (-1), 0]]

private def g2m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, (-1), 1]]

private def g2m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, 1, 1]]

private def g2m5 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-1), 0,
      (-3), (-1), 0, (-3), (-1), 0],
    #[0, 0, 3, 0, 0, 1, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    #[0, 0, (-1), 1, 0, 0, 0, (-1), 0, 1, 1, (-1), 0, 0, 0, 0, (-1), 0, 0, 1, 0]]

private def g2m6 : Array (Array ℤ) :=
  #[#[(-1), (-1), (-1), (-1)], #[2, 1, 1, 0], #[0, 0, 0, 0], #[0, 0, 0, 1], #[0, 0, 0, 0],
    #[0, 0, 1, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0]]

private def block2 : Array (Array (Array ℤ)) :=
  #[g2m0, g2m1, g2m2, g2m3, g2m4, g2m5, g2m6]

private def g3m0 : Array (Array ℤ) :=
  #[#[(-3), (-3), (-1), (-1)], #[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[1, 0, 0, 0],
    #[0, 1, 0, 0], #[0, 0, 0, 1], #[1, 0, 0, 0], #[0, 1, 0, 0]]

private def g3m1 : Array (Array ℤ) :=
  #[#[0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0]]

private def g3m2 : Array (Array ℤ) :=
  #[#[3, 1, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-1), (-3), 0,
      (-1), (-3), 0, (-1), (-3), 0],
    #[0, 1, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-1), (-3), 0,
      (-1), (-3), 0, (-1), (-3), 0],
    #[0, 1, 0, 0, 0, 0, 3, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-1), (-3), 0,
      (-1), (-3), 0, (-1), (-3), 0]]

private def g3m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, (-1), 1]]

private def g3m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, 1, 1]]

private def g3m5 : Array (Array ℤ) :=
  #[#[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-1), (-3), 0,
      (-1), (-3), 0, (-1), (-3), 0],
    #[0, 1, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, (-1), 0, 1, (-1), 0, 1, (-1), 1, 0, 0, 0, (-1), 0, 0, 1, 0, 0]]

private def g3m6 : Array (Array ℤ) :=
  #[#[(-9), (-17), (-17), 7], #[24, 48, 49, (-24)], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[(-8), (-16), (-16), 8], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[(-8), (-16), (-16), 9],
    #[6, 11, 11, (-5)], #[0, 0, 0, 0]]

private def block3 : Array (Array (Array ℤ)) :=
  #[g3m0, g3m1, g3m2, g3m3, g3m4, g3m5, g3m6]

private def g4m0 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[(-3), (-3), (-1), (-1)], #[1, 0, 0, 0], #[0, 1, 0, 0],
    #[0, 0, 1, 0], #[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 0, 1]]

private def g4m1 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def g4m2 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[0, (-1), (-3), (-3), (-3), (-1), (-3), 0, 0, 0, (-3), (-3), (-3), (-3), 2, (-3),
      (-3), (-1), (-3), (-3), (-1)],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-3), (-1), 0, (-3), (-3), (-1), 0, (-3), 0, (-3), 0, (-3), (-3), (-3), (-1), (-3),
      (-3), 2, (-3), (-3), (-1)],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-3), (-1), (-3), 0, 0, (-1), (-3), (-3), 0, (-3), (-3), 0, (-3), (-3), (-1), (-3),
      (-3), (-1), (-3), (-3), 2]]

private def g4m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, (-1), 1]]

private def g4m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, 1, 1]]

private def g4m5 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-3), (-1), 0, (-3), (-3), (-1), 0, (-3), 0, (-3), 0, (-3), (-3), (-3), (-1), (-3),
      (-3), 2, (-3), (-3), (-1)],
    #[0, 0, (-1), 1, 1, 0, (-1), 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, (-1), 0, 0, 1]]

private def g4m6 : Array (Array ℤ) :=
  #[#[(-2), (-1), 0, (-1)], #[5, 1, (-2), 0], #[(-1), 0, 1, 0], #[(-1), 0, 1, 1],
    #[0, 0, 0, 0], #[4, 2, (-2), 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0]]

private def block4 : Array (Array (Array ℤ)) :=
  #[g4m0, g4m1, g4m2, g4m3, g4m4, g4m5, g4m6]

private def g5m0 : Array (Array ℤ) :=
  #[#[(-1), (-1)], #[1, 0], #[0, 1], #[(-1), (-1)], #[1, 0], #[0, 1], #[(-1), (-1)],
    #[1, 0], #[0, 1]]

private def g5m1 : Array (Array ℤ) :=
  #[#[0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0]]

private def g5m2 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-3), 0,
      (-3), (-3), 0, (-3), (-3), 0],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-3), 0,
      (-3), (-3), 0, (-3), (-3), 0],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-3), 0,
      (-3), (-3), 0, (-3), (-3), 0]]

private def g5m3 : Array (Array ℤ) :=
  #[#[1, 0], #[0, 1]]

private def g5m4 : Array (Array ℤ) :=
  #[#[1, 0], #[0, 1]]

private def g5m5 : Array (Array ℤ) :=
  #[#[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-3), 0,
      (-3), (-3), 0, (-3), (-3), 0]]

private def g5m6 : Array (Array ℤ) :=
  #[#[1, 0], #[(-2), (-1)], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0],
    #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0],
    #[0, 0], #[0, 0], #[0, 0]]

private def block5 : Array (Array (Array ℤ)) :=
  #[g5m0, g5m1, g5m2, g5m3, g5m4, g5m5, g5m6]

private def g6m0 : Array (Array ℤ) :=
  #[#[(-3), (-3), (-1), (-1)], #[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[1, 0, 0, 0],
    #[0, 1, 0, 0], #[0, 0, 0, 1], #[1, 0, 0, 0], #[0, 1, 0, 0]]

private def g6m1 : Array (Array ℤ) :=
  #[#[0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0]]

private def g6m2 : Array (Array ℤ) :=
  #[#[3, 1, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-1), (-3), 0,
      (-1), (-3), 0, (-1), (-3), 0],
    #[0, 1, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-1), (-3), 0,
      (-1), (-3), 0, (-1), (-3), 0],
    #[0, 1, 0, 0, 0, 0, 3, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-1), (-3), 0,
      (-1), (-3), 0, (-1), (-3), 0]]

private def g6m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, (-1), 1]]

private def g6m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, 1, 1]]

private def g6m5 : Array (Array ℤ) :=
  #[#[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-1), (-3), 0,
      (-1), (-3), 0, (-1), (-3), 0],
    #[0, 1, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, (-1), 0, 1, (-1), 0, 1, (-1), 1, 0, 0, 0, (-1), 0, 0, 1, 0, 0]]

private def g6m6 : Array (Array ℤ) :=
  #[#[(-9), (-17), (-17), 7], #[24, 48, 49, (-24)], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[(-8), (-16), (-16), 8], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[(-8), (-16), (-16), 9],
    #[6, 11, 11, (-5)], #[0, 0, 0, 0]]

private def block6 : Array (Array (Array ℤ)) :=
  #[g6m0, g6m1, g6m2, g6m3, g6m4, g6m5, g6m6]

private def g7m0 : Array (Array ℤ) :=
  #[#[(-1), (-1)], #[1, 0], #[0, 1], #[(-1), (-1)], #[1, 0], #[0, 1], #[(-1), (-1)],
    #[1, 0], #[0, 1]]

private def g7m1 : Array (Array ℤ) :=
  #[#[0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0]]

private def g7m2 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-3), 0,
      (-3), (-3), 0, (-3), (-3), 0],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-3), 0,
      (-3), (-3), 0, (-3), (-3), 0],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-3), 0,
      (-3), (-3), 0, (-3), (-3), 0]]

private def g7m3 : Array (Array ℤ) :=
  #[#[1, 0], #[0, 1]]

private def g7m4 : Array (Array ℤ) :=
  #[#[1, 0], #[0, 1]]

private def g7m5 : Array (Array ℤ) :=
  #[#[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-2), (-1), (-2), (-2), (-2), (-1), (-2), (-2), 0, (-2), (-2), (-2), (-3), (-3), 0,
      (-3), (-3), 0, (-3), (-3), 0]]

private def g7m6 : Array (Array ℤ) :=
  #[#[1, 0], #[(-2), (-1)], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0],
    #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0], #[0, 0],
    #[0, 0], #[0, 0], #[0, 0]]

private def block7 : Array (Array (Array ℤ)) :=
  #[g7m0, g7m1, g7m2, g7m3, g7m4, g7m5, g7m6]

private def g8m0 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[(-3), (-3), (-1), (-1)], #[1, 0, 0, 0], #[0, 1, 0, 0],
    #[0, 0, 1, 0], #[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 0, 1]]

private def g8m1 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def g8m2 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[0, (-1), (-3), (-3), (-3), (-1), (-3), 0, 0, 0, (-3), (-3), (-3), (-3), 2, (-3),
      (-3), (-1), (-3), (-3), (-1)],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-3), (-1), 0, (-3), (-3), (-1), 0, (-3), 0, (-3), 0, (-3), (-3), (-3), (-1), (-3),
      (-3), 2, (-3), (-3), (-1)],
    #[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-3), (-1), (-3), 0, 0, (-1), (-3), (-3), 0, (-3), (-3), 0, (-3), (-3), (-1), (-3),
      (-3), (-1), (-3), (-3), 2]]

private def g8m3 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, (-1), 1]]

private def g8m4 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0], #[0, 1, 0, 0], #[0, 0, 1, 0], #[0, 0, 1, 1]]

private def g8m5 : Array (Array ℤ) :=
  #[#[1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 3, 0, 0, 3, 0, 0, 3, 0, 0],
    #[1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 0, 0, 3, 0, 0, 3, 0],
    #[(-3), (-1), 0, (-3), (-3), (-1), 0, (-3), 0, (-3), 0, (-3), (-3), (-3), (-1), (-3),
      (-3), 2, (-3), (-3), (-1)],
    #[0, 0, (-1), 1, 1, 0, (-1), 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, (-1), 0, 0, 1]]

private def g8m6 : Array (Array ℤ) :=
  #[#[(-2), (-1), 0, (-1)], #[5, 1, (-2), 0], #[(-1), 0, 1, 0], #[(-1), 0, 1, 1],
    #[0, 0, 0, 0], #[4, 2, (-2), 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0], #[0, 0, 0, 0],
    #[0, 0, 0, 0], #[0, 0, 0, 0]]

private def block8 : Array (Array (Array ℤ)) :=
  #[g8m0, g8m1, g8m2, g8m3, g8m4, g8m5, g8m6]

private def perm (i : I) (j : J) : J :=
  Fin.ofNat 9
    ((![#[0, 1, 2, 3, 4, 5, 6, 7, 8], #[6, 1, 5, 0, 4, 8, 3, 7, 2],
            #[3, 1, 8, 6, 4, 2, 0, 7, 5], #[0, 7, 8, 3, 1, 2, 6, 4, 5],
            #[6, 7, 2, 0, 1, 5, 3, 4, 8], #[3, 7, 5, 6, 1, 8, 0, 4, 2],
            #[0, 4, 5, 3, 7, 8, 6, 1, 2], #[6, 4, 8, 0, 7, 2, 3, 1, 5],
            #[3, 4, 2, 6, 7, 5, 0, 1, 8]]
          i).getD
      j.val 0)

private def linePerm (i : I) (l : L) : L :=
  Fin.ofNat 21
    ((![#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
            #[6, 1, 11, 9, 0, 5, 4, 2, 8, 10, 3, 7, 18, 13, 17, 12, 16, 20, 15, 19, 14],
            #[4, 1, 7, 10, 6, 5, 0, 11, 8, 3, 9, 2, 15, 13, 20, 18, 16, 14, 12, 19, 17],
            #[3, 1, 0, 2, 10, 5, 9, 4, 8, 11, 7, 6, 12, 19, 20, 15, 13, 14, 18, 16, 17],
            #[9, 1, 6, 11, 3, 5, 10, 0, 8, 7, 2, 4, 18, 19, 14, 12, 13, 17, 15, 16, 20],
            #[10, 1, 4, 7, 9, 5, 3, 6, 8, 2, 11, 0, 15, 19, 17, 18, 13, 20, 12, 16, 14],
            #[2, 1, 3, 0, 7, 5, 11, 10, 8, 6, 4, 9, 12, 16, 17, 15, 19, 20, 18, 13, 14],
            #[11, 1, 9, 6, 2, 5, 7, 3, 8, 4, 0, 10, 18, 16, 20, 12, 19, 14, 15, 13, 17],
            #[7, 1, 10, 4, 11, 5, 2, 9, 8, 0, 6, 3, 15, 16, 14, 18, 19, 17, 12, 13, 20]]
          i).getD
      l.val 0)

private def rank (i : I) : ℕ :=
  (![7, 3, 3, 3, 3, 1, 3, 1, 3] i) + 1

private abbrev V (i : I) :=
  Fin (rank i)

private def w (i : I) (j : ℕ) (r c : ℕ) : ℤ :=
  grid
    ((![block0, block1, block2, block3, block4, block5, block6, block7, block8] i).getD j
      #[])
    r c

private def basis (i : I) : Matrix J (V i) ℤ := fun r c => w i 0 r.val c.val

private def cut (i : I) : Matrix (V i) J ℤ := fun r c => w i 1 r.val c.val

private def P0 (i : I) : Matrix J L ℤ := fun r c => w i 2 r.val c.val

private def U (i : I) : Matrix (V i) (V i) ℤ := fun r c => w i 3 r.val c.val

private def Ui (i : I) : Matrix (V i) (V i) ℤ := fun r c => w i 4 r.val c.val

private def lift1 (i : I) : Matrix (V i) L ℤ := fun r c => w i 5 r.val c.val

private def lift2 (i : I) : Matrix L (V i) ℤ := fun r c => w i 6 r.val c.val

private def order (i : I) (j : V i) : ℕ :=
  (![#[1, 1, 1, 1, 1, 1, 3, 3], #[1, 1, 1, 3], #[1, 1, 1, 3], #[1, 1, 1, 3],
          #[1, 1, 1, 3], #[1, 1], #[1, 1, 1, 3], #[1, 1], #[1, 1, 1, 3]]
        i).getD
    j.val 0

private def diag (i : I) : Matrix (V i) (V i) ℤ :=
  Matrix.diagonal (fun j => (order i j : ℤ))

private def orbit (i : I) (l : L) : Finset L :=
  {l, linePerm i l, linePerm i (linePerm i l)}

private def relations (i : I) : Matrix J L ℤ := fun j l =>
  ∑ t ∈ orbit i l, (sec t j - axis j)

private def fixed (i : I) (x : J → ℤ) : Prop :=
  (∑ j : J, x j) = 0 ∧ ∀ j : J, x (perm i j) = x j

private def constraints (i : I) : Matrix (Fin 10) J ℤ := fun r j =>
  if r.val = 0 then 1
  else
    ((if perm i (Fin.ofNat 9 (r.val - 1)) = j then 1 else 0) -
      (if r.val - 1 = j.val then 1 else 0))

private def cert (i : I) : Prop :=
  cut i * basis i = 1 ∧
    constraints i * basis i = 0 ∧
      basis i * (cut i * P0 i) = P0 i ∧
        U i * Ui i = 1 ∧
          Ui i * U i = 1 ∧
            U i * (cut i * P0 i) = diag i * lift1 i ∧
              (cut i * P0 i) * lift2 i = Ui i * diag i ∧
                P0 i = relations i ∧
                  Function.Injective (perm i) ∧
                    (∀ l : L, ∀ j : J, sec (linePerm i l) (perm i j) = sec l j) ∧
                      (∀ l : L, linePerm i (linePerm i (linePerm i l)) = l)

private instance instCert (i : I) : Decidable (cert i) := by unfold cert; infer_instance

private lemma check : ∀ i : I, cert i := by decide +kernel

private def proj0 : Array (Array ℤ) :=
  #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def proj1 : Array (Array ℤ) :=
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, (-1), 0, (-2), 1, 0, (-1), 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, (-1), 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 1, 0, 0, 0]]

private def proj2 : Array (Array ℤ) :=
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, (-2), 0, (-1), (-1), 0, 1, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, (-1), 0, 0, 0],
    #[0, 1, 0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]

private def proj3 : Array (Array ℤ) :=
  #[#[1, 0, (-1), (-1), 0, 1, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, (-1), 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, (-1), 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]

private def proj4 : Array (Array ℤ) :=
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, (-1), (-1), 0, 1, 1, 0, 0, 0, 0], #[0, 0, 0, 0, (-1), 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, (-1), 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def proj5 : Array (Array ℤ) :=
  #[#[1, (-2), (-1), (-2), (-1), 1, (-1), 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, (-1), (-2), (-1), 1, (-1), 0, 0, 0],
    #[0, 0, 0, 0, 0, (-3), 0, 0, 0, 0], #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0],
    #[1, 1, (-1), (-2), 2, 1, (-1), 0, 0, 0], #[0, 0, 3, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 3, 0, 0, 3, 0, 0, 0]]

private def proj6 : Array (Array ℤ) :=
  #[#[1, 0, (-2), (-2), 0, (-1), (-1), 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 1, 0, 0, 0]]

private def proj7 : Array (Array ℤ) :=
  #[#[1, (-1), (-2), (-1), 1, (-1), 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, (-1), (-2), (-1), (-2), (-1), 1, 0, 0, 0],
    #[0, 0, 3, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, (-3), 0, 0, 0],
    #[1, 2, (-2), (-1), 1, (-1), 1, 0, 0, 0], #[0, 0, 3, 0, 0, 3, 0, 0, 0, 0],
    #[0, 0, 0, 3, 0, 0, 0, 0, 0, 0]]

private def proj8 : Array (Array ℤ) :=
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, (-2), (-2), 0, (-1), (-1), 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def residual (i : I) : Matrix J (Fin 10) ℤ := fun j r =>
  grid (![proj0, proj1, proj2, proj3, proj4, proj5, proj6, proj7, proj8] i) j.val r.val

private def den (i : I) : ℤ :=
  (![1, 1, 1, 1, 1, 3, 1, 3, 1] : I → ℤ) i

private lemma sat :
    ∀ i : I,
      den i ≠ 0 ∧
        den i • (1 : Matrix J J ℤ) =
          den i • (basis i * cut i) + residual i * constraints i :=
  by decide +kernel

private lemma constraintsEq (i : I) (x : J → ℤ) : constraints i *ᵥ x = 0 ↔ fixed i x := by
  have v (r : Fin 10) :
    (constraints i *ᵥ x) r =
      if r.val = 0 then ∑ j : J, x j
      else x (perm i (Fin.ofNat 9 (r.val - 1))) - x (Fin.ofNat 9 (r.val - 1)) := by
    unfold constraints Matrix.mulVec dotProduct; by_cases h : r.val = 0
    · simp [h]
    · have v : r.val - 1 < 9 := by have l := r.isLt; omega
      have eq (j : J) : (r.val - 1 = j.val) ↔ Fin.ofNat 9 (r.val - 1) = j := by
        rw [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt v]
      simp only [h, ↓reduceIte, eq, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
      simp
  constructor
  · intro h; have u (r : Fin 10) : (constraints i *ᵥ x) r = 0 := congrFun h r
    refine ⟨(v 0).symm.trans (u 0), ?_⟩; intro j; have z := u j.succ; rw [v] at z
    simpa [sub_eq_zero] using z
  · rintro ⟨su, inv⟩; funext r; rw [v]; split <;> simp [su, inv]

private lemma imageBasis (i : I) (x : J → ℤ) (h : fixed i x) :
    basis i *ᵥ (cut i *ᵥ x) = x := by
  have z := congrArg (fun M : Matrix J J ℤ => M *ᵥ x) (sat i).2
  change (den i • (1 : Matrix J J ℤ)) *ᵥ x = _ at z
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, ←
    Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (constraintsEq i x).2 h,
    Matrix.mulVec_zero, add_zero] at z
  funext j; exact mul_left_cancel₀ (sat i).1 (congrFun z.symm j)

private def label (i : I) : (J → ℤ) →+ (∀ j : V i, ZMod (order i j))
    where
  toFun x := fun j => (((U i *ᵥ (cut i *ᵥ x)) j) : ZMod (order i j))
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [Matrix.mulVec_add]

private lemma quotient (i : I) :
    (∀ y : ∀ j : V i, ZMod (order i j), ∃ x : J → ℤ, fixed i x ∧ label i x = y) ∧
      ∀ x : J → ℤ, fixed i x → (label i x = 0 ↔ ∃ u : L → ℤ, relations i *ᵥ u = x) := by
  obtain ⟨cb, zero, gen, ui, iu, div, span, rel, _⟩ := check i; constructor
  · intro y; let v : V i → ℤ := fun j => ZMod.cast (y j); let z := Ui i *ᵥ v
    refine ⟨basis i *ᵥ z, (constraintsEq ..).1 ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, zero, Matrix.zero_mulVec]
    · funext j; change (((U i *ᵥ (cut i *ᵥ (basis i *ᵥ z))) j) : ZMod (order i j)) = _
      rw [Matrix.mulVec_mulVec z, cb, Matrix.one_mulVec]; unfold z
      rw [Matrix.mulVec_mulVec, ui, Matrix.one_mulVec]; exact ZMod.intCast_zmod_cast _
  · intro x hx; rw [← rel]; constructor
    · intro h
      have dd (j : V i) : (order i j : ℤ) ∣ (U i *ᵥ (cut i *ᵥ x)) j :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun h j)
      choose y hy using dd
      have eq : U i *ᵥ (cut i *ᵥ x) = diag i *ᵥ y := by
        funext j
        rw [diag, Matrix.mulVec_diagonal]; exact hy j
      have ind := congrArg ((Ui i).mulVec) eq
      change Ui i *ᵥ (U i *ᵥ (cut i *ᵥ x)) = Ui i *ᵥ (diag i *ᵥ y) at ind
      rw [Matrix.mulVec_mulVec _ (Ui i), iu, Matrix.one_mulVec, Matrix.mulVec_mulVec, ←
        span, ← Matrix.mulVec_mulVec] at ind
      refine ⟨lift2 i *ᵥ y, ?_⟩; have result := congrArg ((basis i).mulVec) ind.symm
      change
        basis i *ᵥ ((cut i * P0 i) *ᵥ (lift2 i *ᵥ y)) = basis i *ᵥ (cut i *ᵥ x) at result
      rw [Matrix.mulVec_mulVec _ (basis i), gen, imageBasis _ _ hx] at result
      exact result
    · rintro ⟨u, rfl⟩; funext j
      change (((U i *ᵥ (cut i *ᵥ (P0 i *ᵥ u))) j) : ZMod (order i j)) = 0
      rw [Matrix.mulVec_mulVec u, Matrix.mulVec_mulVec, div, ← Matrix.mulVec_mulVec, diag,
        Matrix.mulVec_diagonal]
      simp

private def phi (i : I) (u : C3) : K :=
  if u = 0 then ((7 : K) ^ a i)⁻¹ else if u = 1 then ((7 : K) ^ b i)⁻¹ else 1

private def mult (i : I) (j : J) : K :=
  if coord j 2 ≠ 0 then 1 else phi i 1

private lemma config :
    (∀ j : J,
        (coord j 0) ^ 3 + (coord j 1) ^ 3 + (coord j 2) ^ 3 = 0 ∧
          (coord j 0) * (coord j 1) * (coord j 2) = 0 ∧ (coord j 2 = 1 ∨ coord j 1 = 1)) ∧
      (∀ i : I,
          ∀ j : J,
            mult i j ≠ 0 ∧
              ∀ u : C3, phi i u * coord j u = mult i j * coord (perm i j) u) ∧
        (∀ x : K, x ^ 19 = x) :=
  by decide +kernel

private lemma cubicIrred : Irreducible ((X : K[X]) ^ 3 - 2) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : ((X : K[X]) ^ 3 - 2).natDegree = 3 := by compute_degree!
    rw [h]; decide
  · intro x; change ¬eval x (X ^ 3 - 2) = 0; rw [eval_sub, eval_pow, eval_X, eval_ofNat]
    exact (by decide +kernel : ∀ x : K, x ^ 3 - 2 ≠ 0) x

private def rep {T : Type*} [Field T] [Algebra K T] (s : T) (i : I) (j : J) : C3 → T :=
  fun u =>
  algebraMap K T (coord j u) / (if u = 0 then s ^ a i else if u = 1 then s ^ b i else 1)

private lemma baseRoot {T : Type*} [Field T] [Algebra K T] (x : T) (eq : x ^ 3 = -1) :
    x = -1 ∨ x = algebraMap K T (-7) ∨ x = algebraMap K T (-11) := by
  let f := algebraMap K T
  have H : f 7 + f 11 + 1 = 0 := by
    have e := congrArg f (by decide : (7 : K) + 11 + 1 = 0)
    simpa only [map_add, map_one, map_zero] using e
  have V : f 7 * f 11 = 1 := by
    have e := congrArg f (by decide : (7 : K) * 11 = 1)
    simpa only [map_mul, map_one] using e
  have z : (x + 1) * (x + f 7) * (x + f 11) = 0 := by
    linear_combination eq + (x ^ 2 + x) * H + (x + 1) * V
  simp only [mul_eq_zero, add_eq_zero_iff_eq_neg, map_neg] at z ⊢; tauto

private lemma fermatCover {T : Type*} [Field T] [Algebra K T] (x y z : T)
    (no : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (f : x ^ 3 + y ^ 3 + z ^ 3 = 0) (axis : x * y * z = 0) :
    ∃ j : J,
      ∃ c : T,
        c ≠ 0 ∧
          x = c * algebraMap K T (coord j 0) ∧
            y = c * algebraMap K T (coord j 1) ∧ z = c * algebraMap K T (coord j 2) := by
  let inc := algebraMap K T
  have lift (a b : T) (hb : b ≠ 0) (g : a ^ 3 + b ^ 3 = 0) :
    a = -b ∨ a = b * inc (-7) ∨ a = b * inc (-11) := by
    have e : (a / b) ^ 3 = -1 := by field_simp; linear_combination g
    rcases baseRoot _ e with h | h | h <;> rw [div_eq_iff hb] at h
    · left; linear_combination h
    · exact Or.inr (Or.inl (h.trans (mul_comm ..)))
    · exact Or.inr (Or.inr (h.trans (mul_comm ..)))
  have t (x : T) (h : x ^ 3 = 0) : x = 0 := by simpa using h
  rcases mul_eq_zero.mp axis with xy | zz
  · rcases mul_eq_zero.mp xy with xx | yy
    · subst x; have nz : z ≠ 0 := fun h => by subst_vars; simp_all
      have g : y ^ 3 + z ^ 3 = 0 := by simpa using f
      rcases lift y z nz g with h | h | h
      · refine ⟨0, z, nz, ?_, ?_, ?_⟩ <;>
          simp only [show coord 0 0 = 0 by decide, show coord 0 1 = (-1 : K) by decide,
            show coord 0 2 = 1 by decide, map_zero, map_one, map_neg, mul_zero, mul_one,
            mul_neg] at h ⊢
        exact h
      · refine ⟨3, z, nz, ?_, ?_, ?_⟩ <;>
          simp only [show coord 3 0 = 0 by decide, show coord 3 1 = (-7 : K) by decide,
            show coord 3 2 = 1 by decide, map_zero, map_one, map_neg, mul_zero, mul_one,
            mul_neg] at h ⊢
        exact h
      · refine ⟨6, z, nz, ?_, ?_, ?_⟩ <;>
          simp only [show coord 6 0 = 0 by decide, show coord 6 1 = (-11 : K) by decide,
            show coord 6 2 = 1 by decide, map_zero, map_one, map_neg, mul_zero, mul_one,
            mul_neg] at h ⊢
        exact h
    · subst y; have nz : z ≠ 0 := fun h => by subst_vars; simp_all
      have g : x ^ 3 + z ^ 3 = 0 := by simpa using f
      rcases lift x z nz g with h | h | h
      · refine ⟨1, z, nz, ?_, ?_, ?_⟩ <;>
          simp only [show coord 1 0 = (-1 : K) by decide, show coord 1 1 = 0 by decide,
            show coord 1 2 = 1 by decide, map_zero, map_one, map_neg, mul_zero, mul_one,
            mul_neg] at h ⊢
        exact h
      · refine ⟨4, z, nz, ?_, ?_, ?_⟩ <;>
          simp only [show coord 4 0 = (-7 : K) by decide, show coord 4 1 = 0 by decide,
            show coord 4 2 = 1 by decide, map_zero, map_one, map_neg, mul_zero, mul_one,
            mul_neg] at h ⊢
        exact h
      · refine ⟨7, z, nz, ?_, ?_, ?_⟩ <;>
          simp only [show coord 7 0 = (-11 : K) by decide, show coord 7 1 = 0 by decide,
            show coord 7 2 = 1 by decide, map_zero, map_one, map_neg, mul_zero, mul_one,
            mul_neg] at h ⊢
        exact h
  · subst z; have nz : y ≠ 0 := fun h => by subst_vars; simp_all
    have g : x ^ 3 + y ^ 3 = 0 := by simpa using f
    rcases lift x y nz g with h | h | h
    · refine ⟨2, y, nz, ?_, ?_, ?_⟩ <;>
        simp only [show coord 2 0 = (-1 : K) by decide, show coord 2 1 = 1 by decide,
          show coord 2 2 = 0 by decide, map_zero, map_one, map_neg, mul_zero, mul_one,
          mul_neg] at h ⊢
      exact h
    · refine ⟨5, y, nz, ?_, ?_, ?_⟩ <;>
        simp only [show coord 5 0 = (-7 : K) by decide, show coord 5 1 = 1 by decide,
          show coord 5 2 = 0 by decide, map_zero, map_one, map_neg, mul_zero, mul_one,
          mul_neg] at h ⊢
      exact h
    · refine ⟨8, y, nz, ?_, ?_, ?_⟩ <;>
        simp only [show coord 8 0 = (-11 : K) by decide, show coord 8 1 = 1 by decide,
          show coord 8 2 = 0 by decide, map_zero, map_one, map_neg, mul_zero, mul_one,
          mul_neg] at h ⊢
      exact h

private lemma geom {T : Type*} [Field T] [Algebra K T] (s : T) (hs : s ^ 3 = 2) (i : I) :
    (∀ j : J,
        let v := rep s i j
        (2 : T) ^ a i * (v 0) ^ 3 + 2 ^ b i * (v 1) ^ 3 + (v 2) ^ 3 = 0 ∧
          v 0 * v 1 * v 2 = 0 ∧
            ∃ c : T, c ≠ 0 ∧ ∀ u : C3, (v u) ^ 19 = c * rep s i (perm i j) u) ∧
      ∀ x y z : T,
        x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
          (2 : T) ^ a i * x ^ 3 + 2 ^ b i * y ^ 3 + z ^ 3 = 0 →
            x * y * z = 0 →
              ∃ j : J,
                ∃ c : T,
                  c ≠ 0 ∧
                    x = c * rep s i j 0 ∧ y = c * rep s i j 1 ∧ z = c * rep s i j 2 := by
  let f := algebraMap K T
  have two : (2 : T) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (f.injective.ne (by decide : (2 : K) ≠ 0))
  have nz : s ≠ 0 := fun h => two (by simpa [h] using hs.symm)
  have invert (n : ℕ) : (s ^ n) ^ 3 = (2 : T) ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hs]
  have frob (x : K) : (f x) ^ 19 = f x := by rw [← map_pow, (config.2.2 x)]
  have six : s ^ 18 = f 7 := by
    rw [show 18 = 3 * 6 by decide, pow_mul, hs]
    exact
      (by simpa only [map_pow, map_ofNat] using congrArg f (by decide : (2 : K) ^ 6 = 7))
  constructor
  · intro j v; obtain ⟨cube, zero, _⟩ := config.1 j; have z := congrArg f zero
    have g := congrArg f cube; simp only [map_pow, map_add, map_zero, map_mul] at z g
    refine
      ⟨?_, ?_, f (mult i j),
        (by simpa only [map_zero] using f.injective.ne (config.2.1 i j).1), ?_⟩
    · change
        2 ^ a i * (f (coord j 0) / s ^ a i) ^ 3 +
              2 ^ b i * (f (coord j 1) / s ^ b i) ^ 3 +
            (f (coord j 2) / 1) ^ 3 =
          0
      rw [div_one, div_pow, div_pow, invert, invert]; field_simp [two] at g ⊢
      linear_combination g
    · change f (coord j 0) / s ^ a i * (f (coord j 1) / s ^ b i) * (f (coord j 2) / 1) = 0
      rcases mul_eq_zero.mp z with e | e
      · rcases mul_eq_zero.mp e with e | e <;> simp [e]
      · simp [e]
    · have ex (k : ℕ) : (s ^ k) ^ 19 = s ^ k * (f 7) ^ k := by
        calc
          (s ^ k) ^ 19 = (s ^ k) ^ 18 * s ^ k := pow_succ ..
          _ = s ^ k * (f 7) ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul, six, mul_comm]
      have seven : f 7 ≠ 0 := by
        simpa only [map_zero] using f.injective.ne (by decide : (7 : K) ≠ 0)
      have red (k : ℕ) (v c y : K) (gg : ((7 : K) ^ k)⁻¹ * v = c * y) :
        (f v / s ^ k) ^ 19 = f c * (f y / s ^ k) := by
        have g := congrArg f gg
        simp only [map_mul, map_inv₀, map_pow] at g; rw [div_pow, frob, ex]
        field_simp [nz, seven] at g ⊢; linear_combination g
      intro u; fin_cases u
      · exact red (a i) _ _ _ ((config.2.1 i j).2 0)
      · exact red (b i) _ _ _ ((config.2.1 i j).2 1)
      · have h := ((config.2.1 i j).2 2); change 1 * coord j 2 = _ at h
        rw [one_mul] at h
        change (f (coord j 2) / 1) ^ 19 = f (mult i j) * (f (coord (perm i j) 2) / 1)
        rw [div_one, div_one, frob, h, map_mul]
  · intro x y z no g h
    have c : (s ^ a i * x) ^ 3 + (s ^ b i * y) ^ 3 + z ^ 3 = 0 := by
      simpa only [mul_pow, invert] using g
    obtain ⟨j, w, nw, u, v, fz⟩ :=
      fermatCover (s ^ a i * x) (s ^ b i * y) z (by simpa [nz] using no) c
        (by linear_combination s ^ (a i) * s ^ (b i) * h)
    refine ⟨j, w, nw, ?_, ?_, ?_⟩
    · change x = w * (f (coord j 0) / s ^ a i); field_simp [nz]; linear_combination u
    · change y = w * (f (coord j 1) / s ^ b i); field_simp [nz]; linear_combination v
    · simpa [rep] using fz

private def minor {T : Type*} [CommRing T] (v : J → C3 → T) (x y z : J) : T :=
  v x 0 * (v y 1 * v z 2 - v y 2 * v z 1) - v x 1 * (v y 0 * v z 2 - v y 2 * v z 0) +
    v x 2 * (v y 0 * v z 1 - v y 1 * v z 0)

private lemma collinear {T : Type*} [Field T] [Algebra K T] (s : T) (hs : s ^ 3 = 2)
    (i : I) (x y z : J) : minor (rep s i) x y z = 0 ↔ det coord x y z = 0 := by
  let f := algebraMap K T
  have two : (2 : T) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using f.injective.ne (by decide : (2 : K) ≠ 0)
  have nz : s ≠ 0 := fun h => two (by simpa [h] using hs.symm)
  have e : minor (rep s i) x y z = f (det coord x y z) / (s ^ a i * s ^ b i) := by
    unfold minor det rep; simp [map_add, map_sub, map_mul]; field_simp [nz]; ring
  rw [e, div_eq_zero_iff]; simp [nz]

private lemma ordFormula :
    ∀ i : I,
      ∀ j : V i,
        order i j =
          if i = 0 ∧ j.val + 2 ≥ rank i then 3
          else
            if i ≠ 0 ∧ (a i = 0 ∨ b i = 0 ∨ a i = b i) ∧ j.val + 1 = rank i then 3
            else 1 :=
  by decide +kernel

private lemma shape :
    ∀ i : I,
      rank i = (if i = 0 then 8 else if a i = 0 ∨ b i = 0 ∨ a i = b i then 4 else 2) :=
  by decide +kernel

/--
**Orbit-sum line relations on the axis points of diagonal cubics.** Over $\mathbf F_{19}$
take $2^aX^3+2^bY^3+Z^3=0$ for $0\le a,b<3$, and work over $\mathbf F_{19}[s]/(s^3-2)$. There
the curve has nine points with a zero coordinate, and every projective point of the curve with
$xyz=0$ is one of them. Let Frobenius raise the coordinates to the nineteenth power; it permutes
the nine points. Take the integral degree-zero divisors on the nine points that are
fixed by Frobenius. Put $H$ equal to the sum of the three points at $Z=0$.

Use the twelve divisors $P+Q+R$ for the triples of distinct collinear points among the nine,
and the nine divisors $3P$. For every Frobenius orbit $O$ of these twenty-one divisors impose
the relation $\sum_{D\in O} D-|O|H$. The resulting quotient is $C_3\oplus C_3$ when $a=b=0$, is
$C_3$ when exactly two of $a,b,0$ are equal, and is trivial when the three exponents are
distinct. The intended reading is that the nine points are the flexes of the cubic, that
$P+Q+R$ is its section by the line through $P,Q,R$, and that $3P$ is its section by the tangent
at $P$; these identifications are not formalized here. This concerns the lattice of orbit-sum
relations, without identifying it a priori with the full rational Picard group.

Source: Greg W. Anderson, [A determinantal procedure for calculating Jacobians of genus 1
curves](https://swc-math.github.io/aws/2000/00AndersonPD.pdf#page=4), Arizona Winter School 2000
project description, §2.1, p. 4, the diagonal-cubic check. The source gives a characteristic-zero
test family. The nine finite reductions, their Frobenius actions and integral divisor quotients
are a derived finite problem.
-/
public theorem frobenius_orbit_relations_among_flex_divisors_on_diagonal_cubics
    (a b : Fin 3) (T : Type*) [Field T] [DecidableEq T] [Algebra (ZMod 19) T] (s : T)
    (hs : s ^ 3 = 2) :
    Irreducible ((X : (ZMod 19)[X]) ^ 3 - 2) ∧
      ∃ (v : Fin 9 → Fin 3 → T) (p : Fin 9 → Fin 9) (H : Fin 9 → ℤ) (d :
        Fin 21 → Fin 9 → ℤ) (q : Fin 21 → Fin 21),
        Function.Injective p ∧
          Function.Injective d ∧
            (∀ j : Fin 9,
                (2 : T) ^ a.val * (v j 0) ^ 3 + 2 ^ b.val * (v j 1) ^ 3 + (v j 2) ^ 3 =
                    0 ∧
                  v j 0 * v j 1 * v j 2 = 0 ∧
                    ∃ c : T, c ≠ 0 ∧ ∀ u : Fin 3, (v j u) ^ 19 = c * v (p j) u) ∧
              (∀ x y z : T,
                  x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
                    (2 : T) ^ a.val * x ^ 3 + 2 ^ b.val * y ^ 3 + z ^ 3 = 0 →
                      x * y * z = 0 →
                        ∃ j : Fin 9,
                          ∃ c : T,
                            c ≠ 0 ∧ x = c * v j 0 ∧ y = c * v j 1 ∧ z = c * v j 2) ∧
                (∀ j : Fin 9, H j = if v j 2 = 0 then 1 else 0) ∧
                  (∀ j k l : Fin 9,
                      j < k →
                        k < l →
                          (v j 0 * (v k 1 * v l 2 - v k 2 * v l 1) -
                                  v j 1 * (v k 0 * v l 2 - v k 2 * v l 0) +
                                v j 2 * (v k 0 * v l 1 - v k 1 * v l 0) =
                              0 ↔
                            ∃ t : Fin 12,
                              ∀ u : Fin 9,
                                d (Fin.ofNat 21 t.val) u =
                                  (if u = j then 1 else 0) + (if u = k then 1 else 0) +
                                    (if u = l then 1 else 0))) ∧
                    (∀ t : Fin 12,
                        ∃ j k l : Fin 9,
                          j < k ∧
                            k < l ∧
                              ∀ u : Fin 9,
                                d (Fin.ofNat 21 t.val) u =
                                  (if u = j then 1 else 0) + (if u = k then 1 else 0) +
                                    (if u = l then 1 else 0)) ∧
                      (∀ j u : Fin 9,
                          d (Fin.ofNat 21 (12 + j.val)) u = if u = j then 3 else 0) ∧
                        (∀ l : Fin 21, ∀ j : Fin 9, d (q l) (p j) = d l j) ∧
                          (∀ l : Fin 21, q (q (q l)) = l) ∧
                            let R :=
                              if a = 0 ∧ b = 0 then 8
                              else if a = 0 ∨ b = 0 ∨ a = b then 4 else 2
                            ∃ r : ℕ,
                              r = R ∧
                                ∃ o : Fin r → ℕ,
                                  (∀ j : Fin r,
                                      o j =
                                        if a = 0 ∧ b = 0 ∧ j.val + 2 ≥ r then 3
                                        else
                                          if
                                              ¬(a = 0 ∧ b = 0) ∧
                                                (a = 0 ∨ b = 0 ∨ a = b) ∧
                                                  j.val + 1 = r then
                                            3
                                          else 1) ∧
                                    ∃ f : (Fin 9 → ℤ) →+ (∀ j : Fin r, ZMod (o j)),
                                      (let fixed (z : Fin 9 → ℤ) : Prop :=
                                        (∑ j : Fin 9, z j) = 0 ∧
                                          ∀ j : Fin 9, z (p j) = z j
                                      (∀ y, ∃ z, fixed z ∧ f z = y) ∧
                                        ∀ z,
                                          fixed z →
                                            (f z = 0 ↔
                                              ∃ u : Fin 21 → ℤ,
                                                ∀ j : Fin 9,
                                                  z j =
                                                    ∑ l : Fin 21,
                                                      (∑
                                                          t ∈
                                                            ({l, q l, q (q l)} :
                                                              Finset (Fin 21)),
                                                          (d t j - H j)) *
                                                        u l)) := by
  let i : I := ⟨3 * a.val + b.val, by have u := a.isLt; have v := b.isLt; omega⟩
  have ea : DiagonalCubicFlexOrbits.a i = a.val := by
    unfold DiagonalCubicFlexOrbits.a
    change (3 * a.val + b.val) / 3 = a.val; have h := b.isLt; omega
  have eb : DiagonalCubicFlexOrbits.b i = b.val := by
    change (3 * a.val + b.val) % 3 = b.val; have h := b.isLt; omega
  obtain ⟨_, _, _, _, _, _, _, _, inj, carry, period⟩ := check i
  refine
    ⟨cubicIrred, rep s i, perm i, axis, sec, linePerm i, inj, incidence.2.2.2, ?_, ?_, ?_,
      ?_, ?_, incidence.2.2.1, carry, period, ?_⟩
  · rw [← ea, ← eb]; exact (geom s hs i).1
  · rw [← ea, ← eb]; exact (geom s hs i).2
  · intro j; unfold axis rep; simp
  · intro x y z h g; change minor (rep s i) x y z = 0 ↔ _; rw [collinear s hs]
    exact incidence.1 x y z h g
  · intro t; obtain ⟨j, k, l, h, g, _, eq⟩ := incidence.2.1 t; exact ⟨j, k, l, h, g, eq⟩
  · intro R
    have zi : i = 0 ↔ a = 0 ∧ b = 0 := by
      simp only [Fin.ext_iff]
      change 3 * a.val + b.val = 0 ↔ a.val = 0 ∧ b.val = 0; omega
    have r : rank i = R := by
      unfold R; rw [shape]; simp only [zi, ea, eb, Fin.ext_iff]
      rfl
    refine ⟨rank i, r, order i, ?_, label i, (quotient i).1, ?_⟩
    · intro j; rw [ordFormula]; simp only [ne_eq, zi, ea, eb, Fin.ext_iff, and_assoc]; rfl
    · intro z hz; rw [(quotient i).2 z hz]; apply exists_congr; intro u
      exact ⟨fun h j => (congrFun h j).symm, fun h => (funext h).symm⟩


end DiagonalCubicFlexOrbits
