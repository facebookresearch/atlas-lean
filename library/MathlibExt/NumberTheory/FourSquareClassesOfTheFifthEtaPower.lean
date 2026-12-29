/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-!
# Four square classes of the fifth eta power

Finite checks on the coefficients of $\eta(24z)^5$: a Hecke-type identity at four primes, and a
divisor-sum lift from four square classes whose quotients agree at the integers up to 25 prime
to 6. The main theorem is stated at the end; the definitions it uses come first.
-/

namespace MetaMathlibExt
namespace BuzzardEta
open PowerSeries
noncomputable section
private def eTabPart0 : Array ℤ := #[1,-1,-1,0,0,1,0,1,0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,1,0,0,0,
    1,0,0,0,0,0]
private def eTabPart1 : Array ℤ := #[0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,
    0,0,0,0,0]
private def eTabPart2 : Array ℤ := #[0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0,0]
private def eTabPart3 : Array ℤ := #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,
    0,0,-1,0]
private def eTabPart4 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,
    0,0,0,0]
private def eTabPart5 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,
    -1,0,0,0,0]
private def eTabPart6 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
    0,0,1,0]
private def eTabPart7 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,
    0,0,0,0]
private def eTabPart8 : Array ℤ := #[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,1]
private def eTabPart9 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart10 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,
    0,0,0,0,0]
private def eTabPart11 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
    0,0,0,0]
private def eTabPart12 : Array ℤ := #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart13 : Array ℤ := #[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,
    0,0,0,0,0]
private def eTabPart14 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0]
private def eTabPart15 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart16 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart17 : Array ℤ := #[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart18 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart19 : Array ℤ := #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart20 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart21 : Array ℤ := #[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart22 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart23 : Array ℤ := #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart24 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart25 : Array ℤ := #[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart26 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart27 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart28 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,-1,0,0]
private def eTabPart29 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,
    0,0,0,0,0]
private def eTabPart30 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart31 : Array ℤ := #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart32 : Array ℤ := #[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart33 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,
    0,0,0,0,0]
private def eTabPart34 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart35 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart36 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart37 : Array ℤ := #[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart38 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,-1]
private def eTabPart39 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    -1,0,0,0]
private def eTabPart40 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart41 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
    0,0,0,0]
private def eTabPart42 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart43 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart44 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart45 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart46 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart47 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart48 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart49 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart50 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart51 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def eTabPart52 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart53 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart54 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
    0,0,0,0]
private def eTabPart55 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart56 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    -1,0,0,0]
private def eTabPart57 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,-1]
private def eTabPart58 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart59 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart60 : Array ℤ := #[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart61 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def eTabPart62 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def eTab (n : ℕ) : ℤ := ((#[eTabPart0,eTabPart1,eTabPart2,eTabPart3,eTabPart4,
    eTabPart5,eTabPart6,eTabPart7,
    eTabPart8,eTabPart9,eTabPart10,eTabPart11,eTabPart12,eTabPart13,eTabPart14,eTabPart15,
    eTabPart16,eTabPart17,eTabPart18,eTabPart19,eTabPart20,eTabPart21,eTabPart22,
    eTabPart23,eTabPart24,eTabPart25,eTabPart26,eTabPart27,eTabPart28,eTabPart29,
    eTabPart30,eTabPart31,eTabPart32,eTabPart33,eTabPart34,eTabPart35,eTabPart36,
    eTabPart37,eTabPart38,eTabPart39,eTabPart40,eTabPart41,eTabPart42,eTabPart43,
    eTabPart44,eTabPart45,eTabPart46,eTabPart47,eTabPart48,eTabPart49,eTabPart50,
    eTabPart51,eTabPart52,eTabPart53,eTabPart54,eTabPart55,eTabPart56,eTabPart57,
    eTabPart58,eTabPart59,eTabPart60,eTabPart61,eTabPart62] : Array (Array ℤ))[n/32]!).getD (n%32) 0
private def idxPart0 : Array ℤ := #[0,1,-1,0,0,2,0,-2,0,0,0,0,3,0,0,-3,0,0,0,0,0,0,4,0,0,0,-4,
    0,0,0,0,0]
private def idxPart1 : Array ℤ := #[0,0,0,5,0,0,0,0,-5,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,-6,0,0,
    0,0,0,0]
private def idxPart2 : Array ℤ := #[0,0,0,0,0,0,7,0,0,0,0,0,0,-7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    8,0,0,0]
private def idxPart3 : Array ℤ := #[0,0,0,0,-8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,
    0,0,-9,0]
private def idxPart4 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,
    -10,0,0,0,0]
private def idxPart5 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,
    -11,0,0,0,0]
private def idxPart6 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,
    0,0,-12,0]
private def idxPart7 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,
    0,0,0,0]
private def idxPart8 : Array ℤ := #[0,0,0,0,-13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,14]
private def idxPart9 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,-14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart10 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-15,0,
    0,0,0,0,0]
private def idxPart11 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,
    0,0,0,0]
private def idxPart12 : Array ℤ := #[0,0,0,0,0,0,0,0,-16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart13 : Array ℤ := #[0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-17,
    0,0,0,0,0]
private def idxPart14 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,18,0,0]
private def idxPart15 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-18,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart16 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart17 : Array ℤ := #[0,0,0,0,0,0,0,-19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart18 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart19 : Array ℤ := #[0,0,-20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart20 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart21 : Array ℤ := #[-21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart22 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart23 : Array ℤ := #[0,-22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart24 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart25 : Array ℤ := #[0,0,0,0,0,-23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart26 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart27 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,-24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart28 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,25,0,0]
private def idxPart29 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-25,0,0,0,0,
    0,0,0,0,0]
private def idxPart30 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart31 : Array ℤ := #[0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart32 : Array ℤ := #[0,0,0,-26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart33 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,0,0,0,
    0,0,0,0]
private def idxPart34 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-27,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart35 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart36 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart37 : Array ℤ := #[0,0,0,0,0,0,-28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart38 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,29]
private def idxPart39 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    -29,0,0,0]
private def idxPart40 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart41 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,0,0,0,0,
    0,0,0,0]
private def idxPart42 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart43 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart44 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart45 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-31,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart46 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart47 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart48 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-32,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart49 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart50 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart51 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-33,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart52 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart53 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart54 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-34,0,0,0,
    0,0,0,0,0]
private def idxPart55 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart56 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    35,0,0,0]
private def idxPart57 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,-35]
private def idxPart58 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart59 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart60 : Array ℤ := #[0,0,0,0,0,0,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0]
private def idxPart61 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,-36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def idxPart62 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idx (n : ℕ) : ℤ := ((#[idxPart0,idxPart1,idxPart2,idxPart3,idxPart4,idxPart5,
    idxPart6,idxPart7,idxPart8,
    idxPart9,idxPart10,idxPart11,idxPart12,idxPart13,idxPart14,idxPart15,idxPart16,
    idxPart17,idxPart18,idxPart19,idxPart20,idxPart21,idxPart22,idxPart23,idxPart24,
    idxPart25,idxPart26,idxPart27,idxPart28,idxPart29,idxPart30,idxPart31,idxPart32,
    idxPart33,idxPart34,idxPart35,idxPart36,idxPart37,idxPart38,idxPart39,idxPart40,
    idxPart41,idxPart42,idxPart43,idxPart44,idxPart45,idxPart46,idxPart47,idxPart48,
    idxPart49,idxPart50,idxPart51,idxPart52,idxPart53,idxPart54,idxPart55,idxPart56,
    idxPart57,idxPart58,idxPart59,idxPart60,idxPart61,idxPart62] : Array
      (Array ℤ))[n/32]!).getD (n%32) 0
private lemma ec (n : ℕ) (hn : n ≤ 2005) : PowerSeries.coeff n (PowerSeries.pentagonalSeries
    ℤ)=eTab n := by
  by_cases h:n∈Set.range pentagonal
  · obtain ⟨k,rfl⟩:=h
    have g:=two_mul_natCast_pentagonal k; have le : (pentagonal k:ℤ)≤2005 := by exact_mod_cast hn
    have bd : -45≤k ∧ k≤45 := by constructor <;> by_contra! h <;> nlinarith
    let i : Fin 91 := ⟨(k+45).toNat,by omega⟩
    have e : k=(i.val:ℤ)-45 := by dsimp [i]; omega
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,Int.coe_negOnePow,e,pentagonal_def]
    rw [e,pentagonal_def] at hn
    exact (by decide +kernel : ∀ i:Fin 91,let k:ℤ:=i.val-45; let j:=(k*(3*k-1)/2).toNat
      j≤2005 → (-1:ℤ)^k.natAbs=eTab j) i hn
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]; symm; by_contra ne
    apply h; refine ⟨idx n,?_⟩; rw [pentagonal_def]
    have e : ∀ i j:Fin 45,let n:=45*i.val+j.val
    n≤2005 → eTab n≠0 → ((idx n*(3*idx n-1)/2).toNat)=n := by decide +kernel
    let i : Fin 45 := ⟨n/45,by omega⟩; let j : Fin 45 := ⟨n%45,Nat.mod_lt _ (by decide)⟩
    have eq:n=45*i.val+j.val := by dsimp [i,j]; omega
    exact Eq.mpr (congrArg (fun t => (idx t*(3*idx t-1)/2).toNat=t) eq) (e i j (eq ▸ hn) (eq ▸ ne))
private def posE : Finset ℕ := ([0,5,7,22,26,51,57,92,100,145,155,210,222,287,301,376,392,477,
    495,590,610,715,737,852,876,1001,1027,1162,1190,1335,1365,1520,1552,1717,1751,1926,
      1962]:List ℕ).toFinset
private def negE : Finset ℕ := ([1,2,12,15,35,40,70,77,117,126,176,187,247,260,330,345,425,
    442,532,551,651,672,782,805,925,950,1080,1107,1247,1276,1426,1457,1617,1650,1820,
      1855]:List ℕ).toFinset
private def base : ℕ := 2^36
private def poly (v : Finset ℕ) : Polynomial ℕ := ∑ j ∈ v,Polynomial.X^j
private def val (v : Finset ℕ) : ℕ := ∑ j ∈ v,base^j
private def plus {A : Type*} [CommSemiring A] (x y : A) := x^5+10*x^3*y^2+5*x*y^4
private def minus {A : Type*} [CommSemiring A] (x y : A) := 5*x^4*y+10*x^2*y^3+y^5
private def pp := plus (poly posE) (poly negE)
private def nn := minus (poly posE) (poly negE)
private def digit5 (n : ℕ) : ℤ := ((plus (val posE) (val negE)/base^n%base:ℕ):ℤ)-
  ((minus (val posE) (val negE)/base^n%base:ℕ):ℤ)
private lemma deval (p : Polynomial ℕ) (x : ℕ) : p.eval x=p.coeff 0+x*p.divX.eval x := by
  conv_lhs => rw [←Polynomial.X_mul_divX_add p]
  simp [add_comm]
private lemma digit (p : Polynomial ℕ) (h : p.eval 1 < base) (n : ℕ) : p.coeff n=p.eval
    base/base^n%base := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero,Nat.div_one,deval p base,Nat.add_mul_mod_self_left]
    have hh:=deval p 1; simp only [one_mul] at hh; rw [Nat.mod_eq_of_lt (by omega)]
  | succ n ih =>
    have hh:=deval p 1; simp only [one_mul] at hh
    have lo : p.coeff 0<base := by omega
    rw [←Polynomial.coeff_divX,ih p.divX (by omega),pow_succ',←Nat.div_div_eq_div_mul]
    conv_rhs => rw [deval p base,Nat.add_mul_div_left _ _ (by decide : 0<base),
      Nat.div_eq_of_lt lo,zero_add]
private abbrev castZ := Nat.castRingHom ℤ
private def approx : Polynomial ℤ := (poly posE).map castZ-(poly negE).map castZ
private lemma sizeP (v : Finset ℕ) : (poly v).eval 1=v.card := by
  simp [poly,Polynomial.eval_finsetSum]
private lemma sizeN : pp.eval 1<base ∧ nn.eval 1<base := by
  simp only [pp,nn,plus,minus,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,sizeP]; decide +kernel
private lemma evp (v : Finset ℕ) : (poly v).eval base=val v := by
  simp [poly,val,Polynomial.eval_finsetSum]
private lemma digits (n : ℕ) : (pp.coeff n:ℤ)-(nn.coeff n:ℤ)=digit5 n := by
  rw [digit pp sizeN.1,digit nn sizeN.2]
  simp only [pp,nn,digit5,plus,minus,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_ofNat,evp]
private lemma raw (n : ℕ) : (approx^5).coeff n=digit5 n := by
  have e : approx^5=pp.map castZ-nn.map castZ := by
    simp [approx,pp,nn,plus,minus,Polynomial.map_ofNat]; ring
  rw [e,Polynomial.coeff_sub,Polynomial.coeff_map,Polynomial.coeff_map]; exact digits n
private lemma approxC (n : ℕ) (hn : n ≤ 2005) : PowerSeries.coeff n (pentagonalSeries
    ℤ)=approx.coeff n := by
  rw [ec _ hn]
  simp only [approx,Polynomial.coeff_sub,Polynomial.coeff_map,poly,Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow,Finset.sum_ite_eq]
  let i:Fin 45:=⟨n/45,by omega⟩; let j:Fin 45:=⟨n%45,Nat.mod_lt _ (by decide)⟩
  have en:n=45*i.val+j.val := by dsimp [i,j]; omega
  rw [en] at hn ⊢; exact (by decide +kernel : ∀ i j:Fin 45,let n:=45*i.val+j.val
    n≤2005 → eTab n=(((if n∈posE then 1 else 0):ℕ):ℤ)-(((if n∈negE then 1 else 0):ℕ):ℤ)) i j hn
private lemma powerCoeff (n : ℕ) (hn : n ≤ 2005) : PowerSeries.coeff n ((pentagonalSeries
    ℤ)^5)=digit5 n := by
  have h : (PowerSeries.X:PowerSeries ℤ)^2006 ∣ pentagonalSeries ℤ-(approx:PowerSeries ℤ) := by
    apply PowerSeries.X_pow_dvd_iff.mpr; intro j hj
    rw [map_sub,Polynomial.coeff_coe,approxC _ (by omega),sub_self]
  have z := h.trans (sub_dvd_pow_sub_pow (pentagonalSeries ℤ) (approx:PowerSeries ℤ) 5)
  have atN := PowerSeries.X_pow_dvd_iff.mp z n (by omega)
  rw [map_sub,←Polynomial.coe_pow,Polynomial.coeff_coe,raw] at atN; exact sub_eq_zero.mp atN
/-- **Coefficients of the fifth eta power.** The coefficient of $q^n$ in
$q^5\prod_{j\ge1}(1-q^{24j})^5$: zero unless $n\equiv5\pmod{24}$, and otherwise the coefficient of
$q^{(n-5)/24}$ in the fifth power of Euler's pentagonal series. -/
public def coefficient (n : ℕ) : ℤ := if n%24=5 then coeff ((n-5)/24) ((pentagonalSeries
    ℤ)^5) else 0
private def a (n : ℕ) : ℤ := if n%24=5 then digit5 ((n-5)/24) else 0
private lemma eqA (n : ℕ) (h : n ≤ 48125) : coefficient n=a n := by
  unfold coefficient a; split
  · exact powerCoeff _ (by omega)
  · rfl
/-- **The character $\chi(n)=(12/n)$**, as a Jacobi symbol. -/
public def chi (n : ℕ) : ℤ := jacobiSym 12 n
/-- **Hecke-type combination at $p^2$.** For a coefficient function $f$, an integer $p$ and an
index $n$, the value $f(p^2n)+\chi(p)(n/p)\,p\,f(n)+p^3f(n/p^2)$; the last term is present only
when $p^2\mid n$. -/
public def hecke (f : ℕ → ℤ) (p n : ℕ) := f (p^2*n)+chi p*jacobiSym n p*p*f n+
    (if p^2∣n then (p:ℤ)^3*f (n/p^2) else 0)
/-- **Divisor-sum lift.** For a coefficient function $f$, a square class $t$ and an index $n$, the
sum $\sum_{d\mid n}\chi(d)(t/d)\,d\,f(t(n/d)^2)$ over the positive divisors $d$ of $n$. -/
public def liftC (f : ℕ → ℤ) (t n : ℕ) := ∑ d ∈ (Finset.range (n+1)).filter (fun d => 0<d ∧ d∣n),
    chi d*jacobiSym t d*d*f (t*(n/d)^2)
/-- The four primes $5,7,11,13$ used in the main theorem. -/
public def primes : Fin 4 → ℕ := ![5,7,11,13]
/-- The four values $-6,16,12,38$ paired with `primes` in the main theorem. -/
public def eigen : Fin 4 → ℤ := ![-6,16,12,38]
/-- The four square classes $t=5,29,53,77$. -/
public def classes : Fin 4 → ℕ := ![5,29,53,77]
/-- The four values $1,-5,5,10$ paired with `classes` in the main theorem. -/
public def seeds : Fin 4 → ℤ := ![1,-5,5,10]
/-- The nine integers $1,5,7,11,13,17,19,23,25$: those $1\le n\le25$ prime to $6$. -/
public def indices : Fin 9 → ℕ := ![1,5,7,11,13,17,19,23,25]
/-- The nine values $1,-6,16,12,38,126,-20,168,-89$ paired with `indices` in the main
theorem. -/
public def values : Fin 9 → ℤ := ![1,-6,16,12,38,126,-20,168,-89]
private lemma heckeEq (i : Fin 4) (n : Fin 122) : hecke coefficient (primes i) n=eigen
    i*coefficient n := by
  have lim := (by decide +kernel : ∀ (i:Fin 4) (n:Fin 122),(primes i)^2*n.val≤48125) i n
  unfold hecke
  rw [eqA _ lim,eqA _ (by omega),eqA _ (by have := Nat.div_le_self n.val ((primes i)^2); omega)]
  exact (by decide +kernel : ∀ (i:Fin 4) (n:Fin 122),hecke a (primes i) n=eigen i*a n) i n
private lemma liftEq (i : Fin 4) (j : Fin 9) : liftC coefficient (classes i) (indices j)=seeds
    i*values j := by
  have h := (by decide +kernel : ∀ i:Fin 4,∀ j:Fin 9,classes i*(indices j)^2≤48125) i j
  have e : liftC coefficient (classes i) (indices j)=liftC a (classes i) (indices j) := by
    unfold liftC; apply Finset.sum_congr rfl; intro d hd
    rw [eqA _ (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_self ..) _)) h)]
  rw [e]; exact (by decide +kernel : ∀ i j,liftC a (classes i) (indices j)=seeds i*values j) i j
end
end BuzzardEta
open BuzzardEta

/-- **Four square classes of the fifth eta power and their weight-four coefficients.**
Let $a_m=[q^m]q^5\prod_{j\ge1}(1-q^{24j})^5$ and $\chi(d)=(12/d)$. For $0\le m\le121$
the coefficient $a_{p^2m}+\chi(p)(m/p)p a_m+p^3a_{m/p^2}$ equals $\lambda_pa_m$, with a
nonintegral subscript contributing zero. At $p=5,7,11,13$ the values are $-6,16,12,38$.
For $t=5,29,53,77$ set $A_t(n)=\sum_{d\mid n}\chi(d)(t/d)d\,a_{t(n/d)^2}$.
The four $a_t$ are $1,-5,5,10$. For every $1\le n\le25$ prime to 6, the four quotients
$A_t(n)/a_t$ coincide: in increasing order of $n$ they are $1,-6,16,12,38,126,-20,168,-89$.
The last coefficient is $(-6)^2-5^3$. No identity outside these finite ranges is asserted.

Source: Kevin Buzzard, *Notes on modular forms of half-integral weight* (2 October 2013),
[§5, p. 4; §§9–10, pp. 7–8](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/modular_forms_of_half_integral_weight.pdf#page=8). -/
public theorem four_square_classes_of_the_fifth_eta_power_and_their_weight_four_coefficients :
    (∀ i:Fin 4,∀ n:Fin 122,hecke coefficient (primes i) n=eigen i*coefficient n) ∧
    (∀ i:Fin 4,coefficient (classes i)=seeds i) ∧
    (∀ n:ℕ,1≤n → n≤25 → (n.Coprime 6 ↔ ∃ j,indices j=n)) ∧
    (∀ i:Fin 4,∀ j:Fin 9,liftC coefficient (classes i) (indices j)=seeds i*values j) ∧
    values 8=(values 1)^2-5^3 := by
  refine ⟨heckeEq,?_,?_,liftEq,by decide +kernel⟩
  · intro i; rw [eqA _ ((by decide : ∀ i,classes i≤48125) i)]; revert i; decide +kernel
  · intro n lo hi
    exact (by decide +kernel : ∀ n:Fin 26,0<n.val → (n.val.Coprime 6 ↔ ∃ j,indices j=n.val))
      ⟨n,by omega⟩ lo
end MetaMathlibExt
