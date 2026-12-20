/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.DumontThomasNumerationDumontThomasRepFibonacciIffFibonacciComplement

/-!
# Fibonacci complement numeration tests

Tests positive and negative words, both implications, and each forbidden digit pattern.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
  ℤ*, INTEGERS 24 (2024), Article A112, Proposition 9.2.
-/

namespace MathlibExtTest.Combinatorics.Words
namespace DumontThomasNumerationDumontThomasRepFibonacciIffFibonacciComplement

open MetaMathlibExt

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) :
    IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 2 [0, 1, 0] := by
  apply (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ 2 [0, 1, 0]).mpr
  decide

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) :
    IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0])
      γ 2 (-3) [1, 0, 0, 1, 0] := by
  apply (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ (-3) [1, 0, 0, 1, 0]).mpr
  decide

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) :
    IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 0 [0] := by
  apply (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ 0 [0]).mpr
  decide

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) :
    IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 (-1) [1] := by
  apply (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ (-1) [1]).mpr
  decide

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) (n : ℤ)
    (h : IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 n [0, 1, 0]) :
    n = 2 := by
  have hc := (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ n [0, 1, 0]).mp h
  exact hc.2.2.2.2.2.symm.trans (by decide)

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) (n : ℤ)
    (h : IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 n [1, 0, 0, 1, 0]) :
    n = -3 := by
  have hc := (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ n [1, 0, 0, 1, 0]).mp h
  exact hc.2.2.2.2.2.symm.trans (by decide)

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) (n : ℤ) :
    ¬ IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 n [0, 1] := by
  intro h
  have hc := (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ n [0, 1]).mp h
  exact (by decide : ¬ (([0, 1] : List ℕ).length % 2 = 1)) hc.1

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) (n : ℤ) :
    ¬ IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 n [0, 2, 0] := by
  intro h
  have hc := (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ n [0, 2, 0]).mp h
  exact (by decide : ¬ (∀ d ∈ ([0, 2, 0] : List ℕ), d < 2)) hc.2.1

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) (n : ℤ) :
    ¬ IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 n [0, 1, 1] := by
  intro h
  have hc := (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ n [0, 1, 1]).mp h
  exact (by decide : ¬ (¬ [1, 1] <:+: ([0, 1, 1] : List ℕ))) hc.2.2.1

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) (n : ℤ) :
    ¬ IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 n [0, 0, 0] := by
  intro h
  have hc := (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ n [0, 0, 0]).mp h
  exact (by decide : ¬ (¬ [0, 0, 0] <+: ([0, 0, 0] : List ℕ))) hc.2.2.2.1

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) (n : ℤ) :
    ¬ IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2 n [1, 0, 1] := by
  intro h
  have hc := (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ n [1, 0, 1]).mp h
  exact (by decide : ¬ (¬ [1, 0, 1] <+: ([1, 0, 1] : List ℕ))) hc.2.2.2.2.1

example (γ : ℤ → Fin 2)
    (hγ : IsTwoSidedPeriodicPoint (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) γ 2)
    (hγneg : γ (-1) = 1) (hγ₀ : γ 0 = 0) :
    ¬ IsDumontThomasRep (fun a : Fin 2 => if a = 0 then [0, 1] else [0])
      γ 2 3 [0, 1, 0] := by
  intro h
  have hc := (dumontThomasRep_fibonacci_iff_fibonacciComplement
    γ hγ hγneg hγ₀ 3 [0, 1, 0]).mp h
  exact (by decide : fibonacciComplementValue [0, 1, 0] ≠ 3) hc.2.2.2.2.2

end DumontThomasNumerationDumontThomasRepFibonacciIffFibonacciComplement
end MathlibExtTest.Combinatorics.Words
