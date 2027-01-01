/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.Slender
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Antichain

/-!
# Antichain growth of a language

A partial order on an alphabet induces lexicographic order on words. The usual `IsChain`
and `IsAntichain` predicates for this relation describe chains and antichains of words.
An antichain family only requires incomparability within each length. Growth is measured
using `countAtLength`, which counts the words of the given length in the language.

This follows Mestel, *Widths of Regular and Context-Free Languages*, FSTTCS 2019,
Section 2, Definitions 1, 2 and 7–9 (arXiv:1709.08696v5).
-/

@[expose] public section

open Filter

namespace Cslib.Language

variable {α : Type*}

/-- The lexicographic partial order on words induced by the alphabet order. A word is below
another if they are equal, it is a proper prefix, or the first differing letter is smaller.
Incomparable letters at the first difference do not become comparable by adding a suffix. -/
def LexLE [PartialOrder α] (u v : List α) : Prop :=
  u = v ∨ List.Lex (· < ·) u v

/-- An antichain family has an antichain of words at each length. Words of different lengths
need not be incomparable. -/
def IsAntichainFamily [PartialOrder α] (L : Language α) : Prop :=
  ∀ n, IsAntichain LexLE (lengthFiber L n)

/-- A language over a finite alphabet is exponential if for some `ε > 0` the limit superior
of its length-`n` count divided by `2 ^ (ε * n)` is positive. Every length fiber is finite, so
`countAtLength` can be read as a natural number. The limit superior is in the extended
nonnegative reals, so unbounded ratios are included. -/
def HasExponentialGrowth [Finite α] (L : Language α) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ 0 < limsup (fun n : ℕ ↦
    ENNReal.ofReal (((countAtLength L n).toNat : ℝ) / (2 : ℝ) ^ (ε * n))) atTop

/-- A language over a finite alphabet is polynomial if for some natural exponent `k` the
limit superior of its length-`n` count divided by `n ^ k` is finite. Existence does not change
when one restricts to natural exponents: for `n ≥ 1` a larger natural exponent gives no
smaller denominator. The ratio at `n = 0` does not affect the limit superior. -/
def HasPolynomialGrowth [Finite α] (L : Language α) : Prop :=
  ∃ k : ℕ, limsup (fun n : ℕ ↦
    ENNReal.ofReal (((countAtLength L n).toNat : ℝ) / (n : ℝ) ^ k)) atTop < ⊤

/-- A language has exponential antichain growth if it contains an exponential antichain
family. The family need not be an antichain across different lengths. -/
def HasExponentialAntichainGrowth [Finite α] [PartialOrder α] (L : Language α) : Prop :=
  ∃ K : _root_.Language α, K ≤ L ∧ IsAntichainFamily K ∧ HasExponentialGrowth K

/-- A language has polynomial antichain growth if each antichain family it contains has
polynomial growth. -/
def HasPolynomialAntichainGrowth [Finite α] [PartialOrder α] (L : Language α) : Prop :=
  ∀ K : _root_.Language α, K ≤ L → IsAntichainFamily K → HasPolynomialGrowth K

end Cslib.Language
