/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Preorder.Chain
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

namespace WantedExt.RingTheory.UniformPrimeChainsWanted

/-- If a finite-dimensional commutative ring `R` has a common length for its maximal prime
chains, then for every prime ideal `P`, the quotient `R ⧸ P` has finite Krull dimension and a
common length for its maximal prime chains, and `height P + dim (R ⧸ P) = dim R`. If `P` is
maximal, then `dim (Localization.AtPrime P) = dim R`.

Maximal chains are inclusion-maximal as sets, including at both endpoints; their lengths count
strict inclusions. `FiniteRingKrullDim` uses the nonempty-spectrum convention, and the fixed prime
ideal already ensures nonemptiness.

Source: Andreas Gathmann, *Commutative Algebra*, TU Kaiserslautern, 2013/14, Chapter 11,
Lemma 11.6, with Remarks 11.4 and 11.5 (a) and (b).
https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf -/
public theorem_wanted quotientAndLocalDimensions
    (R : Type*) [CommRing R] [FiniteRingKrullDim R]
    (hChains : ∃ n : ℕ, ∀ c : LTSeries (PrimeSpectrum R),
      IsMaxChain (· ≤ ·) (Set.range c.toFun) → c.length = n)
    (P : Ideal R) [P.IsPrime] :
    (FiniteRingKrullDim (R ⧸ P) ∧
      ∃ n : ℕ, ∀ c : LTSeries (PrimeSpectrum (R ⧸ P)),
        IsMaxChain (· ≤ ·) (Set.range c.toFun) → c.length = n) ∧
    (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) = ringKrullDim R ∧
    (P.IsMaximal → ringKrullDim (Localization.AtPrime P) = ringKrullDim R)

end WantedExt.RingTheory.UniformPrimeChainsWanted
