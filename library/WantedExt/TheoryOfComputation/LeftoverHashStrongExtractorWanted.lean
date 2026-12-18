/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.LeftoverHashLemma
public import CSLibExt.Crypto.RandomnessExtraction.LeftoverHash
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Cslib.Crypto.LeftoverHash

open Cslib.Algorithms.Lean.UniversalHashing
open Cslib.Security.QuantitativeInformationFlow
open scoped Cslib.Probability.PMF

/-- A strong `(k, ε)`-extractor retains its independent uniform seed: for every source
of min-entropy at least `k`, the joint seed and output law has statistical distance at most
`ε` from uniform. Fixed-length `r`-bit strings are encoded by `Fin (2 ^ r)`, and uniform
on the seed-output product encodes uniform on `d + m` bits. The min-entropy condition
is expressed equivalently as vulnerability at most `2 ^ (-k)`.

Source: S. Vadhan, *Pseudorandomness* (2012), Chapter 6, Definitions 6.13 and 6.16. -/
def IsStrongExtractor {n d m : ℕ}
    (Ext : Fin (2 ^ n) → Fin (2 ^ d) → Fin (2 ^ m)) (k ε : ℝ) : Prop :=
  ∀ X : PMF (Fin (2 ^ n)), vulnerability X ≤ (2 : ℝ) ^ (-k) →
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d))).bind fun s =>
        X.map fun x => (s, Ext x s))
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d) × Fin (2 ^ m))) ≤ ε

/-- **Leftover hash lemma as a strong extractor.** A 2-universal family indexed by all
`d`-bit seeds, hashing `n` bits to `m` bits, gives the strong `(k, ε)`-extractor
`Ext x s = h s x` whenever `ε > 0` and `m ≤ k - 2 log₂(1 / ε)`. Pairwise-independent
families are included, since 2-universality is the weaker sufficient hypothesis.
The natural-number output length supplies `0 ≤ m`; all encoded bitstring spaces are
finite and nonempty, including length zero.

Source: S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer
Science 7(1–3) (2012), Chapter 6, Definitions 6.13 and 6.16 and Theorem 6.18,
https://people.seas.harvard.edu/~salil/pseudorandomness/extractors.pdf. -/
theorem_wanted leftoverHash_isStrongExtractor (n d m : ℕ)
    (h : Fin (2 ^ d) → Fin (2 ^ n) → Fin (2 ^ m)) (k ε : ℝ)
    (hu : IsUniversalOn Finset.univ h) (hε : 0 < ε)
    (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 (1 / ε)) :
    IsStrongExtractor (fun x s => h s x) k ε

end Cslib.Crypto.LeftoverHash
