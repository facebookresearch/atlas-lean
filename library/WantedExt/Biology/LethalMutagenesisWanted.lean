/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace WantedExt.Biology.LethalMutagenesisWanted

open MeasureTheory
open scoped BigOperators

/-- **Lethal-mutagenesis criterion for extinction.** On a probability space, let
$\mathbf Z_n=(Z_n^0,\ldots,Z_n^R)$ be the measurable class counts in generation $n$,
starting from any finite population. A class-$r$ particle has exactly $r$ children.
Given the population history, each child independently stays in its parent's class
with probability $1-d$ or moves down one class with probability $d$, where
$0<d\leq 1$. Class-$0$ particles have no children. The joint probability generating
function specifies this offspring law on each finite population history.

If $(1-d)R<1$, then with probability one there is a finite generation $n$ in which
$Z_n^r=0$ for every class $r$.

Source: Fernando Antoneli, Francisco Bosco, Diogo Castro, and Luiz Mario Janini,
“Viral Evolution and Adaptation as a Multivariate Branching Process,” in
*BIOMAT 2012* (2013), 217–243. -/
theorem_wanted extinction_of_neutral_mul_maxCapacity_lt_one
    {Ω : Type*} [_mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [_hμ : IsProbabilityMeasure μ]
    (R : ℕ) (d : ℝ) (_hd : d ∈ Set.Ioc 0 1)
    (Z : ℕ → Ω → Fin (R + 1) → ℕ)
    (_hZ : ∀ (n : ℕ) (r : Fin (R + 1)), Measurable (fun ω => Z n ω r))
    (_hbranch : ∀ (n : ℕ) (h : Fin (n + 1) → Fin (R + 1) → ℕ)
        (s : Fin (R + 1) → ℝ), (∀ r, s r ∈ Set.Icc 0 1) →
        let A : Set Ω := {ω | ∀ k : Fin (n + 1), Z k.val ω = h k}
        (∫ ω in A, (∏ r : Fin (R + 1), (s r) ^ (Z (n + 1) ω r)) ∂μ) =
          (μ A).toReal * (∏ i : Fin R,
            ((1 - d) * s i.succ + d * s i.castSucc) ^
              ((i.val + 1) * h (Fin.last n) i.succ)))
    (_hsub : (1 - d) * (R : ℝ) < 1) :
    μ {ω | ∃ n : ℕ, ∀ r : Fin (R + 1), Z n ω r = 0} = 1

end WantedExt.Biology.LethalMutagenesisWanted
