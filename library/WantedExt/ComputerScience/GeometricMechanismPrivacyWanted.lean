/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import CSLibExt.Privacy.DiscreteLaplace

/-!
# Privacy and tails of the geometric mechanism

The geometric mechanism adds discrete Laplace (two-sided geometric) noise to an integer-valued
query. The target statement is its pure differential privacy for a query of integer sensitivity
`Δ ≥ 1`, together with the tails of the noise and the effect of shifting it.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

universe u

/-- **Privacy and tails of the geometric mechanism.** Let `ε > 0`. For a scale `s > 0`, the
discrete Laplace law of scale `s` is `twoSidedGeometric` with decay `α = exp (-1 / s)`: the
probability mass function on `ℤ` with mass `((1 - α) / (1 + α)) * α ^ |z|` at `z`.

1. Let `f : X → ℤ` have sensitivity at most an integer `Δ ≥ 1` for a neighbouring relation `Adj`
   on `X`: `|f x - f y| ≤ Δ` whenever `Adj x y`. Releasing `f x + Z`, where `Z` has the discrete
   Laplace law of scale `Δ / ε`, is `(ε, 0)`-differentially private for `Adj`: the output laws,
   as measures on `ℤ`, satisfy `DifferentiallyPrivate Adj _ ε 0`.
2. Let `Y` have the discrete Laplace law of scale `1 / ε`, so that its decay is `exp (-ε)`. For
   every integer `m ≥ 1`, `Pr[Y ≥ m] = Pr[Y ≤ -m] = exp (-ε (m - 1)) / (exp ε + 1)`.
3. For every integer `s` and every set `S` of integers, `Pr[Y + s ∈ S] ≤ exp (ε |s|) Pr[Y ∈ S]`
   and `Pr[Y ∈ S] ≤ exp (ε |s|) Pr[Y + s ∈ S]`: shifting the noise by `s` changes every
   probability by a factor at most `exp (ε |s|)`.

The law of `f x + Z` is the image of the law of `Z` under `z ↦ f x + z`, and the law of `Y + s`
is the image of the law of `Y` under `z ↦ z + s`.

Sources: C. L. Canonne, G. Kamath and T. Steinke, *The Discrete Gaussian for Differential
Privacy*, Advances in Neural Information Processing Systems 33 (2020), read in arXiv:2004.00010v6,
§4: Definition 28 (the discrete Laplace law of scale `t`), Lemma 29 (part 1, for real `Δ > 0`
and datasets differing in one entry) and Lemma 30 (part 2, for all `m ∈ ℕ`). Here the
neighbouring relation `Adj` is a parameter; the source does not prove part 1 for other
relations. A. Ghosh, T. Roughgarden and M. Sundararajan, *Universally Utility-Maximizing Privacy
Mechanisms*, SIAM J. Comput. 41(6) (2012), 1673–1693, read in arXiv:0811.2841v3, Example 2.1:
the geometric mechanism for count queries, whose probabilities at adjacent points of the range
differ by the factor `exp ε`. The sources do not prove part 3 for shifts other than `±1`. -/
public theorem_wanted geometricMechanism_privacy_tails (ε : ℝ) (hε : 0 < ε) :
    let discreteLaplace : (s : ℝ) → 0 < s → PMF ℤ := fun s hs =>
      twoSidedGeometric (ENNReal.ofReal (Real.exp (-1 / s)))
        (ENNReal.ofReal_lt_one.mpr
          (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hs)))
    let Y := discreteLaplace (1 / ε) (one_div_pos.mpr hε)
    (∀ (X : Type u) (Adj : X → X → Prop) (f : X → ℤ) (Δ : ℕ) (hΔ : 1 ≤ Δ),
      (∀ ⦃x y : X⦄, Adj x y → |f x - f y| ≤ Δ) →
      DifferentiallyPrivate Adj
        (fun x => ((discreteLaplace ((Δ : ℝ) / ε) (div_pos (Nat.cast_pos.mpr hΔ) hε)).map
          (fun z => f x + z)).toMeasure) ε 0) ∧
    (∀ m : ℤ, 1 ≤ m →
      Y.toMeasure (Set.Ici m) =
          ENNReal.ofReal (Real.exp (-ε * ((m : ℝ) - 1)) / (Real.exp ε + 1)) ∧
        Y.toMeasure (Set.Iic (-m)) =
          ENNReal.ofReal (Real.exp (-ε * ((m : ℝ) - 1)) / (Real.exp ε + 1))) ∧
    ∀ (s : ℤ) (S : Set ℤ),
      (Y.map (fun z => z + s)).toMeasure S ≤
          ENNReal.ofReal (Real.exp (ε * |(s : ℝ)|)) * Y.toMeasure S ∧
        Y.toMeasure S ≤
          ENNReal.ofReal (Real.exp (ε * |(s : ℝ)|)) * (Y.map (fun z => z + s)).toMeasure S

end Cslib.Crypto.Privacy
