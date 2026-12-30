/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.UnitIntervalMajorization
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Extreme points of the mean-preserving spreads of a function

The repository page states that, for a non-decreasing right-continuous $f : [0, 1] \to \mathbb{R}$,
the extreme points of its set $\mathrm{MPS}(f)$ of mean-preserving spreads in $L^1([0, 1])$ are the
functions that equal $f$ outside a collection of disjoint intervals and the average of $f$ on each
of them, and that every extreme point is exposed. Both statements are targets.

## Main statements

In the namespace `MathlibExt.Analysis.Convex.UnitIntervalMajorization`:

* `mem_extremePoints_meanPreservingSpreads_iff`: the characterization of the extreme points.
* `extremePoints_meanPreservingSpreads_subset_exposedPoints`: every extreme point is exposed.

## References

* [A. Kleiner, B. Moldovanu and P. Strack, *Extreme points and majorization: economic
  applications*][kleiner2021extreme] (Section 2, Theorem 1 and Corollary 1, with proofs in the
  Appendix (Lemma A.1 and the following lemmas)) (not read; unverified).
-/

namespace MathlibExt.Analysis.Convex.UnitIntervalMajorization

open Set MeasureTheory

/-- **Characterization of the extreme points of the mean-preserving spreads of a function.** In
$L^1([0, 1])$, the space of classes of functions integrable on $[0, 1]$ for Lebesgue measure, equal
almost everywhere, let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and right-continuous, with its
set of mean-preserving spreads $\mathrm{MPS}(f)$ (`meanPreservingSpreads`). The repository page
states that $g$ is an extreme point of $\mathrm{MPS}(f)$ if and only if there is a collection of
disjoint intervals $[\underline x_i, \bar x_i)$, $i \in I$, such that for almost every
$x \in [0, 1]$, $g(x) = f(x)$ if $x \notin \bigcup_{i \in I} [\underline x_i, \bar x_i)$ and

$$
g(x) = \frac{1}{\bar x_i - \underline x_i}\int_{\underline x_i}^{\bar x_i} f(s)\, ds
$$

if $x \in [\underline x_i, \bar x_i)$. The intervals lie in $[0, 1]$, where $f$ is given: an
interval reaching outside $[0, 1]$ would average values of $f$ that the statement does not
restrict, and the converse direction would fail for it.

Source: as stated on the repository page
`extreme-points-of-the-mean-preserving-spreads-of-a-function.md` in the folder
`extreme-points-and-majorization/` of
`graph/roadmap/Economics/information-economics-and-contracts/`, which credits
[A. Kleiner, B. Moldovanu and P. Strack, *Extreme points and majorization: economic
applications*][kleiner2021extreme] (Section 2, Theorem 1 and Corollary 1, with proofs in the
Appendix (Lemma A.1 and the following lemmas)) (not read; unverified). -/
public theorem_wanted mem_extremePoints_meanPreservingSpreads_iff {f : ℝ → ℝ}
    (hf : IsNondecreasingRightContinuous f) (g : L1UnitInterval) :
    g ∈ (meanPreservingSpreads f).extremePoints ℝ ↔
      ∃ (I : Type) (lo hi : I → ℝ), (∀ i, Ico (lo i) (hi i) ⊆ Icc 0 1) ∧
        Pairwise (fun i j => Disjoint (Ico (lo i) (hi i)) (Ico (lo j) (hi j))) ∧
        ∀ᵐ x ∂unitVolume, (x ∉ ⋃ i, Ico (lo i) (hi i) → g x = f x) ∧
          ∀ i, x ∈ Ico (lo i) (hi i) → g x = 1 / (hi i - lo i) * ∫ s in lo i..hi i, f s

/-- **The extreme points of the mean-preserving spreads of a function are exposed.** In
$L^1([0, 1])$, the space of classes of functions integrable on $[0, 1]$ for Lebesgue measure,
equal almost everywhere, let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and right-continuous,
with its set of mean-preserving spreads $\mathrm{MPS}(f)$ (`meanPreservingSpreads`). The
repository page states that every extreme point of $\mathrm{MPS}(f)$ is exposed: for each extreme
point $g$ some continuous linear functional on $L^1$ attains its maximum over $\mathrm{MPS}(f)$
only at $g$. The hypothesis on $f$ is the page's; the statement does not need it, since membership
in $\mathrm{MPS}(f)$ already includes it.

Source: as stated on the repository page
`extreme-points-of-the-mean-preserving-spreads-of-a-function.md` in the folder
`extreme-points-and-majorization/` of
`graph/roadmap/Economics/information-economics-and-contracts/`, which credits
[A. Kleiner, B. Moldovanu and P. Strack, *Extreme points and majorization: economic
applications*][kleiner2021extreme] (Section 2, Theorem 1 and Corollary 1, with proofs in the
Appendix (Lemma A.1 and the following lemmas)) (not read; unverified). -/
public theorem_wanted extremePoints_meanPreservingSpreads_subset_exposedPoints {f : ℝ → ℝ}
    (_hf : IsNondecreasingRightContinuous f) :
    (meanPreservingSpreads f).extremePoints ℝ ⊆ (meanPreservingSpreads f).exposedPoints ℝ

end MathlibExt.Analysis.Convex.UnitIntervalMajorization
