/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.ForwardSchemeDensity
public import MathlibExt.Combinatorics.Words.UniversalHittingSet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.PiLex

/-!
# When minimizers can reach density `O(1 / w)`

Let `α` be a finite linearly ordered alphabet of size `σ ≥ 2`. For a window size `w ≥ 1`, a
`k`-mer length `k` and an order `ord : (Fin k → α) → ℝ` on `k`-mers, the minimizer
`minimizerScheme hw ord` selects in each window of `w + k - 1` characters its leftmost smallest
`k`-mer, and `HasDensity` is its density. A family of minimizers, with `k = k w` and an order for
each `w`, is asymptotically optimal when its density is `O(1 / w)` as `w → ∞`. The lexicographic
order on `k`-mers compares them with `toLex`, letters ordered as in `α`.

The single target `minimizer_density_isBigO_threshold` states:

* if `k w ≥ log_σ w - c` for a constant `c` and all large `w`, the lexicographic minimizers have
  density `O(1 / w)`;
* if `log_σ w - k w → ∞`, then for no family of orders do the minimizers have density
  `O(1 / w)`;
* for every minimizer, the set of charged contexts of `w + k` characters is a universal hitting set
  for walks of `w` vertices of the de Bruijn graph of order `w + k`, whose relative size is the
  density of the minimizer.

## References

* H. Zheng, C. Kingsford and G. Marçais, "Improved design and analysis of practical minimizers",
  *Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.1 (Definition 5, Lemma 2),
  Section 2.2 (Lemmas 4–5, Theorem 2) and Section 2.3.2 (Theorem 4).
  https://doi.org/10.1093/bioinformatics/btaa472
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.AsymptoticOptimalityMinimizersWanted

open Filter Asymptotics
open Domains.Biology.ComputationalBiology.ModMinimizer
  Domains.Biology.ComputationalBiology.ForwardSchemeDensity MetaMathlibExt.UniversalHittingSet

variable {α : Type*}

/-- **When minimizers can reach density `O(1 / w)`.** Let `α` be a finite linearly ordered
alphabet of size `σ ≥ 2`, and write `log_σ` for `Real.logb σ`.

1. Threshold, sufficiency: let `c` be a real constant and `k w` a `k`-mer length for each window
   size `w` with `log_σ w - c ≤ k w` for all large `w`. Let `ord w` be the lexicographic order on
   `k w`-mers (`ord w x ≤ ord w y ↔ toLex x ≤ toLex y`) and `d w` the density of the minimizer
   `minimizerScheme hw (ord w)` for each `w ≥ 1`. Then `d w = O(1 / w)` as `w → ∞`.
2. Threshold, necessity: let `k w` be `k`-mer lengths with `log_σ w - k w → ∞` as `w → ∞`. For
   every family of orders `ord w` on `k w`-mers (ties allowed, broken to the leftmost `k`-mer) and
   densities `d w` of the minimizers `minimizerScheme hw (ord w)` for `w ≥ 1`, `d w` is not
   `O(1 / w)`.
3. Charged contexts form a universal hitting set: for every `w ≥ 1`, `k`, order `ord` on `k`-mers
   and density `d` of `minimizerScheme hw ord`, the set of contexts `c` of `w + k` characters with
   `Charged (minimizerScheme hw ord) c` is a `(d, w)`-universal hitting set: it meets every walk of
   `w` vertices of the de Bruijn graph of order `w + k`, and its relative size is `d`.

Source: H. Zheng, C. Kingsford and G. Marçais, "Improved design and analysis of practical
minimizers", *Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.2 (Lemmas 4–5,
Theorem 2) for parts 1–2 and Section 2.3.2 (Theorem 4) for part 3.
https://doi.org/10.1093/bioinformatics/btaa472 -/
public theorem_wanted minimizer_density_isBigO_threshold [Fintype α] [LinearOrder α]
    (hσ : 2 ≤ Fintype.card α) :
    (∀ (c : ℝ) (k : ℕ → ℕ) (ord : ∀ w, (Fin (k w) → α) → ℝ) (d : ℕ → ℝ),
      (∀ᶠ w : ℕ in atTop, Real.logb (Fintype.card α) (w : ℝ) - c ≤ (k w : ℝ)) →
      (∀ (w : ℕ) (x y : Fin (k w) → α), ord w x ≤ ord w y ↔ toLex x ≤ toLex y) →
      (∀ (w : ℕ) (hw : 0 < w), HasDensity (minimizerScheme hw (ord w)) (d w)) →
      d =O[atTop] fun w : ℕ => 1 / (w : ℝ)) ∧
    (∀ (k : ℕ → ℕ) (ord : ∀ w, (Fin (k w) → α) → ℝ) (d : ℕ → ℝ),
      Tendsto (fun w : ℕ => Real.logb (Fintype.card α) (w : ℝ) - (k w : ℝ)) atTop atTop →
      (∀ (w : ℕ) (hw : 0 < w), HasDensity (minimizerScheme hw (ord w)) (d w)) →
      ¬ d =O[atTop] fun w : ℕ => 1 / (w : ℝ)) ∧
    (∀ (w k : ℕ) (hw : 0 < w) (ord : (Fin k → α) → ℝ) (d : ℝ),
      HasDensity (minimizerScheme hw ord) d →
      IsRelativeSizeUHS {c : Fin (w + k) → α | Charged (minimizerScheme hw ord) c} d w)

end WantedExt.Biology.ComputationalBiology.AsymptoticOptimalityMinimizersWanted
