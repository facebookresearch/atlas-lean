/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic

/-!
# Privacy amplification by subsampling

Datasets are finite sets of records from a universe `U`. Two neighbouring relations are used:
remove/add-one (`addRemoveOneAdj`) and substitute-one (`substituteOneAdj`). Running a mechanism
on a random subsample of its input gives a new mechanism: under Poisson subsampling with rate `q`
(`poissonSubsampled`) every record is kept independently with probability `q`, and under
sampling without replacement (`withoutReplacementSubsampled`) a uniformly random subset of `m`
records is kept.

`privacy_amplification_by_subsampling` states that an `(ε, δ)`-differentially private mechanism
becomes `(log (1 + q (e^ε - 1)), q δ)`-differentially private, with Poisson subsampling for the
remove/add-one relation and with sampling without replacement (`q = m / n`) for the
substitute-one relation, and that this bound is attained.

## References

* [B. Balle, G. Barthe and M. Gaboardi, *Privacy Amplification by Subsampling: Tight Analyses via
  Couplings and Divergences*][balle2018subsampling]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

universe u v

/-- **Remove/add-one neighbouring sets.** Two finite sets of records `x x' : Finset U` are
neighbours when one is obtained from the other by adding a single record: `x ⊆ x'` and
`|x'| = |x| + 1`, or `x' ⊆ x` and `|x| = |x'| + 1`.

Source: [B. Balle, G. Barthe and M. Gaboardi, *Privacy Amplification by Subsampling: Tight
Analyses via Couplings and Divergences* (§4, p. 9)][balle2018subsampling], the remove/add-one
relation, there for multisets, of which sets are a special case. -/
def addRemoveOneAdj {U : Type*} (x x' : Finset U) : Prop :=
  (x ⊆ x' ∧ x'.card = x.card + 1) ∨ (x' ⊆ x ∧ x.card = x'.card + 1)

/-- **Substitute-one neighbouring sets.** Two finite sets of records `x x' : Finset U` are
neighbours when they have the same number of records and exactly one record of `x` is not in
`x'`: `|x| = |x'|` and `|x \ x'| = 1`, so that `x'` is obtained from `x` by replacing one record
by a record not in `x`.

Source: [B. Balle, G. Barthe and M. Gaboardi, *Privacy Amplification by Subsampling: Tight
Analyses via Couplings and Divergences* (§4, p. 9)][balle2018subsampling], the substitute-one
relation `‖x - x'‖₁ = 2`, `|x| = |x'|`, there for multisets, of which sets are a special case. -/
def substituteOneAdj {U : Type*} [DecidableEq U] (x x' : Finset U) : Prop :=
  x.card = x'.card ∧ (x \ x').card = 1

/-- **Poisson subsampling.** Given a rate `q` and a mechanism `M`, sending each finite set of
records to a measure on `Ω`, the Poisson-subsampled mechanism sends a finite set `x` to the
mixture `∑_{y ⊆ x} q^{|y|} (1 - q)^{|x| - |y|} M(y)`. For `0 ≤ q ≤ 1` the weights are the
probabilities of the subsets `y` of `x` when each record of `x` is kept independently with
probability `q`, with `0^0 = 1`, so that for `q = 0` the only subset of positive weight is `∅`
and for `q = 1` it is `x`. Each weight is read in `[0, ∞]` through `ENNReal.ofReal`, which sends a
negative number to `0`.

Source: [B. Balle, G. Barthe and M. Gaboardi, *Privacy Amplification by Subsampling: Tight
Analyses via Couplings and Divergences* (§2, p. 4, and §4, p. 9)][balle2018subsampling], the
subsampled mechanism `M^S(x) = M(S(x))` with the Poisson subsampling distribution
`ω(y) = γ^{|y|} (1 - γ)^{|x| - |y|}`. -/
noncomputable def poissonSubsampled {U Ω : Type*} [MeasurableSpace Ω] (q : ℝ)
    (M : Finset U → Measure Ω) (x : Finset U) : Measure Ω :=
  ∑ y ∈ x.powerset, ENNReal.ofReal (q ^ y.card * (1 - q) ^ (x.card - y.card)) • M y

/-- **Sampling without replacement.** Given a sample size `m` and a mechanism `M`, sending each
finite set of records to a measure on `Ω`, the subsampled mechanism sends a finite set `x` to the
average `C(|x|, m)⁻¹ ∑_{y ⊆ x, |y| = m} M(y)` of `M` over the subsets of `x` of size `m`, the law
of `M` run on a uniformly random subset of `x` of size `m`. When `m > |x|` there is no such
subset and the value is the zero measure.

Source: [B. Balle, G. Barthe and M. Gaboardi, *Privacy Amplification by Subsampling: Tight
Analyses via Couplings and Divergences* (§2, p. 4, and §4, p. 9)][balle2018subsampling], the
subsampled mechanism `M^S(x) = M(S(x))` with the uniform distribution over the subsets of size
`m ≤ n` of a set of size `n`. -/
noncomputable def withoutReplacementSubsampled {U Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    (M : Finset U → Measure Ω) (x : Finset U) : Measure Ω :=
  ((x.card.choose m : ℝ≥0∞)⁻¹) • ∑ y ∈ x.powersetCard m, M y

/-- **Tight privacy amplification by subsampling.** Write `ε' = log (1 + q (e^ε - 1))`, where `ε`
and `q` are real numbers with `0 ≤ ε` and `0 ≤ q ≤ 1`, and let `δ ∈ [0, 1]`.
Mechanisms send finite sets of records from a universe `U` to probability measures on a
measurable space, and differential privacy is `DifferentiallyPrivate`: for neighbours `x, x'` and
every measurable event `S`, `M(x)(S) ≤ e^ε M(x')(S) + δ`. The statement has four parts.

1. Poisson subsampling. If `M` is `(ε, δ)`-differentially private for the remove/add-one relation
   (`addRemoveOneAdj`), then the Poisson-subsampled mechanism with rate `q`
   (`poissonSubsampled q M`) is `(ε', q δ)`-differentially private for the same relation.
2. Sampling without replacement. Let `m ≤ n` and `q = m / n` (so `q = 0` when `n = 0`, by the
   convention `0 / 0 = 0`). If `M` is `(ε, δ)`-differentially private for the substitute-one
   relation (`substituteOneAdj`) between sets of size `m`, then the mechanism that runs `M` on a
   uniformly random subset of size `m` (`withoutReplacementSubsampled m M`) is
   `(ε', q δ)`-differentially private for the substitute-one relation between sets of size `n`.
   The values of `M` on sets of other sizes play no role.
3. Tightness for Poisson subsampling. If `U` has at least two elements, some such `M` with output
   space `Bool` is `(ε, δ)`-differentially private for the remove/add-one relation while
   `poissonSubsampled q M` is not `(ε', δ')`-differentially private for any `δ' < q δ`.
4. Tightness for sampling without replacement. If `m ≤ n` and `U` has at least `n + 1` elements,
   some such `M` with output space `Bool` is `(ε, δ)`-differentially private for the
   substitute-one relation between sets of size `m`, while `withoutReplacementSubsampled m M` is
   not `(ε', δ')`-differentially private, for the substitute-one relation between sets of size
   `n`, for any `δ' < (m / n) δ`.

Degenerate cases: for `q = 0` the bound is `(0, 0)` (Poisson subsampling with rate `0` and sampling
without replacement with `m = 0` both run `M` on `∅`), and for `q = 1` it is `(ε, δ)` (rate `1`,
or `m = n ≥ 1`, runs `M` on the whole input). When `q δ = 0` the tightness parts state nothing
beyond the existence of such an `M`, as no `δ' < 0` exists.

Source: [B. Balle, G. Barthe and M. Gaboardi, *Privacy Amplification by Subsampling: Tight
Analyses via Couplings and Divergences* (§2, (1), p. 2; Theorem 8 and Theorem 9, p. 9; §5,
Lemma 12 and Theorem 13, p. 11)][balle2018subsampling]. Theorems 8 and 9 give parts 1 and 2 in
terms of privacy profiles, equivalent to the form above by Theorem 1 (p. 5). Theorem 13 gives
parts 3 and 4 with the randomized membership mechanism `M(y) = R_p(1[v ∈ y])`, where `R_p` keeps
a bit with probability `p = (e^ε + δ)/(e^ε + 1)`; Lemma 12 needs neighbours `x, x'` with `v ∈ x`
and `v ∉ x'`, which for sets of size `n ≥ 1` requires at least `n + 1` records. The source states
its results for output laws with densities with respect to a common base measure (§2, p. 2); the
source does not prove parts 1 and 2 for arbitrary probability measures, as stated here. -/
theorem_wanted privacy_amplification_by_subsampling :
    (∀ {U : Type u} {Ω : Type v} [MeasurableSpace Ω] (M : Finset U → Measure Ω),
      (∀ y, IsProbabilityMeasure (M y)) → ∀ (q ε : ℝ) (δ : ℝ≥0∞),
      0 ≤ q → q ≤ 1 → 0 ≤ ε → δ ≤ 1 →
      DifferentiallyPrivate addRemoveOneAdj M ε δ →
      DifferentiallyPrivate addRemoveOneAdj (poissonSubsampled q M)
        (Real.log (1 + q * (Real.exp ε - 1))) (ENNReal.ofReal q * δ)) ∧
    (∀ {U : Type u} {Ω : Type v} [DecidableEq U] [MeasurableSpace Ω] (M : Finset U → Measure Ω),
      (∀ y, IsProbabilityMeasure (M y)) → ∀ (n m : ℕ) (ε : ℝ) (δ : ℝ≥0∞),
      m ≤ n → 0 ≤ ε → δ ≤ 1 →
      DifferentiallyPrivate (fun y y' => substituteOneAdj y y' ∧ y.card = m) M ε δ →
      DifferentiallyPrivate (fun x x' => substituteOneAdj x x' ∧ x.card = n)
        (withoutReplacementSubsampled m M)
        (Real.log (1 + ((m : ℝ) / n) * (Real.exp ε - 1))) (ENNReal.ofReal ((m : ℝ) / n) * δ)) ∧
    (∀ (U : Type u) [Nontrivial U] (q ε : ℝ) (δ : ℝ≥0∞), 0 ≤ q → q ≤ 1 → 0 ≤ ε → δ ≤ 1 →
      ∃ M : Finset U → Measure Bool, (∀ y, IsProbabilityMeasure (M y)) ∧
        DifferentiallyPrivate addRemoveOneAdj M ε δ ∧
        ∀ δ' < ENNReal.ofReal q * δ, ¬ DifferentiallyPrivate addRemoveOneAdj
          (poissonSubsampled q M) (Real.log (1 + q * (Real.exp ε - 1))) δ') ∧
    (∀ (U : Type u) [DecidableEq U] (n m : ℕ) (ε : ℝ) (δ : ℝ≥0∞), m ≤ n → 0 ≤ ε → δ ≤ 1 →
      (∃ s : Finset U, s.card = n + 1) →
      ∃ M : Finset U → Measure Bool, (∀ y, IsProbabilityMeasure (M y)) ∧
        DifferentiallyPrivate (fun y y' => substituteOneAdj y y' ∧ y.card = m) M ε δ ∧
        ∀ δ' < ENNReal.ofReal ((m : ℝ) / n) * δ, ¬ DifferentiallyPrivate
          (fun x x' => substituteOneAdj x x' ∧ x.card = n) (withoutReplacementSubsampled m M)
          (Real.log (1 + ((m : ℝ) / n) * (Real.exp ε - 1))) δ')

end Cslib.Crypto.Privacy
