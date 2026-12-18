/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Statistical indistinguishability of distribution ensembles

The ensembles are natural-number-indexed probability mass functions on `List Bool`. A single
negligible error bound works for every index and every set of strings, using the outer measure
of each PMF. No measurable-space structure is needed for this definition. In a measurable space
with measurable singletons, applying the bound to an event and its complement gives a bound on
the total variation distance between the induced probability measures.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  §3.11, Definitions 3.5–3.6 and Theorem 3.10 (https://toc.cryptobook.us/book.pdf).
  We use the event supremum in place of the finite maximum and allow arbitrary support on bit
  strings.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open MeasureTheory MathlibExt.Probability.TotalVariationDistance
open Cslib.Complexity.Classes (Negligible)

/-- **Statistical indistinguishability of distribution ensembles.** Two families $X$ and $Y$ of
probability mass functions on finite bit strings are statistically indistinguishable if there
is one real negligible advantage $\varepsilon$ such that $X_n(E) \le Y_n(E) + \varepsilon(n)$
for every $n \in \mathbb{N}$ and every set $E$ of bit strings. The mass of a set is that given by
the PMF's outer measure. There is no restriction on support sizes or string lengths.

This is the event-bound form of Dan Boneh and Victor Shoup, *A Graduate Course in Applied
Cryptography*, v0.6, §3.11, Definition 3.6 and Theorem 3.10, without the finite sample-space
restriction.

Also credited: O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001 (not read; unverified). -/
def StatisticallyIndistinguishable (X Y : ℕ → PMF (List Bool)) : Prop :=
  ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧
    ∀ n (E : Set (List Bool)),
      ((X n).toOuterMeasure E).toReal ≤ ((Y n).toOuterMeasure E).toReal + ε n

/-- **Rational error bounds for statistical indistinguishability.** For ensembles of PMFs on
bit strings, the single negligible error bound on $X_n(E)-Y_n(E)$ for all indices $n$ and all
sets $E$ can equivalently be chosen to be rational-valued. -/
theorem statisticallyIndistinguishable_iff_exists_rat_bound {X Y : ℕ → PMF (List Bool)} :
    StatisticallyIndistinguishable X Y ↔
      ∃ e : ℕ → ℚ, Negligible e ∧
        ∀ n (E : Set (List Bool)),
          ((X n).toOuterMeasure E).toReal ≤ ((Y n).toOuterMeasure E).toReal + (e n : ℝ) := by
  constructor
  · rintro ⟨ε, ⟨e, he, hle⟩, hE⟩
    exact ⟨e, he, fun n E => (hE n E).trans (add_le_add_right (hle n) _)⟩
  · rintro ⟨e, he, hE⟩
    exact ⟨fun n => (e n : ℝ), negligibleAdv_ratCast_iff.mpr he, hE⟩

/-- **Statistical indistinguishability and total variation.** Equip the bit strings with a
measurable space in which singletons are measurable. Two natural-number-indexed ensembles of
PMFs are statistically indistinguishable exactly when $n \mapsto d_{TV}(X_n,Y_n)$ is a negligible
advantage, where $d_{TV}$ is the total variation distance of the induced probability measures.
This is the ensemble form of Dan Boneh and Victor Shoup, *A Graduate Course in Applied
Cryptography*, v0.6, §3.11, Definition 3.6 and Theorem 3.10, without assuming a finite sample
space. -/
theorem statisticallyIndistinguishable_iff_negligibleAdv_totalVariationDist
    {m : MeasurableSpace (List Bool)} [@MeasurableSingletonClass (List Bool) m]
    {X Y : ℕ → PMF (List Bool)} :
    letI : MeasurableSpace (List Bool) := m
    StatisticallyIndistinguishable X Y ↔
      NegligibleAdv (fun n => totalVariationDist (X n).toMeasure (Y n).toMeasure) := by
  let : MeasurableSpace (List Bool) := m
  constructor
  · rintro ⟨ε, hε, hE⟩
    refine hε.mono fun n => ciSup_le fun E => ?_
    change |(X n).toMeasure.real E.1 - (Y n).toMeasure.real E.1| ≤ ε n
    have hb := hE n E.1
    have hc := hE n E.1ᶜ
    simp only [← PMF.toMeasure_apply_eq_toOuterMeasure] at hb hc
    change (X n).toMeasure.real E.1 ≤ (Y n).toMeasure.real E.1 + ε n at hb
    change (X n).toMeasure.real E.1ᶜ ≤ (Y n).toMeasure.real E.1ᶜ + ε n at hc
    rw [probReal_compl_eq_one_sub E.2, probReal_compl_eq_one_sub E.2] at hc
    exact abs_sub_le_iff.mpr ⟨by linarith only [hb], by linarith only [hc]⟩
  · intro h
    refine ⟨_, h, fun n E => ?_⟩
    have hE := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
      (μ := (X n).toMeasure) (ν := (Y n).toMeasure) (B := E) (Set.to_countable E).measurableSet
    simp only [← PMF.toMeasure_apply_eq_toOuterMeasure]
    change (X n).toMeasure.real E ≤ (Y n).toMeasure.real E + _
    linarith only [(le_abs_self _).trans hE]

end Cslib.Crypto.Framework
