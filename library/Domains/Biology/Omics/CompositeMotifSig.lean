/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Distributions.PoissonGamma
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.Independence.SumTail

/-!
# Sig score of a composite motif

In a set `S` of regulatory sequences, a non-degenerate motif `m` (an exact word) occurs `X_m`
times, and the genomic background models `X_m` as a Poisson random variable whose mean `λ_m` is
the expected count. A degenerate, or composite, motif is a finite set `M = {m₁, …, mₙ}` of words,
its instantiations, with count `X_M = ∑ᵢ X_{mᵢ}`. If `kᵢ` occurrences of `mᵢ` are observed and
`k = ∑ᵢ kᵢ`, the significance of `M` is `Pr{M | S} = Pr{X_M ≥ k}` and its Sig score is
`Sig(M) = -log Pr{M | S}`.

For independent instantiation counts, the event that every `X_{mᵢ}` reaches `kᵢ` lies in
`{X_M ≥ k}` and has probability `∏ᵢ Pr{X_{mᵢ} ≥ kᵢ}`
(`ProbabilityTheory.iIndepFun.prod_measure_ge_le_measure_sum_ge`), so
`Sig(M) ≤ ∑ᵢ Sig(mᵢ)`; averaging, a composite motif with `Sig(M) = σ` has an instantiation
with `Sig(mᵢ) ≥ σ / n`. For independent Poisson counts the composite count is Poisson with mean
`∑ᵢ λ_{mᵢ}` (`ProbabilityTheory.iIndepFun.hasLaw_sum_poissonMeasure`), so `Sig(M)` is computed
from the Poisson distribution function `F` (`ProbabilityTheory.poissonCDF`):
`Sig(M) = -log (1 - F_{k-1}(∑ᵢ λ_{mᵢ}))` for `k ≥ 1`.

## Main definitions and results

* `sigScore`: the Sig score `-log P(∑_{i ∈ M} X i ≥ ∑_{i ∈ M} k i)` of a finite set `M` of words.
* `sigScore_le_sum_sigScore`, `exists_div_card_le_sigScore`: the bound and the averaging step,
  for independent counts whose single-word tail probabilities are positive (any laws).
* `sigScore_eq_neg_log_one_sub_poissonCDF`: the Sig score of a composite motif with independent
  Poisson instantiation counts, through the Poisson distribution function.
* `sigScore_le_sum_sigScore_and_exists_ge`: the bound and the averaging step for independent
  Poisson counts with positive means.

## Conventions

Probabilities are real numbers (`MeasureTheory.Measure.real`). A probability `0` has Sig score
`+∞`, which a real-valued `-log` cannot express (`Real.log 0 = 0`), so the bounds assume that
every instantiation's tail probability is positive, as it is for Poisson counts with positive
means. The motif means are the `ℝ≥0` rates `r i` of Mathlib's `poissonMeasure`. The source also
applies a Bonferroni correction for the number of motifs tested, `-log (Pr{M | S} · f(M))`, and
notes that the bound need not hold for the corrected score; the results here concern the
uncorrected score.

## References

* J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, *Bounded search for de novo
  identification of degenerate cis-regulatory elements*, BMC Bioinformatics 7 (2006), 254,
  Observation 1, Eqs. (1)–(6), Lemma 1, Corollary 1, Lemma 2 and Theorem 1,
  <https://doi.org/10.1186/1471-2105-7-254>.
-/

@[expose] public section

namespace Domains.Biology.Omics.CompositeMotifSig

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Sig score of a composite motif.** Let `P` be a measure on `Ω`, let `X i : Ω → ℕ` be the
occurrence count of the word `i`, and let `k i` be the observed count of `i`. A composite motif
is a finite set `M` of words, its instantiations, with count `X_M = ∑_{i ∈ M} X i`. With
`k = ∑_{i ∈ M} k i`, the Sig score of `M` is `Sig(M) = -log P(X_M ≥ k)`, where `P(·)` is the
real value of the measure (`Measure.real`) and `log` is the real logarithm, with Lean's convention
`log 0 = 0`, so the score is `0` when `P(X_M ≥ k) = 0` (where mathematically `-log 0 = +∞`). A
single word `m` is scored as the one-word motif `{m}`.

Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de
novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7 (2006), 254,
Eqs. (1) and (4), with the composite count of Eq. (3). -/
noncomputable def sigScore (P : Measure Ω) (X : ι → Ω → ℕ) (k : ι → ℕ) (M : Finset ι) : ℝ :=
  -Real.log (P.real {ω | ∑ i ∈ M, k i ≤ ∑ i ∈ M, X i ω})

-- The one-word motif `{m}` has Sig score `-log P(X m ≥ k m)`.
theorem sigScore_singleton (P : Measure Ω) (X : ι → Ω → ℕ) (k : ι → ℕ) (m : ι) :
    sigScore P X k {m} = -Real.log (P.real {ω | k m ≤ X m ω}) := by
  simp only [sigScore, sum_singleton]

-- The bound `Sig(M) ≤ ∑_{i ∈ M} Sig({i})` (Lemma 2 of Carlson et al.) for independent
-- instantiation counts whose tail probabilities `P(X i ≥ k i)` are positive, whatever their laws.
theorem sigScore_le_sum_sigScore {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℕ}
    {k : ι → ℕ} {M : Finset ι} (hind : iIndepFun (fun i : M ↦ X i) P)
    (hpos : ∀ i ∈ M, 0 < P.real {ω | k i ≤ X i ω}) :
    sigScore P X k M ≤ ∑ i ∈ M, sigScore P X k {i} := by
  have hprod : ∏ i ∈ M, P.real {ω | k i ≤ X i ω} ≤
      P.real {ω | ∑ i ∈ M, k i ≤ ∑ i ∈ M, X i ω} := by
    have hX : ∀ ω, ∑ i : M, X i ω = ∑ i ∈ M, X i ω := fun ω ↦ sum_coe_sort M fun i ↦ X i ω
    have h := hind.prod_measureReal_ge_le_measureReal_sum_ge univ fun i ↦ k i
    simpa only [prod_coe_sort M fun i ↦ P.real {ω | k i ≤ X i ω}, sum_coe_sort M k, hX] using h
  calc sigScore P X k M = -Real.log (P.real {ω | ∑ i ∈ M, k i ≤ ∑ i ∈ M, X i ω}) := rfl
    _ ≤ -Real.log (∏ i ∈ M, P.real {ω | k i ≤ X i ω}) :=
        neg_le_neg (Real.log_le_log (prod_pos hpos) hprod)
    _ = ∑ i ∈ M, sigScore P X k {i} := by
        rw [Real.log_prod fun i hi ↦ (hpos i hi).ne', ← sum_neg_distrib]
        simp only [sigScore_singleton]

-- The averaging step (Theorem 1 of Carlson et al.): if `Sig(M) ≤ ∑_{i ∈ M} Sig({i})` and `M` is
-- nonempty, some instantiation `i ∈ M` has `Sig(M) / #M ≤ Sig({i})`.
theorem exists_div_card_le_sigScore {P : Measure Ω} {X : ι → Ω → ℕ} {k : ι → ℕ} {M : Finset ι}
    (hM : M.Nonempty) (hle : sigScore P X k M ≤ ∑ i ∈ M, sigScore P X k {i}) :
    ∃ i ∈ M, sigScore P X k M / #M ≤ sigScore P X k {i} := by
  refine exists_le_of_sum_le hM ?_
  rwa [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hM.card_pos.ne')]

/-- **Sig score of a composite motif with independent Poisson counts.** Let `P` be a probability
measure, and let `M` be a composite motif whose instantiation counts `X i`, `i ∈ M`, are
independent Poisson random variables with means `r i`, with observed counts `k i` and
`k = ∑_{i ∈ M} k i ≥ 1`. Then the Sig score (`sigScore`) of `M` is
`Sig(M) = -log (1 - F_{k-1}(∑_{i ∈ M} r i))`, where
`F_j(x) = ∑_{l ≤ j} e^{-x} x^l / l!` is the Poisson distribution function (`poissonCDF`).

Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de
novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7 (2006), 254,
Observation 1 and Eqs. (2)–(4), with the Poisson tail of Eq. (2) summed to infinity, as the
source does; the form `1 - F_{k-1}` rewrites that tail. -/
theorem sigScore_eq_neg_log_one_sub_poissonCDF {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℕ} {r : ι → ℝ≥0} {k : ι → ℕ} {M : Finset ι}
    (hind : iIndepFun (fun i : M ↦ X i) P)
    (hlaw : ∀ i ∈ M, HasLaw (X i) (poissonMeasure (r i)) P) (hk : 0 < ∑ i ∈ M, k i) :
    sigScore P X k M = -Real.log (1 - poissonCDF (∑ i ∈ M, (r i : ℝ)) (∑ i ∈ M, k i - 1)) := by
  -- The composite count is Poisson with mean `∑_{i ∈ M} r i`.
  have hsum : HasLaw (fun ω ↦ ∑ i ∈ M, X i ω) (poissonMeasure (∑ i ∈ M, r i)) P := by
    have h := hind.hasLaw_sum_poissonMeasure (r := fun i : M ↦ r i) (fun i ↦ hlaw i i.2) univ
    rw [sum_coe_sort M r] at h
    convert h using 1
    ext ω
    rw [Finset.sum_apply]
    exact (sum_coe_sort M fun i ↦ X i ω).symm
  have htail : P.real {ω | ∑ i ∈ M, k i ≤ ∑ i ∈ M, X i ω} =
      (poissonMeasure (∑ i ∈ M, r i)).real (Set.Ici (∑ i ∈ M, k i)) :=
    hsum.measureReal_eq (p := fun x ↦ ∑ i ∈ M, k i ≤ x) measurableSet_Ici
  rw [sigScore, htail, ← Nat.sub_add_cancel hk, poissonMeasure_real_Ici_succ, NNReal.coe_sum,
    Nat.sub_add_cancel hk]

/-- **Subadditivity of the Sig score of a composite motif.** Let `P` be a probability measure,
and let `M` be a composite motif whose instantiation counts `X i`, `i ∈ M`, are independent
Poisson random variables with positive means `r i`, with observed counts `k i`. Then the Sig
score (`sigScore`) satisfies `Sig(M) ≤ ∑_{i ∈ M} Sig({i})`, where
`Sig({i}) = -log P(X i ≥ k i)` is the Sig score of the instantiation `i` alone. Consequently, if
`M` is nonempty, with `n = #M` instantiations, some instantiation `i ∈ M` has
`Sig({i}) ≥ Sig(M) / n`: if `Sig(M) = σ`, then `Sig({i}) ≥ σ / n`.

Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de
novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7 (2006), 254,
Lemma 2 (Eq. (5)) and Theorem 1. -/
theorem sigScore_le_sum_sigScore_and_exists_ge {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℕ} {r : ι → ℝ≥0} {k : ι → ℕ} {M : Finset ι}
    (hind : iIndepFun (fun i : M ↦ X i) P)
    (hlaw : ∀ i ∈ M, HasLaw (X i) (poissonMeasure (r i)) P) (hr : ∀ i ∈ M, 0 < r i) :
    sigScore P X k M ≤ ∑ i ∈ M, sigScore P X k {i} ∧
      (M.Nonempty → ∃ i ∈ M, sigScore P X k M / #M ≤ sigScore P X k {i}) := by
  -- A Poisson count with a positive mean reaches every threshold with positive probability.
  have hpos : ∀ i ∈ M, 0 < P.real {ω | k i ≤ X i ω} := by
    intro i hi
    have h : P.real {ω | k i ≤ X i ω} = (poissonMeasure (r i)).real (Set.Ici (k i)) :=
      (hlaw i hi).measureReal_eq (p := fun x ↦ k i ≤ x) measurableSet_Ici
    rw [h]
    exact (poissonMeasure_real_singleton_pos (k i) (hr i hi)).trans_le
      (measureReal_mono (Set.singleton_subset_iff.2 Set.self_mem_Ici))
  have hle := sigScore_le_sum_sigScore hind hpos
  exact ⟨hle, fun hM ↦ exists_div_card_le_sigScore hM hle⟩

end Domains.Biology.Omics.CompositeMotifSig
