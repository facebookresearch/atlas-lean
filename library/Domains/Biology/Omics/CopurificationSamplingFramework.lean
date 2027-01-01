/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CopurificationSampling
public import MathlibExt.Probability.Distributions.PoissonGamma
import Mathlib.Probability.StrongLaw

/-!
# The sampling framework for spectral counts

This file states the whole sampling framework of Tucker, Loh and Berger for arbitrary random
binary matrices: from a matrix of spectral counts, independent matrices with independent Bernoulli
entries are drawn, a score of protein pairs is applied to each, and the scores are averaged. The
model, its product laws and the averaging of one score are those of
`Domains.Biology.Omics.CopurificationSampling`.

## Main statements

* `sampling_framework`: the retention probabilities, the law of each drawn matrix, the almost sure
  limit of the averaged score of every protein pair, and the Poisson score of Hart et al. in terms
  of the Poisson distribution function.

## References

* G. Tucker, P.-R. Loh and B. Berger, *A sampling framework for incorporating quantitative mass
  spectrometry data in protein interaction analysis*, BMC Bioinformatics 14 (2013), 299,
  “Sampling framework” and Discussion, <https://doi.org/10.1186/1471-2105-14-299>.
-/

public section

namespace Domains.Biology.Omics.CopurificationSampling

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped unitInterval Topology

/-- **Sampling ensembles of binary co-purification data from spectral counts.** Let `counts (i, j)`
be the number of spectra of prey protein `i` in purification experiment `j`, for finitely many
proteins and experiments, and let `0 < p < 1` be the probability that one spectrum is genuine. Put
`observationProb p n = 1 - (1 - p) ^ n`. Let `B 0, B 1, …` be independent random binary matrices,
each with independent entries, the entry at `(i, j)` being true with probability
`observationProb p (counts (i, j))`. Let `S a b` be any real-valued score of a binary matrix, for
every protein pair `(a, b)`.

1. `observationProb p n` is the probability that at least one of `n` independent spectra is
   genuine. It is `0` for `n = 0`, strictly increasing in `n`, and tends to `1` as `n → ∞`.
2. Each `B t` has the product law `matrixLaw p counts`.
3. For every pair `(a, b)`, the ensemble score `(∑ t < T, S a b (B t)) / T` of the first `T`
   matrices converges almost surely, as `T → ∞`, to the expected score of one matrix.
4. One score that can be used comes from the null model of Hart et al. If `a` and `b` co-purify in
   `x` experiments, `nA > 0` and `nB > 0` count the co-purifying pairs involving `a` and `b`, and
   `N > 0` counts all co-purifying pairs, the score `Hart.poissonScore x nA nB N` is defined and
   equals `-log (1 - F (x; lam))`, where `lam = (nA / N) * (nB / N) * N` and `F (x; lam)` is the
   Poisson distribution function of mean `lam` at `x`.

The Poisson tail in part 4 is taken as the definition of the score. That it approximates a
hypergeometric tail for large studies is not claimed.

Source: G. Tucker, P.-R. Loh and B. Berger, *A sampling framework for incorporating quantitative
mass spectrometry data in protein interaction analysis*, BMC Bioinformatics 14 (2013), 299,
“Sampling framework” and Discussion, <https://doi.org/10.1186/1471-2105-14-299>. -/
theorem sampling_framework {R E P Ω : Type*} [Fintype R] [Fintype E] [MeasurableSpace Ω]
    {μ : Measure Ω} {p : I} (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (counts : R × E → ℕ) (B : ℕ → Ω → BinaryMatrix R E)
    (hentry : ∀ t c, HasLaw (fun ω => B t ω c)
      (bernoulliMeasure true false (observationProb p (counts c))) μ)
    (hentries : ∀ t, iIndepFun (fun c ω => B t ω c) μ) (hdraws : iIndepFun B μ)
    (S : P → P → BinaryMatrix R E → ℝ) :
    ((∀ n, (observationProb p n : ℝ) = 1 - (1 - (p : ℝ)) ^ n ∧
        (randomSubsetLaw (fun _ : Fin n => p)).real {b | ∃ i, b i = true} =
          observationProb p n) ∧
      observationProb p 0 = 0 ∧ StrictMono (observationProb p) ∧
      Tendsto (fun n => (observationProb p n : ℝ)) atTop (𝓝 1)) ∧
    (∀ t, HasLaw (B t) (matrixLaw p counts) μ) ∧
    (∀ a b, ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, S a b (B t ω)) / T) atTop
      (𝓝 (∫ M, S a b M ∂matrixLaw p counts))) ∧
    ∀ x nA nB N : ℕ, 0 < nA → 0 < nB → 0 < N →
      Hart.poissonScore x nA nB N =
        some (-Real.log (1 - poissonCDF ((nA : ℝ) / N * (nB / N) * N) x)) := by
  have hlaw (t) : HasLaw (B t) (matrixLaw p counts) μ := (hentries t).hasLaw_pi (hentry t)
  refine ⟨⟨fun n => ⟨rfl, prob_any_genuine p n⟩, observationProb_zero p,
    observationProb_strictMono hp hp', tendsto_observationProb hp⟩, hlaw, fun a b => ?_, ?_⟩
  · have hs : Integrable (S a b) (matrixLaw p counts) := .of_finite
    have hm : Measurable (S a b) := .of_discrete
    have hi := hdraws.comp (fun _ => S a b) (fun _ => hm)
    have h := strong_law_ae_real (fun t ω => S a b (B t ω)) ((hlaw 0).integrable_comp hs)
      (fun _ _ hne => hi.indepFun hne) (fun t => ((hlaw t).identDistrib (hlaw 0)).comp hm)
    exact (hlaw 0).integral_comp hs.aestronglyMeasurable ▸ h
  · intro x nA nB N hA hB hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [Hart.poissonScore, ite_eq_right (by simp [hA.ne', hB.ne', hN.ne']),
      poissonMeasure_real_Iic]
    congr 4
    push_cast
    field_simp

end Domains.Biology.Omics.CopurificationSampling
