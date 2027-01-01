/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bayesian.BetaBinomial
import MathlibExt.Probability.Distributions.BetaMoments

/-!
# Allele-frequency estimate for COIL

COIL infers the complexity of infection of a malaria sample from a barcode of biallelic assays.
When the allele frequencies are unknown, it estimates them from the samples with no polymorphic
call, under a uniform prior.

## Main results

* `posteriorMean_alleleFrequency_of_presumedSingle`: the estimate at an assay with `n` calls, `k`
  of them alternate, among those samples is `(k + 1) / (n + 2)`.

## References

* K. Galinsky, C. Valim, A. Salmier et al., *COIL: a methodology for evaluating malarial complexity
  of infection using likelihood from single nucleotide polymorphism data*, Malaria Journal 14
  (2015), 4, https://doi.org/10.1186/1475-2875-14-4 (Methods).
-/

namespace Domains.Biology.Epidemiology.CoilAlleleFrequency

open Cslib.MachineLearning.Bayesian MeasureTheory ProbabilityTheory

/-- **Beta(1,1) allele-frequency estimate for COIL.** Finitely many samples are typed at the
biallelic assays $1, \dots, A$. Each result is either missing or one of three calls: reference,
alternate or polymorphic. A presumed single infection is a sample with no polymorphic call at any
assay. At assay $i$, let $n_i$ be the number of presumed single infections with a call, and $k_i$
the number of those that carry the alternate allele. The alternate-allele frequency $p_i$ has a
$\operatorname{Beta}(1, 1)$ prior and, given $p_i$, the number of alternate calls among the $n_i$
calls is binomial with parameters $n_i$ and $p_i$. Then the posterior mean of $p_i$ after $k_i$
alternate calls is $\hat p_i = (k_i + 1)/(n_i + 2)$. With no such call it is $1/2$.

In Lean, `call s i` is `none` for a missing call and `some 0`, `some 1`, `some 2` for a reference,
alternate and polymorphic call.

Source: K. Galinsky, C. Valim, A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust,
M. L. Baniecki, D. Ndiaye, R. F. Daniels, D. L. Hartl, et al., *COIL: a methodology for evaluating
malarial complexity of infection using likelihood from single nucleotide polymorphism data*,
Malaria Journal 14 (2015), 4, https://doi.org/10.1186/1475-2875-14-4 (Methods, minor allele
frequencies estimated from singleton infections with a Beta(1,1) prior). -/
public theorem posteriorMean_alleleFrequency_of_presumedSingle {S : Type*} [Fintype S] {A : ℕ}
    (call : S → Fin A → Option (Fin 3)) (i : Fin A) :
    haveI := isProbabilityMeasureBeta one_pos one_pos
    let single : Finset S := {s | ∀ j, call s j ≠ some 2}
    let n : ℕ := {s ∈ single | call s i ≠ none}.card
    let k : ℕ := {s ∈ single | call s i = some 1}.card
    ∫ p, p ∂((binomialKernel n)†(betaMeasure 1 1)) k = ((k : ℝ) + 1) / (n + 2) := by
  intro single n k
  have := isProbabilityMeasureBeta one_pos one_pos
  have hk : k ≤ n := Finset.card_le_card fun s hs => by
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, by simp [hs.2]⟩
  rw [posterior_binomialKernel_betaMeasure one_pos one_pos hk,
    integral_id_betaMeasure (by positivity) (by positivity), Nat.cast_sub hk]
  congr 1 <;> ring

end Domains.Biology.Epidemiology.CoilAlleleFrequency
