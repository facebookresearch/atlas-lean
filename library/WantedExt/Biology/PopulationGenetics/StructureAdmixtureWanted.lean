/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.PopulationStructure.AdmixtureEM
public import Domains.Biology.PopulationGenetics.StructureNoAdmixture

/-!
# STRUCTURE with admixture

The admixture model of STRUCTURE (Pritchard, Stephens and Donnelly 2000) reuses the frequency
vectors, ordered diploid observations, allele laws and Dirichlet frequency prior of
`Domains.Biology.PopulationGenetics.StructureNoAdmixture`. Each individual `i` carries an
ancestry vector in the simplex (`Ancestries`, `IsAncestry`), and each allele copy `(i, l, a)`,
with `a : Fin 2` indexing the two copies of the ordered genotype (`alleleCopy`), has its own
population of origin (`Origins`). Given the ancestry vectors the origins are independent
(`originLaw`, with point masses `originProbability`); given the origins and the frequencies the
allele copies are independent (`admixtureObservationLaw`, `admixtureLikelihood`). The ancestry
vectors have independent symmetric Dirichlet priors (`ancestryPrior`), and `latentPrior` is the
joint law of origins, frequencies and ancestry vectors, written as a density against counting
measure times the product prior. `admixtureModelLaw` adds the observations and
`admixturePosterior` is Bayes' posterior.

The Gibbs updates are the Dirichlet laws `admixtureFrequencyDraw` and `ancestryDraw`, whose
parameters add the counts `originCount` and `ancestryCount`, and the independent per-copy origin
laws `originDraw`, proportional to `copyOriginWeight`.

## Main results

* `structure_admixture_gibbs` (wanted) states the model's marginals, the summed-out likelihood
  and its identification with the admixture log-likelihood for biallelic loci, that
  `admixturePosterior` is the conditional law given the observations, and the three full
  conditionals.

## References

* J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure using
  multilocus genotype data", Genetics 155 (2000), 945–959,
  https://doi.org/10.1093/genetics/155.2.945.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.StructureAdmixtureWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.StructureNoAdmixtureWanted
  (Frequencies Observations IsSimplex alleleLaw frequencyPrior)
open Cslib.Bioinformatics.PopulationStructure.AdmixtureEM (Params admixtureLogLik)
open scoped ENNReal

/-- Ancestry vectors: `q i k` is the proportion `q_k⁽ⁱ⁾` of individual `i`'s genome that
originated in population `k`, populations numbered from `0`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, p. 948 (the admixture proportions `q⁽ⁱ⁾`). -/
abbrev Ancestries (N K : ℕ) := Fin N → Fin (K + 1) → ℝ

/-- Populations of origin of the allele copies: `z (i, l, a)` is the population of origin
`z_l^{(i,a)}` of copy `a` of individual `i`'s genotype at locus `l`, copies numbered `0` and `1`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, p. 948 (the origins `z_l^{(i,a)}`). -/
abbrev Origins (N K L : ℕ) := Fin N × Fin L × Fin 2 → Fin (K + 1)

/-- Each ancestry vector belongs to the closed simplex: its entries are nonnegative and sum
to `1`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (7). -/
def IsAncestry {N K : ℕ} (q : Ancestries N K) : Prop :=
  (∀ i k, 0 ≤ q i k) ∧ (∀ i, ∑ k, q i k = 1)

/-- Copy `a` of the ordered genotype of individual `i` at locus `l`: the first entry of the pair
for `a = 0` and the second for `a = 1`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, p. 947 (the genotype `(x_l^{(i,1)}, x_l^{(i,2)})`). -/
def alleleCopy {N L : ℕ} {J : Fin L → ℕ} (x : Observations N L J) (i : Fin N) (l : Fin L)
    (a : Fin 2) : Fin (J l + 1) :=
  if a = 0 then (x (i, l)).1 else (x (i, l)).2

/-- The probability `∏_{i,l,a} q⁽ⁱ⁾_{z(i,l,a)}` of the origins `z` given the ancestry vectors
`q`, with negative entries of `q` read as `0`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (6). -/
noncomputable def originProbability {N K L : ℕ} (z : Origins N K L) (q : Ancestries N K) :
    ℝ≥0∞ :=
  ∏ t, ENNReal.ofReal (q t.1 (z t))

/-- Given ancestry vectors `q` in the simplex, the origins are independent and the origin of copy
`(i, l, a)` is `k` with probability `q_k⁽ⁱ⁾`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (6). -/
noncomputable def originLaw {N K L : ℕ} (q : Ancestries N K) (hq : IsAncestry q) :
    Measure (Origins N K L) :=
  Measure.pi fun t : Fin N × Fin L × Fin 2 => (alleleLaw (q t.1) (hq.1 t.1) (hq.2 t.1)).toMeasure

/-- Given the origins `z` and frequencies `p` in the simplex, the allele copies are independent
and copy `(i, l, a)` is allele `j` with probability `p_{z(i,l,a) l j}`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (5). -/
noncomputable def admixtureObservationLaw {N K L : ℕ} {J : Fin L → ℕ} (z : Origins N K L)
    (p : Frequencies K L J) (hp : IsSimplex p) : Measure (Observations N L J) :=
  Measure.pi fun t : Fin N × Fin L =>
    (alleleLaw (p (z (t.1, t.2, 0), t.2)) (hp.1 _) (hp.2 _)).toMeasure.prod
      (alleleLaw (p (z (t.1, t.2, 1), t.2)) (hp.1 _) (hp.2 _)).toMeasure

/-- The probability `∏_{i,l,a} p_{z(i,l,a) l x(i,l,a)}` of the observations `x` given the
origins `z` and the frequencies `p`, with negative entries of `p` read as `0`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (5). -/
noncomputable def admixtureLikelihood {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J)
    (z : Origins N K L) (p : Frequencies K L J) : ℝ≥0∞ :=
  ∏ t : Fin N × Fin L × Fin 2, ENNReal.ofReal (p (z t, t.2.1) (alleleCopy x t.1 t.2.1 t.2.2))

/-- Independent symmetric Dirichlet priors `D(α, …, α)` on the ancestry vectors.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (7). -/
noncomputable def ancestryPrior (N K : ℕ) (α : ℝ) : Measure (Ancestries N K) :=
  Measure.pi fun _ : Fin N => dirichletMeasure fun _ : Fin (K + 1) => α

/-- The joint law of origins, frequencies and ancestry vectors: frequencies and ancestry vectors
are independent with their Dirichlet priors `D(λ_l)` and `D(α, …, α)`, and given them the origins
have probability `originProbability`. It is written as a density against counting measure on
the origins times the product prior.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eqs. (4), (6) and (7). -/
noncomputable def latentPrior (N K L : ℕ) (J : Fin L → ℕ)
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (α : ℝ) :
    Measure (Origins N K L × Frequencies K L J × Ancestries N K) :=
  ((Measure.count : Measure (Origins N K L)).prod
    ((frequencyPrior (K := K) lam).prod (ancestryPrior N K α))).withDensity
      fun s => originProbability s.1 s.2.2

/-- The joint law of origins, frequencies, ancestry vectors and observations: the latent state
`s = (z, p, q)` follows `latentPrior`, and given it the observation `x` has probability
`admixtureLikelihood x z p`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eqs. (4)–(7). -/
noncomputable def admixtureModelLaw {N K L : ℕ} {J : Fin L → ℕ}
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (α : ℝ) :
    Measure ((Origins N K L × Frequencies K L J × Ancestries N K) × Observations N L J) :=
  Measure.sum fun x : Observations N L J =>
    ((latentPrior N K L J lam α).withDensity fun s => admixtureLikelihood x s.1 s.2.1).map
      fun s => (s, x)

/-- Bayes' posterior `Pr(Z, P, Q | X = x)`: `latentPrior` weighted by `admixtureLikelihood x`
and normalized by its total mass, the evidence.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, p. 948 (the posterior that Algorithm 2 samples). -/
noncomputable def admixturePosterior {N K L : ℕ} {J : Fin L → ℕ}
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (α : ℝ) (x : Observations N L J) :
    Measure (Origins N K L × Frequencies K L J × Ancestries N K) :=
  cond ((latentPrior N K L J lam α).withDensity fun s => admixtureLikelihood x s.1 s.2.1)
    Set.univ

/-- `n_{klj}`: the number of allele copies `(i, a)` at locus `l` that originated in population
`k` and carry allele `j`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (A9). -/
def originCount {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J) (z : Origins N K L)
    (k : Fin (K + 1)) (l : Fin L) (j : Fin (J l + 1)) : ℕ :=
  (Finset.univ.filter fun t : Fin N × Fin 2 =>
    z (t.1, l, t.2) = k ∧ alleleCopy x t.1 l t.2 = j).card

/-- `m_k⁽ⁱ⁾`: the number of allele copies `(l, a)` of individual `i` that originated in
population `k`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (A11). -/
def ancestryCount {N K L : ℕ} (z : Origins N K L) (i : Fin N) (k : Fin (K + 1)) : ℕ :=
  (Finset.univ.filter fun t : Fin L × Fin 2 => z (i, t.1, t.2) = k).card

/-- Independently for each population `k` and locus `l`, the Dirichlet law with parameters
`λ_{lj} + n_{klj}`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (A6) with the counts of Eq. (A9). -/
noncomputable def admixtureFrequencyDraw {N K L : ℕ} {J : Fin L → ℕ}
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (x : Observations N L J) (z : Origins N K L) :
    Measure (Frequencies K L J) :=
  Measure.pi fun t : Fin (K + 1) × Fin L =>
    dirichletMeasure fun j => lam t.2 j + originCount x z t.1 t.2 j

/-- Independently for each individual `i`, the Dirichlet law with parameters `α + m_k⁽ⁱ⁾`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (A10). -/
noncomputable def ancestryDraw {N K L : ℕ} (α : ℝ) (z : Origins N K L) :
    Measure (Ancestries N K) :=
  Measure.pi fun i : Fin N => dirichletMeasure fun k => α + ancestryCount z i k

/-- The unnormalized weight `q_k⁽ⁱ⁾ p_{k l x(i,l,a)}` of population `k` as the origin of copy
`(i, l, a)`, with negative entries read as `0`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (A12) (its numerator). -/
noncomputable def copyOriginWeight {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J)
    (p : Frequencies K L J) (q : Ancestries N K) (t : Fin N × Fin L × Fin 2) (k : Fin (K + 1)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (q t.1 k) * ENNReal.ofReal (p (k, t.2.1) (alleleCopy x t.1 t.2.1 t.2.2))

/-- The law of the origin of one allele copy that gives population `k` its weight
`copyOriginWeight` divided by the total weight. At zero total weight it is the uniform law, so
that it is a probability measure even away from the posterior's support.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Eq. (A12); the uniform law at zero total weight is
introduced here. -/
noncomputable def copyOriginDraw {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J)
    (p : Frequencies K L J) (q : Ancestries N K) (t : Fin N × Fin L × Fin 2) :
    Measure (Fin (K + 1)) := by
  classical
  exact if (∑ k, copyOriginWeight x p q t k) = 0 then
    (PMF.uniformFintype (Fin (K + 1))).toMeasure
  else Measure.sum fun k : Fin (K + 1) =>
    (copyOriginWeight x p q t k / ∑ k', copyOriginWeight x p q t k') • Measure.dirac k

/-- The origin block draw: the origins of all allele copies are independent, each with law
`copyOriginDraw`.

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure
using multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945, Algorithm A3, step 2, and Eq. (A12). -/
noncomputable def originDraw {N K L : ℕ} {J : Fin L → ℕ} (x : Observations N L J)
    (p : Frequencies K L J) (q : Ancestries N K) : Measure (Origins N K L) :=
  Measure.pi fun t => copyOriginDraw x p q t

/-- **STRUCTURE's admixture model and the full conditionals of its Gibbs sampler.** There are
`N` diploid individuals and `L` unlinked loci, `K + 1` populations numbered `0, …, K`, and
`J l + 1` alleles at locus `l` numbered `0, …, J_l`; `N` and `L` may be zero. Observations are
ordered pairs of allele copies, copy `a ∈ {0, 1}` of individual `i` at locus `l` being
`x(i, l, a)`. The frequency vectors `p_{kl}` have independent `D(λ_l)` priors with positive
parameters, the ancestry vectors `q⁽ⁱ⁾` independent `D(α, …, α)` priors with `α > 0` held fixed,
and the two blocks are independent.

Model. Given `q`, the origins of all allele copies are independent with
`Pr(z(i, l, a) = k) = q_k⁽ⁱ⁾`; given the origins `z` and the frequencies `p`, the allele copies
are independent with `Pr(x(i, l, a) = j) = p_{z(i,l,a) l j}`. The joint prior of `(Z, P, Q)` is
a probability measure whose `(P, Q)` marginal is the product prior and which is carried by
frequencies and ancestry vectors in the simplex. Summing out the origins, the probability of the
observations given `(P, Q)` is `∏_{i,l,a} ∑_k q_k⁽ⁱ⁾ p_{k l x(i,l,a)}`. For biallelic loci
(`J_l = 1`), with allele `0` the reference allele of frequency `F_{kl} = p_{kl0}` and `g_{il}`
the number of reference copies of individual `i` at locus `l`, this probability is `exp ℓ(Q, F)`
for the admixture log-likelihood
`ℓ(Q, F) = ∑_{i,l} (g_{il} log (QF)_{il} + (2 - g_{il}) log (1 - (QF)_{il}))`, for every
ancestry matrix with positive entries and every frequency matrix with entries in `(0, 1)`. The
joint law with the observations is a probability measure, the posterior is a probability
measure, and the posterior is the conditional law of `(Z, P, Q)` given the observations.

Full conditionals. (1)–(2) Every origin configuration `z` has positive posterior probability,
and given `X` and `Z = z` the frequencies and the ancestry vectors are independent, the
frequencies with independent laws `D(λ_{l0} + n_{kl0}, …, λ_{lJ_l} + n_{klJ_l})` over `(k, l)`
and the ancestry vectors with independent laws `D(α + m_0⁽ⁱ⁾, …, α + m_K⁽ⁱ⁾)` over `i`, where
`n_{klj}` counts the copies at locus `l` from population `k` carrying allele `j` and `m_k⁽ⁱ⁾`
the copies of individual `i` from population `k`. (3) Given `(X, P, Q)` the origins are
independent with `Pr(z(i, l, a) = k) = q_k⁽ⁱ⁾ p_{k l x(i,l,a)} / ∑_k' q_k'⁽ⁱ⁾ p_{k' l x(i,l,a)}`:
the posterior disintegrates over its `(P, Q)` marginal into `originDraw`, whose normalizers are
positive almost surely, and `originDraw` has these one-copy marginals wherever the normalizer is
nonzero (it uses an arbitrary uniform extension at zero total weight).

Source: J. K. Pritchard, M. Stephens and P. Donnelly, "Inference of population structure using
multilocus genotype data", Genetics 155 (2000), 945–959,
https://doi.org/10.1093/genetics/155.2.945: the model is Eq. (4) (p. 947) and Eqs. (5)–(7)
(p. 948), and the full conditionals are Eqs. (A6) and (A9)–(A12) of the Appendix ("Details of
the MCMC algorithms", Algorithm A3, p. 958), used in steps 1–2 of Algorithm 2 (p. 948). The
source also puts a uniform prior on `α` and updates it by a Metropolis–Hastings step (step 3 of
Algorithm 2); this statement holds `α` fixed. The source does not prove the summed-out
likelihood, its identification with the admixture log-likelihood, the positivity clauses or the
independence of the frequencies and the ancestry vectors given `(X, Z)`, which its Algorithm A3
uses when it updates them independently. -/
theorem_wanted structure_admixture_gibbs (N K L : ℕ) (J : Fin L → ℕ)
    (lam : (l : Fin L) → Fin (J l + 1) → ℝ) (hlam : ∀ l j, 0 < lam l j)
    (α : ℝ) (hα : 0 < α) (x : Observations N L J) :
    (∀ (q : Ancestries N K) (hq : IsAncestry q),
      (∀ z : Origins N K L, originLaw q hq {z} = originProbability z q) ∧
      ∀ (t : Fin N × Fin L × Fin 2) (k : Fin (K + 1)),
        (originLaw (L := L) q hq) {z | z t = k} = ENNReal.ofReal (q t.1 k)) ∧
    (∀ (z : Origins N K L) (p : Frequencies K L J) (hp : IsSimplex p),
      admixtureObservationLaw z p hp {x} = admixtureLikelihood x z p ∧
      ∀ (i : Fin N) (l : Fin L) (a : Fin 2) (j : Fin (J l + 1)),
        (admixtureObservationLaw z p hp) {y | alleleCopy y i l a = j} =
          ENNReal.ofReal (p (z (i, l, a), l) j)) ∧
    IsProbabilityMeasure (latentPrior N K L J lam α) ∧
    (latentPrior N K L J lam α).map Prod.snd =
      (frequencyPrior (K := K) lam).prod (ancestryPrior N K α) ∧
    (∀ᵐ s ∂latentPrior N K L J lam α, IsSimplex s.2.1 ∧ IsAncestry s.2.2) ∧
    (∀ (p : Frequencies K L J) (hp : IsSimplex p) (q : Ancestries N K) (hq : IsAncestry q),
      ∑ z : Origins N K L, originLaw q hq {z} * admixtureObservationLaw z p hp {x} =
        ∏ t : Fin N × Fin L × Fin 2,
          ENNReal.ofReal (∑ k, q t.1 k * p (k, t.2.1) (alleleCopy x t.1 t.2.1 t.2.2))) ∧
    (∀ (y : Observations N L fun _ => 1) (θ : Params (Fin N) (Fin L) (Fin (K + 1)))
        (p : Frequencies K L fun _ => 1) (hp : IsSimplex p) (hq : IsAncestry θ.Q),
      (∀ k l, p (k, l) 0 = θ.F k l) →
      ∑ z : Origins N K L, originLaw θ.Q hq {z} * admixtureObservationLaw z p hp {y} =
        ENNReal.ofReal (Real.exp (admixtureLogLik
          (fun i l => Fin.ofNat 3
            (Finset.univ.filter fun a : Fin 2 => alleleCopy y i l a = 0).card) θ))) ∧
    IsProbabilityMeasure (admixtureModelLaw (N := N) (K := K) lam α) ∧
    IsProbabilityMeasure (admixturePosterior (K := K) lam α x) ∧
    admixturePosterior (K := K) lam α x =
      (cond (admixtureModelLaw (N := N) (K := K) lam α) {s | s.2 = x}).map Prod.fst ∧
    (∀ z : Origins N K L,
      0 < (admixturePosterior lam α x) {s | s.1 = z} ∧
      (cond (admixturePosterior lam α x) {s | s.1 = z}).map Prod.snd =
        (admixtureFrequencyDraw lam x z).prod (ancestryDraw α z)) ∧
    admixturePosterior (K := K) lam α x =
      ((admixturePosterior (K := K) lam α x).map Prod.snd).bind
        (fun pq => (originDraw x pq.1 pq.2).map fun z => (z, pq)) ∧
    (∀ᵐ pq ∂(admixturePosterior (K := K) lam α x).map Prod.snd,
      ∀ t, 0 < ∑ k, copyOriginWeight x pq.1 pq.2 t k) ∧
    ∀ (p : Frequencies K L J) (q : Ancestries N K) (t : Fin N × Fin L × Fin 2),
      (∑ k, copyOriginWeight x p q t k) ≠ 0 → ∀ k : Fin (K + 1),
        (originDraw x p q) {z | z t = k} =
          copyOriginWeight x p q t k / ∑ k', copyOriginWeight x p q t k'

end WantedExt.Biology.PopulationGenetics.StructureAdmixtureWanted
