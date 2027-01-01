/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.PhasedDeNovoMutations
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# Parental-age likelihood for partially phased de novo mutations

The joint law of the two phased counts and their pooled unphased remainder, the phasing
probability estimate and the log-likelihood for the parental-age coefficients.
-/

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.PhasedDeNovoMutations
open scoped ENNReal NNReal unitInterval

namespace WantedExt.Biology.StatisticalGenetics

/-- **Likelihood for parental-age effects with partially phased de novo mutations.**
For a finite family of independent probands, let $G_{M,i},G_{P,i}$ be the parents' ages at
conception and $y_{M,i},y_{P,i},y_{U,i}$ the observed counts of phased maternal, phased paternal
and unphased mutations. For each origin $s=M,P$, a shared real intercept and slope give
$\lambda_{s,i}=\beta_{0,s}+\beta_s G_{s,i}$, required to be nonnegative at every observed age.
At each proband the two parental totals are independent Poisson counts with those means.
Each mutation is phased independently with probability $p_i\in[0,1]$ irrespective of origin.
The unphased count sums both remainders (natural subtraction, truncated at zero).

* The three observed counts are independent Poisson with means $p_i\lambda_{M,i}$,
  $p_i\lambda_{P,i}$ and $(1-p_i)(\lambda_{M,i}+\lambda_{P,i})$. Suppressing $i$, their joint
  mass is $L=C\lambda_M^{y_M}\lambda_P^{y_P}(\lambda_M+\lambda_P)^{y_U}e^{-(\lambda_M+\lambda_P)}$
  with $C=p^{y_M+y_P}(1-p)^{y_U}/(y_M!y_P!y_U!)$ and $0^0=1$.
* For a positive total, $(y_M+y_P)/(y_M+y_P+y_U)$ maximizes this mass over the full unit
  interval; for total zero all phasing probabilities give the same mass.
* The log of the product likelihood is $\log\prod_i C_i$ plus the sum over probands of
  $y_M\log\lambda_M+y_P\log\lambda_P+y_U\log(\lambda_M+\lambda_P)-(\lambda_M+\lambda_P)$.
  Use $\log 0=-\infty$ and $0\log 0=0$. For a positive product of phasing factors, the
  likelihood and this sum have the same maximizers over the admissible coefficients. For
  an empty family the product is one and the sum zero.

The independent Poisson formulation and boundary conventions are not attributed to the paper.

Source: [Z. Gao et al., *Overlooked roles of DNA damage and maternal age in generating human
germline mutations*, Proc. Natl. Acad. Sci. USA 116 (2019) (Materials and Methods, Estimation
of Sex-Specific Mutation Parameters with a Model-Based Approach)][gao2019overlooked]
(not read; unverified). -/
public theorem_wanted partially_phased_mutation_likelihood {ι : Type*} [Fintype ι]
    (gM gP : ι → ℝ) (yM yP yU : ι → ℕ) (p : ι → I) :
    let Fit (g : ι → ℝ) := {b : ℝ × ℝ // ∀ i, 0 ≤ b.1 + b.2 * g i}
    let rate (g : ι → ℝ) (b : Fit g) (i : ι) : ℝ≥0 := ⟨b.val.1 + b.val.2 * g i, b.property i⟩
    let Params := Fit gM × Fit gP
    let lamM (b : Params) := rate gM b.1
    let lamP (b : Params) := rate gP b.2
    let total (b : Params) (i : ι) := lamM b i + lamP b i
    let law (b : Params) (i : ι) (q : I) : Measure (ℕ × ℕ × ℕ) :=
      ((phasingLaw (lamM b i) q).prod (phasingLaw (lamP b i) q)).map fun z =>
        (z.1.2, z.2.2, (z.1.1 - z.1.2) + (z.2.1 - z.2.2))
    let L (b : Params) (i : ι) (q : I) := law b i q {(yM i, yP i, yU i)}
    let C (i : ι) := ENNReal.ofReal
      ((p i : ℝ) ^ (yM i + yP i) * (1 - (p i : ℝ)) ^ yU i /
        ((yM i).factorial * (yP i).factorial * (yU i).factorial : ℝ))
    let joint (b : Params) := ∏ i, L b i (p i)
    let ℓ (b : Params) := ∑ i, ((yM i : EReal) * ENNReal.log (lamM b i) +
      (yP i : EReal) * ENNReal.log (lamP b i) + (yU i : EReal) * ENNReal.log (total b i) -
      ((total b i : ℝ) : EReal))
    (∀ (b : Params) (i : ι),
      law b i (p i) = (poissonMeasure (unitInterval.toNNReal (p i) * lamM b i)).prod
        ((poissonMeasure (unitInterval.toNNReal (p i) * lamP b i)).prod
          (poissonMeasure (unitInterval.toNNReal (unitInterval.symm (p i)) * total b i))) ∧
      L b i (p i) = C i * ENNReal.ofReal
        ((lamM b i : ℝ) ^ yM i * (lamP b i : ℝ) ^ yP i * (total b i : ℝ) ^ yU i *
          Real.exp (-(total b i : ℝ))) ∧
      (0 < yM i + yP i + yU i → ∃ q : I,
        (q : ℝ) = ((yM i : ℝ) + yP i) / ((yM i : ℝ) + yP i + yU i) ∧
        ∀ r : I, L b i r ≤ L b i q) ∧
      (yM i + yP i + yU i = 0 → ∀ q r : I, L b i q = L b i r)) ∧
    (∀ b, ENNReal.log (joint b) = ENNReal.log (∏ i, C i) + ℓ b) ∧
    (0 < (∏ i, C i) → ∀ b, (∀ b', joint b' ≤ joint b) ↔ ∀ b', ℓ b' ≤ ℓ b)

end WantedExt.Biology.StatisticalGenetics
