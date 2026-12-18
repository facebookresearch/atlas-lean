/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.FiniteMixtureEM
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Reassignment mixture model for multi-mapped fragments

Telescope's generative model of RNA-seq fragments that align to several transcripts, and its
EM algorithm. Fragments `f_i` are indexed by a finite type `ι` and transcripts `t_j` by a finite
type `κ`, which contains the category `t_0` of fragments from unannotated sequence. Fragment `f_i`
aligns to the transcripts in `aligned i`, with mapping quality `q i j = Pr(f_i | G_i = t_j) ≥ 0`,
which is `0` off `aligned i`; `y i = 1` if `f_i` aligns to more than one transcript and `y i = 0`
otherwise. The parameters are the fragment proportions `π` and the reassignment weights `θ`, and
a fragment contributes the likelihood factor `∑ j, π j * θ j ^ y i * q i j`, so `θ` reweights only
ambiguous fragments. Pseudo-counts `a j, b j ≥ 0` give the priors on `π` and `θ`.

## Main definitions

* `ReassignmentData`: the mapping qualities, alignment sets and pseudo-counts.
* `ReassignmentData.y`, `weight`, `fragmentLik`, `completeLik`: the ambiguity indicator, the
  component weight `π_j θ_j^{y_i} q_ij`, the fragment likelihood factor and the complete-data
  likelihood `∏ i, ∏ j, (π_j θ_j^{y_i} q_ij) ^ x i j`.
* `eStep`, `piStep`, `thetaStep`, `emStep`: the E-step responsibilities, the two M-step updates
  with pseudo-counts and one EM iteration.
* `mObjective`, `penalizedLik`, `penalizedLogLik`, `uniqueCount`: the M-step objective, the
  penalized likelihood `(∏ i, ∑ j, π_j θ_j^{y_i} q_ij) * ∏ j, π_j ^ a_j * θ_j ^ b_j`, its
  logarithm `ℓ(π, θ)` and the number of fragments aligning to exactly one given transcript.

## Main results

* `fragmentLik_of_y_eq_zero`: a fragment with `y i = 0` has the factor `∑ j, π j * q i j`, free
  of `θ`. `sum_completeLik_indicator`: summing the complete-data likelihood over the hard
  assignments gives the observed-data likelihood.
* Clause 1. `isDist_emStep`: for nonnegative `π` and `θ` with every factor `fragmentLik π θ i`
  nonzero, `0 < card ι + ∑ j, a j` and `0 < ∑ i, y i + ∑ j, b j`, both M-step outputs are
  probability vectors. `eStep_eq_one_of_aligned_eq_singleton`: a fragment aligning only to `t_j`,
  with nonzero factor, has E-step weight `1` at `j`. `emStep_iterate_isDist` and
  `eStep_iterate_eq_one`: from probability vectors `π` and `θ` with positive entries, if every
  fragment has a positive mapping quality, `0 < card ι + ∑ j, a j` and
  `0 < ∑ i, y i + ∑ j, b j`, every iterate is a pair of probability vectors with positive
  factors, and a fragment with `aligned i = {j}` always has E-step weight `1` at `j`.
* Clause 2. `mObjective_le`: for nonnegative `x` with rows summing to one, the M-step outputs
  maximize the M-step objective over probability vectors with positive entries.
  `penalizedLik_le_penalizedLik_emStep`: for probability vectors `π` and `θ`, one EM iteration
  does not decrease the penalized likelihood; `penalizedLogLik_le_penalizedLogLik_emStep`: if
  moreover the penalized likelihood is positive, it does not decrease `ℓ`.
  `monotone_penalizedLik_iterate` and `monotone_penalizedLogLik_iterate`: under the hypotheses
  of `emStep_iterate_isDist`, both are monotone along the iterates.
* Clause 3. `eStep_eq_of_q_eq`: an ambiguous fragment whose mapping quality is the same positive
  `c` on all its transcripts has E-step weights proportional to `π_j θ_j` on them.
  `uniqueCount_add_div_le_emStep_fst`: for nonnegative `π`, `θ` with nonzero factors, the
  updated proportion of `t_j` is at least `(uniqueCount j + a j) / (card ι + ∑ k, a k)`.

The E-step and the EM ascent are the generic statements of
`MathlibExt/Probability/Statistics/FiniteMixtureEM.lean` for the weights `π_j θ_j^{y_i} q_ij`,
which need not sum to one over `j`.

## References

* M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
  estimation of transposable element expression*, PLoS Computational Biology 15 (2019) e1006453,
  <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
  (likelihood displays for unique and ambiguous fragments and the complete-data likelihood) and
  "Parameter estimation and fragment reassignment by EM" (E-step and M-step displays).
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteDist ProbabilityTheory.FiniteMixtureEM
open Convexity.StdSimplex

namespace Domains.Biology.Transcriptomics.FragmentReassignment

/-- **Reassignment data for multi-mapped fragments.** Fragments `f_i` are indexed by a type `ι`
and transcripts `t_j` by a type `κ`, which contains the category `t_0` of unannotated sequence.
The fields are:

* `q i j`, the mapping quality `q_ij = Pr(f_i | G_i = t_j)`, with `q i j ≥ 0`;
* `aligned i`, the finite set of transcripts that `f_i` aligns to, with `q i j = 0` for
  `j ∉ aligned i`;
* `a j` and `b j`, the pseudo-counts of the priors on `π` and `θ`, with `a j ≥ 0` and `b j ≥ 0`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model" (the
transcripts `T`, the mapping qualities `q_i`) and "Parameter estimation and fragment reassignment by
EM" (the priors `a_j`, `b_j`). -/
structure ReassignmentData (ι κ : Type*) where
  q : ι → κ → ℝ
  aligned : ι → Finset κ
  a : κ → ℝ
  b : κ → ℝ
  q_nonneg : ∀ i j, 0 ≤ q i j
  q_eq_zero_of_notMem : ∀ i j, j ∉ aligned i → q i j = 0
  a_nonneg : ∀ j, 0 ≤ a j
  b_nonneg : ∀ j, 0 ≤ b j

namespace ReassignmentData

variable {ι κ : Type*} (D : ReassignmentData ι κ)

/-- **Ambiguity indicator of a fragment.** `D.y i = 1` if fragment `f_i` aligns to more than one
transcript, that is `1 < #(D.aligned i)`, and `D.y i = 0` otherwise.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model", the
indicator `y_i`. -/
def y (i : ι) : ℕ := if 1 < #(D.aligned i) then 1 else 0

/-- **Reassignment mixture component weight.** For parameters `π θ : κ → ℝ`, the weight of
transcript `t_j` for fragment `f_i` is
$$\pi_j\, \theta_j^{\,y_i}\, q_{ij}.$$

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model", the
likelihood displays for unique and ambiguous fragments. -/
def weight (π θ : κ → ℝ) (i : ι) (j : κ) : ℝ := π j * θ j ^ D.y i * D.q i j

/-- **Likelihood factor of a fragment.** For a finite type `κ` and parameters `π θ : κ → ℝ`,
$$\Pr(f_i \mid \pi, \theta) \propto \sum_j \pi_j\, \theta_j^{\,y_i}\, q_{ij}.$$

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model", the
likelihood displays for unique and ambiguous fragments. -/
def fragmentLik [Fintype κ] (π θ : κ → ℝ) (i : ι) : ℝ := ∑ j, D.weight π θ i j

/-- **Complete-data likelihood of the reassignment model.** For finite types `ι`, `κ`, parameters
`π θ : κ → ℝ` and membership weights `x : ι → κ → ℝ`,
$$L(\pi, \theta \mid x) = \prod_i \prod_j \bigl(\pi_j\, \theta_j^{\,y_i}\, q_{ij}\bigr)^{x_{ij}},$$
with real powers and Lean's convention `0 ^ 0 = 1`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model",
complete-data likelihood display. -/
noncomputable def completeLik [Fintype ι] [Fintype κ] (π θ : κ → ℝ) (x : ι → κ → ℝ) : ℝ :=
  ∏ i, ∏ j, D.weight π θ i j ^ x i j

/-- **E-step of the reassignment EM.** For a finite type `κ` and parameters `π θ : κ → ℝ`,
$$\hat x_{ij}
  = \frac{\pi_j\, \theta_j^{\,y_i}\, q_{ij}}{\sum_k \pi_k\, \theta_k^{\,y_i}\, q_{ik}},$$
the responsibilities of the weights `D.weight π θ`, which are `0` for a fragment whose factor
`D.fragmentLik π θ i` is `0`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", E-step display. -/
noncomputable def eStep [Fintype κ] (π θ : κ → ℝ) : ι → κ → ℝ :=
  responsibility (D.weight π θ)

/-- **M-step for the fragment proportions.** For finite types `ι`, `κ` and membership weights
`x : ι → κ → ℝ`,
$$\pi_j \leftarrow \frac{\sum_i x_{ij} + a_j}{\sum_{i,k} x_{ik} + \sum_k a_k},$$
which is `0` when the denominator is `0`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display for `π̂_j`. -/
noncomputable def piStep [Fintype ι] [Fintype κ] (x : ι → κ → ℝ) (j : κ) : ℝ :=
  (∑ i, x i j + D.a j) / (∑ i, ∑ k, x i k + ∑ k, D.a k)

/-- **M-step for the reassignment weights.** For finite types `ι`, `κ` and membership weights
`x : ι → κ → ℝ`,
$$\theta_j \leftarrow \frac{\sum_i x_{ij}\, y_i + b_j}{\sum_i y_i + \sum_k b_k},$$
which is `0` when the denominator is `0`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display for `θ̂_j`. -/
noncomputable def thetaStep [Fintype ι] [Fintype κ] (x : ι → κ → ℝ) (j : κ) : ℝ :=
  (∑ i, x i j * D.y i + D.b j) / (∑ i, (D.y i : ℝ) + ∑ k, D.b k)

/-- **One iteration of the reassignment EM.** For finite types `ι`, `κ`, the pair `(π, θ)` is
sent to `(D.piStep x̂, D.thetaStep x̂)` with `x̂ = D.eStep π θ`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", E-step and M-step displays. -/
noncomputable def emStep [Fintype ι] [Fintype κ] (p : (κ → ℝ) × (κ → ℝ)) :
    (κ → ℝ) × (κ → ℝ) :=
  (D.piStep (D.eStep p.1 p.2), D.thetaStep (D.eStep p.1 p.2))

/-- **M-step objective of the reassignment EM.** For finite types `ι`, `κ`, membership weights
`x : ι → κ → ℝ` and parameters `π θ : κ → ℝ`,
$$\sum_{i,j} x_{ij}\bigl(\log \pi_j + y_i \log \theta_j\bigr) + \sum_j a_j \log \pi_j
  + \sum_j b_j \log \theta_j,$$
with Lean's convention `Real.log 0 = 0`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(complete-data likelihood) and "Parameter estimation and fragment reassignment by EM" (the priors
`a_j`, `b_j` of the MAP M-step). -/
noncomputable def mObjective [Fintype ι] [Fintype κ] (x : ι → κ → ℝ) (π θ : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, x i j * (Real.log (π j) + D.y i * Real.log (θ j)) + ∑ j, D.a j * Real.log (π j)
    + ∑ j, D.b j * Real.log (θ j)

/-- **Penalized likelihood of the reassignment model.** For finite types `ι`, `κ` and parameters
`π θ : κ → ℝ`,
$$\Bigl(\prod_i \sum_j \pi_j\, \theta_j^{\,y_i}\, q_{ij}\Bigr) \prod_j \pi_j^{a_j} \theta_j^{b_j},$$
with real powers and Lean's convention `0 ^ 0 = 1`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(likelihood displays) and "Parameter estimation and fragment reassignment by EM" (the priors `a_j`,
`b_j`). -/
noncomputable def penalizedLik [Fintype ι] [Fintype κ] (π θ : κ → ℝ) : ℝ :=
  (∏ i, D.fragmentLik π θ i) * ∏ j, π j ^ D.a j * θ j ^ D.b j

/-- **Penalized log-likelihood of the reassignment model.** For finite types `ι`, `κ` and
parameters `π θ : κ → ℝ`,
$$\ell(\pi, \theta) = \sum_i \log \sum_j \pi_j\, \theta_j^{\,y_i}\, q_{ij} + \sum_j a_j \log \pi_j
  + \sum_j b_j \log \theta_j,$$
with Lean's convention `Real.log 0 = 0`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(likelihood displays) and "Parameter estimation and fragment reassignment by EM" (the priors `a_j`,
`b_j`). -/
noncomputable def penalizedLogLik [Fintype ι] [Fintype κ] (π θ : κ → ℝ) : ℝ :=
  ∑ i, Real.log (D.fragmentLik π θ i) + ∑ j, D.a j * Real.log (π j)
    + ∑ j, D.b j * Real.log (θ j)

/-- **Number of fragments aligning only to a transcript.** For a finite type `ι`,
`D.uniqueCount j` is the number of fragments `i` with `D.aligned i = {j}`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model", the
uniquely aligned fragments `f_u`. -/
def uniqueCount [Fintype ι] [DecidableEq κ] (j : κ) : ℕ := #{i | D.aligned i = {j}}

/-! ### The model -/

private theorem weight_nonneg {π θ : κ → ℝ} (hπ : ∀ j, 0 ≤ π j) (hθ : ∀ j, 0 ≤ θ j) (i : ι)
    (j : κ) : 0 ≤ D.weight π θ i j :=
  mul_nonneg (mul_nonneg (hπ j) (pow_nonneg (hθ j) _)) (D.q_nonneg i j)

/-- **Unique fragments do not depend on the reassignment weights.** If `D.y i = 0`, then
`D.fragmentLik π θ i = ∑ j, π j * D.q i j` for all parameters `π` and `θ`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model",
likelihood display for a uniquely aligned fragment. -/
theorem fragmentLik_of_y_eq_zero [Fintype κ] {i : ι} (h : D.y i = 0) (π θ : κ → ℝ) :
    D.fragmentLik π θ i = ∑ j, π j * D.q i j := by
  simp [fragmentLik, weight, h]

/-- **The complete-data likelihood marginalizes to the observed-data likelihood.** For all
parameters `π` and `θ`, summing `D.completeLik π θ` over the hard assignments `g : ι → κ`, with
`x i j = 1` if `g i = j` and `x i j = 0` otherwise, gives `∏ i, D.fragmentLik π θ i`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model", the
likelihood displays and the complete-data likelihood display. -/
theorem sum_completeLik_indicator [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (π θ : κ → ℝ) :
    ∑ g : ι → κ, D.completeLik π θ (fun i j => if g i = j then 1 else 0)
      = ∏ i, D.fragmentLik π θ i := by
  have hg : ∀ g : ι → κ, D.completeLik π θ (fun i j => if g i = j then 1 else 0)
      = ∏ i, D.weight π θ i (g i) := by
    intro g
    refine prod_congr rfl fun i _ => ?_
    have : ∀ j, D.weight π θ i j ^ (if g i = j then (1 : ℝ) else 0)
        = if g i = j then D.weight π θ i j else 1 := by
      intro j
      split_ifs <;> simp
    simp only [this, prod_ite_eq, mem_univ, ↓reduceIte]
  simp only [hg, fragmentLik]
  rw [Fintype.prod_sum]

/-! ### Clause 1: the E-step and the M-step outputs -/

/-- **Nonnegativity of the reassignment E-step.** If `π j ≥ 0` and `θ j ≥ 0` for every `j`, then
`D.eStep π θ i j ≥ 0` for every `i` and `j`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", E-step display. -/
theorem eStep_nonneg [Fintype κ] {π θ : κ → ℝ} (hπ : ∀ j, 0 ≤ π j) (hθ : ∀ j, 0 ≤ θ j) (i : ι)
    (j : κ) : 0 ≤ D.eStep π θ i j :=
  responsibility_nonneg (D.weight_nonneg hπ hθ) i j

/-- **The reassignment E-step weights of a fragment sum to one.** If
`D.fragmentLik π θ i ≠ 0`, then `∑ j, D.eStep π θ i j = 1`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(`∑_j x_ij = 1`) and "Parameter estimation and fragment reassignment by EM" (E-step display). -/
theorem sum_eStep [Fintype κ] {π θ : κ → ℝ} {i : ι} (hi : D.fragmentLik π θ i ≠ 0) :
    ∑ j, D.eStep π θ i j = 1 :=
  sum_responsibility _ hi

/-- **No E-step weight off the alignments.** If `j ∉ D.aligned i`, then `D.eStep π θ i j = 0`
for all parameters `π` and `θ`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(`x_ij = 0` if `f_i` does not align to `t_j`). -/
theorem eStep_eq_zero_of_notMem [Fintype κ] {i : ι} {j : κ} (hj : j ∉ D.aligned i)
    (π θ : κ → ℝ) : D.eStep π θ i j = 0 := by
  simp [eStep, responsibility_apply, weight, D.q_eq_zero_of_notMem i j hj]

/-- **A uniquely aligned fragment is assigned to its transcript.** If `D.aligned i = {j}` and
`D.fragmentLik π θ i ≠ 0`, then `D.eStep π θ i j = 1`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(likelihood of a uniquely aligned fragment) and "Parameter estimation and fragment reassignment by
EM" (E-step display). -/
theorem eStep_eq_one_of_aligned_eq_singleton [Fintype κ] {π θ : κ → ℝ} {i : ι} {j : κ}
    (h : D.aligned i = {j}) (hi : D.fragmentLik π θ i ≠ 0) : D.eStep π θ i j = 1 := by
  have h0 : ∀ k, k ≠ j → D.weight π θ i k = 0 := fun k hk => by
    simp [weight, D.q_eq_zero_of_notMem i k (by simp [h, hk])]
  have hsum : D.fragmentLik π θ i = D.weight π θ i j :=
    sum_eq_single j (fun k _ hk => h0 k hk) (fun h => absurd (mem_univ j) h)
  exact responsibility_eq_one _ (hsum ▸ hi) h0

private theorem piStep_eq_proportions [Fintype ι] [Fintype κ] (x : ι → κ → ℝ) :
    D.piStep x = normalizeWeightsOrZero fun j => ∑ i, x i j + D.a j := by
  funext j
  simp only [piStep, normalizeWeightsOrZero_eq_div]
  rw [sum_add_distrib, sum_comm]

private theorem thetaStep_eq_proportions [Fintype ι] [Fintype κ] {x : ι → κ → ℝ}
    (hrow : ∀ i, ∑ j, x i j = 1) :
    D.thetaStep x = normalizeWeightsOrZero fun j => ∑ i, x i j * D.y i + D.b j := by
  funext j
  simp only [thetaStep, normalizeWeightsOrZero_eq_div]
  rw [sum_add_distrib, sum_comm]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, hrow i, one_mul]

private theorem sum_sum_eStep [Fintype ι] [Fintype κ] {π θ : κ → ℝ}
    (hS : ∀ i, D.fragmentLik π θ i ≠ 0) : ∑ i, ∑ k, D.eStep π θ i k = Fintype.card ι := by
  simp [D.sum_eStep (hS _)]

/-- **The fragment-proportion update is a probability vector.** If `x i j ≥ 0` for every `i`, `j`
and `∑ i, ∑ k, x i k + ∑ k, D.a k > 0`, then `D.piStep x` is a probability vector.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display for `π̂_j`. -/
theorem isDist_piStep [Fintype ι] [Fintype κ] {x : ι → κ → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    (hpos : 0 < ∑ i, ∑ k, x i k + ∑ k, D.a k) : IsDist (D.piStep x) := by
  rw [piStep_eq_proportions]
  refine isDist_normalizeWeightsOrZero
    (fun j => add_nonneg (sum_nonneg fun i _ => hx i j) (D.a_nonneg j)) ?_
  rwa [sum_add_distrib, sum_comm]

/-- **The reassignment-weight update is a probability vector.** If `x i j ≥ 0` for every `i`,
`j`, `∑ j, x i j = 1` for every `i` and `∑ i, y i + ∑ k, D.b k > 0`, then `D.thetaStep x` is a
probability vector.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display for `θ̂_j`. -/
theorem isDist_thetaStep [Fintype ι] [Fintype κ] {x : ι → κ → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    (hrow : ∀ i, ∑ j, x i j = 1) (hpos : 0 < ∑ i, (D.y i : ℝ) + ∑ k, D.b k) :
    IsDist (D.thetaStep x) := by
  rw [D.thetaStep_eq_proportions hrow]
  refine isDist_normalizeWeightsOrZero (fun j => add_nonneg
    (sum_nonneg fun i _ => mul_nonneg (hx i j) (Nat.cast_nonneg _)) (D.b_nonneg j)) ?_
  rw [sum_add_distrib, sum_comm]
  convert hpos using 2
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, hrow i, one_mul]

/-- **The M-step outputs lie in the simplex.** If `π j ≥ 0` and `θ j ≥ 0` for every `j`,
`D.fragmentLik π θ i ≠ 0` for every `i`, `0 < card ι + ∑ k, D.a k` and
`0 < ∑ i, y i + ∑ k, D.b k`, then both components of `D.emStep (π, θ)` are probability vectors.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display. -/
theorem isDist_emStep [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (hθ : ∀ j, 0 ≤ θ j) (hS : ∀ i, D.fragmentLik π θ i ≠ 0)
    (hN : 0 < (Fintype.card ι : ℝ) + ∑ k, D.a k) (hY : 0 < ∑ i, (D.y i : ℝ) + ∑ k, D.b k) :
    IsDist (D.emStep (π, θ)).1 ∧ IsDist (D.emStep (π, θ)).2 :=
  ⟨D.isDist_piStep (D.eStep_nonneg hπ hθ) (by rwa [D.sum_sum_eStep hS]),
    D.isDist_thetaStep (D.eStep_nonneg hπ hθ) (fun i => D.sum_eStep (hS i)) hY⟩

/-! ### Clause 2: the M-step maximizes its objective, and EM ascent -/

private theorem mObjective_eq [Fintype ι] [Fintype κ] (x : ι → κ → ℝ) (π θ : κ → ℝ) :
    D.mObjective x π θ = ∑ j, (∑ i, x i j + D.a j) * Real.log (π j)
      + ∑ j, (∑ i, x i j * D.y i + D.b j) * Real.log (θ j) := by
  have h1 : ∑ i, ∑ j, x i j * (Real.log (π j) + D.y i * Real.log (θ j))
      = ∑ j, (∑ i, x i j) * Real.log (π j) + ∑ j, (∑ i, x i j * D.y i) * Real.log (θ j) := by
    simp only [mul_add, sum_add_distrib, sum_mul]
    rw [sum_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  simp only [mObjective, h1, add_mul, sum_add_distrib]
  ring

/-- **The M-step maximizes the M-step objective.** If `x i j ≥ 0` for every `i`, `j`,
`∑ j, x i j = 1` for every `i`, and `π`, `θ` are probability vectors with `π j > 0` and
`θ j > 0` for every `j`, then
`D.mObjective x π θ ≤ D.mObjective x (D.piStep x) (D.thetaStep x)`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", M-step display for the MAP estimates. -/
theorem mObjective_le [Fintype ι] [Fintype κ] {x : ι → κ → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    (hrow : ∀ i, ∑ j, x i j = 1) {π θ : κ → ℝ} (hπ : IsDist π) (hθ : IsDist θ)
    (hπ0 : ∀ j, 0 < π j) (hθ0 : ∀ j, 0 < θ j) :
    D.mObjective x π θ ≤ D.mObjective x (D.piStep x) (D.thetaStep x) := by
  rw [D.mObjective_eq, D.mObjective_eq, D.piStep_eq_proportions, D.thetaStep_eq_proportions hrow]
  exact add_le_add
    (sum_mul_log_le_sum_mul_log_normalizeWeightsOrZero
      (fun j => add_nonneg (sum_nonneg fun i _ => hx i j) (D.a_nonneg j)) hπ fun j _ => hπ0 j)
    (sum_mul_log_le_sum_mul_log_normalizeWeightsOrZero
      (fun j => add_nonneg (sum_nonneg fun i _ => mul_nonneg (hx i j) (Nat.cast_nonneg _))
        (D.b_nonneg j)) hθ fun j _ => hθ0 j)

private theorem piStep_nonneg [Fintype ι] [Fintype κ] {x : ι → κ → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    (j : κ) : 0 ≤ D.piStep x j :=
  div_nonneg (add_nonneg (sum_nonneg fun i _ => hx i j) (D.a_nonneg j))
    (add_nonneg (sum_nonneg fun i _ => sum_nonneg fun k _ => hx i k)
      (sum_nonneg fun k _ => D.a_nonneg k))

private theorem thetaStep_nonneg [Fintype ι] [Fintype κ] {x : ι → κ → ℝ}
    (hx : ∀ i j, 0 ≤ x i j) (j : κ) : 0 ≤ D.thetaStep x j :=
  div_nonneg (add_nonneg (sum_nonneg fun i _ => mul_nonneg (hx i j) (Nat.cast_nonneg _))
    (D.b_nonneg j)) (add_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (sum_nonneg fun k _ => D.b_nonneg k))

private theorem penalizedLik_nonneg [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (hθ : ∀ j, 0 ≤ θ j) : 0 ≤ D.penalizedLik π θ :=
  mul_nonneg (prod_nonneg fun i _ => sum_nonneg fun j _ => D.weight_nonneg hπ hθ i j)
    (prod_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hπ j) _) (Real.rpow_nonneg (hθ j) _))

private theorem surrogate_eq [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (hθ : ∀ j, 0 ≤ θ j) {r : ι → κ → ℝ} (hr : ∀ i j, 0 ≤ r i j) :
    (∏ i, ∏ j, D.weight π θ i j ^ r i j) * ∏ j, π j ^ D.a j * θ j ^ D.b j
      = ((∏ j, π j ^ (∑ i, r i j + D.a j)) * ∏ j, θ j ^ (∑ i, r i j * D.y i + D.b j))
        * ∏ i, ∏ j, D.q i j ^ r i j := by
  have hw : ∀ i j, D.weight π θ i j ^ r i j
      = π j ^ r i j * θ j ^ (r i j * D.y i) * D.q i j ^ r i j := by
    intro i j
    rw [weight, Real.mul_rpow (mul_nonneg (hπ j) (pow_nonneg (hθ j) _)) (D.q_nonneg i j),
      Real.mul_rpow (hπ j) (pow_nonneg (hθ j) _), ← Real.rpow_natCast, ← Real.rpow_mul (hθ j),
      mul_comm (D.y i : ℝ)]
  have hπs : ∀ j, π j ^ (∑ i, r i j + D.a j) = (∏ i, π j ^ r i j) * π j ^ D.a j := fun j => by
    rw [Real.rpow_add_of_nonneg (hπ j) (sum_nonneg fun i _ => hr i j) (D.a_nonneg j),
      Real.rpow_sum_of_nonneg (hπ j) fun i _ => hr i j]
  have hθs : ∀ j, θ j ^ (∑ i, r i j * D.y i + D.b j)
      = (∏ i, θ j ^ (r i j * D.y i)) * θ j ^ D.b j := fun j => by
    rw [Real.rpow_add_of_nonneg (hθ j)
      (sum_nonneg fun i _ => mul_nonneg (hr i j) (Nat.cast_nonneg _)) (D.b_nonneg j),
      Real.rpow_sum_of_nonneg (hθ j) fun i _ => mul_nonneg (hr i j) (Nat.cast_nonneg _)]
  simp only [hw, hπs, hθs, prod_mul_distrib]
  rw [prod_comm (f := fun i j => π j ^ r i j), prod_comm (f := fun i j => θ j ^ (r i j * D.y i))]
  ring

/-- **EM ascent for the penalized likelihood.** If `π` and `θ` are probability vectors, then
`D.penalizedLik π θ ≤ D.penalizedLik (D.emStep (π, θ)).1 (D.emStep (π, θ)).2`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", the EM iteration of the E-step and M-step displays. -/
theorem penalizedLik_le_penalizedLik_emStep [Fintype ι] [Fintype κ] {π θ : κ → ℝ}
    (hπ : IsDist π) (hθ : IsDist θ) :
    D.penalizedLik π θ ≤ D.penalizedLik (D.emStep (π, θ)).1 (D.emStep (π, θ)).2 := by
  set x := D.eStep π θ with hxdef
  have hx : ∀ i j, 0 ≤ x i j := D.eStep_nonneg hπ.1 hθ.1
  have hπ' : ∀ j, 0 ≤ (D.emStep (π, θ)).1 j := D.piStep_nonneg hx
  have hθ' : ∀ j, 0 ≤ (D.emStep (π, θ)).2 j := D.thetaStep_nonneg hx
  by_cases hS : ∀ i, D.fragmentLik π θ i ≠ 0
  swap
  · push Not at hS
    obtain ⟨i, hi⟩ := hS
    rw [penalizedLik, prod_eq_zero (mem_univ i) hi, zero_mul]
    exact D.penalizedLik_nonneg hπ' hθ'
  refine prod_sum_mul_le_of_surrogate_le (D.weight_nonneg hπ.1 hθ.1) (D.weight_nonneg hπ' hθ')
    (prod_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hπ' j) _)
      (Real.rpow_nonneg (hθ' j) _)) ?_
  change (∏ i, ∏ j, D.weight π θ i j ^ x i j) * _ ≤ (∏ i, ∏ j, _ ^ x i j) * _
  rw [D.surrogate_eq hπ.1 hθ.1 hx, D.surrogate_eq hπ' hθ' hx]
  refine mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun i _ => prod_nonneg fun j _ => Real.rpow_nonneg (D.q_nonneg i j) _)
  have hA : ∀ j, 0 ≤ ∑ i, x i j + D.a j := fun j =>
    add_nonneg (sum_nonneg fun i _ => hx i j) (D.a_nonneg j)
  have hB : ∀ j, 0 ≤ ∑ i, x i j * D.y i + D.b j := fun j =>
    add_nonneg (sum_nonneg fun i _ => mul_nonneg (hx i j) (Nat.cast_nonneg _)) (D.b_nonneg j)
  have e1 : (D.emStep (π, θ)).1 = normalizeWeightsOrZero fun j => ∑ i, x i j + D.a j :=
    D.piStep_eq_proportions x
  have e2 : (D.emStep (π, θ)).2 = normalizeWeightsOrZero fun j => ∑ i, x i j * D.y i + D.b j :=
    D.thetaStep_eq_proportions fun i => D.sum_eStep (hS i)
  rw [e1, e2]
  exact mul_le_mul (prod_rpow_le_prod_normalizeWeightsOrZero_rpow hA hπ)
    (prod_rpow_le_prod_normalizeWeightsOrZero_rpow hB hθ)
    (prod_nonneg fun j _ => Real.rpow_nonneg (hθ.1 j) _)
    (prod_nonneg fun j _ => Real.rpow_nonneg (normalizeWeightsOrZero_nonneg hA j) _)

private theorem log_rpow_of_ne_zero {x a : ℝ} (hx : 0 ≤ x) (h : x ^ a ≠ 0) :
    Real.log (x ^ a) = a * Real.log x := by
  rcases hx.eq_or_lt with h0 | h0
  · subst h0
    by_cases ha : a = 0
    · simp [ha]
    · exact absurd (Real.zero_rpow ha) h
  · exact Real.log_rpow h0 a

/-- **Logarithm of the penalized likelihood.** If `π j ≥ 0` and `θ j ≥ 0` for every `j` and
`D.penalizedLik π θ > 0`, then `Real.log (D.penalizedLik π θ) = D.penalizedLogLik π θ`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(likelihood displays) and "Parameter estimation and fragment reassignment by EM" (the priors `a_j`,
`b_j`). -/
theorem log_penalizedLik [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (hθ : ∀ j, 0 ≤ θ j) (hL : 0 < D.penalizedLik π θ) :
    Real.log (D.penalizedLik π θ) = D.penalizedLogLik π θ := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hL.ne'
  have hf : ∀ i ∈ univ, D.fragmentLik π θ i ≠ 0 := prod_ne_zero_iff.1 h1
  have hp : ∀ j ∈ univ, π j ^ D.a j * θ j ^ D.b j ≠ 0 := prod_ne_zero_iff.1 h2
  rw [penalizedLik, Real.log_mul h1 h2, Real.log_prod hf, Real.log_prod hp, penalizedLogLik,
    add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 (hp j hj)
  rw [Real.log_mul ha hb, log_rpow_of_ne_zero (hπ j) ha, log_rpow_of_ne_zero (hθ j) hb]

/-- **EM ascent for the penalized log-likelihood.** If `π` and `θ` are probability vectors and
`D.penalizedLik π θ > 0`, then
`D.penalizedLogLik π θ ≤ D.penalizedLogLik (D.emStep (π, θ)).1 (D.emStep (π, θ)).2`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", the EM iteration of the E-step and M-step displays. -/
theorem penalizedLogLik_le_penalizedLogLik_emStep [Fintype ι] [Fintype κ] {π θ : κ → ℝ}
    (hπ : IsDist π) (hθ : IsDist θ) (hL : 0 < D.penalizedLik π θ) :
    D.penalizedLogLik π θ ≤ D.penalizedLogLik (D.emStep (π, θ)).1 (D.emStep (π, θ)).2 := by
  have hx := D.eStep_nonneg hπ.1 hθ.1
  have hπ' : ∀ j, 0 ≤ (D.emStep (π, θ)).1 j := D.piStep_nonneg hx
  have hθ' : ∀ j, 0 ≤ (D.emStep (π, θ)).2 j := D.thetaStep_nonneg hx
  have hstep := D.penalizedLik_le_penalizedLik_emStep hπ hθ
  rw [← D.log_penalizedLik hπ.1 hθ.1 hL, ← D.log_penalizedLik hπ' hθ' (hL.trans_le hstep)]
  exact Real.log_le_log hL hstep

/-- **Positivity of the penalized likelihood.** If `π j > 0` and `θ j > 0` for every `j` and
every fragment `i` has some `j` with `D.q i j > 0`, then `D.penalizedLik π θ > 0`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(likelihood displays) and "Parameter estimation and fragment reassignment by EM" (the priors `a_j`,
`b_j`). -/
theorem penalizedLik_pos [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : ∀ j, 0 < π j)
    (hθ : ∀ j, 0 < θ j) (hq : ∀ i, ∃ j, 0 < D.q i j) : 0 < D.penalizedLik π θ := by
  refine mul_pos (prod_pos fun i _ => ?_) (prod_pos fun j _ =>
    mul_pos (Real.rpow_pos_of_pos (hπ j) _) (Real.rpow_pos_of_pos (hθ j) _))
  obtain ⟨j, hj⟩ := hq i
  exact sum_pos' (fun k _ => D.weight_nonneg (fun k => (hπ k).le) (fun k => (hθ k).le) i k)
    ⟨j, mem_univ j, mul_pos (mul_pos (hπ j) (pow_pos (hθ j) _)) hj⟩

private theorem fragmentLik_ne_zero_of_penalizedLik_pos [Fintype ι] [Fintype κ] {π θ : κ → ℝ}
    (hL : 0 < D.penalizedLik π θ) (i : ι) : D.fragmentLik π θ i ≠ 0 :=
  prod_ne_zero_iff.1 (mul_ne_zero_iff.1 hL.ne').1 i (mem_univ i)

private theorem emStep_iterate_aux [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : IsDist π)
    (hθ : IsDist θ) (hL : 0 < D.penalizedLik π θ)
    (hN : 0 < (Fintype.card ι : ℝ) + ∑ k, D.a k) (hY : 0 < ∑ i, (D.y i : ℝ) + ∑ k, D.b k)
    (n : ℕ) : IsDist (D.emStep^[n] (π, θ)).1 ∧ IsDist (D.emStep^[n] (π, θ)).2
      ∧ 0 < D.penalizedLik (D.emStep^[n] (π, θ)).1 (D.emStep^[n] (π, θ)).2 := by
  induction n with
  | zero => exact ⟨hπ, hθ, hL⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨d1, d2⟩ := D.isDist_emStep h1.1 h2.1 (D.fragmentLik_ne_zero_of_penalizedLik_pos h3)
      hN hY
    exact ⟨d1, d2, h3.trans_le (D.penalizedLik_le_penalizedLik_emStep h1 h2)⟩

/-- **The EM iterates stay in the simplex.** Let `π` and `θ` be probability vectors with `π j > 0`
and `θ j > 0` for every `j`, suppose every fragment `i` has some `j` with `D.q i j > 0`, and
suppose `0 < card ι + ∑ k, D.a k` and `0 < ∑ i, y i + ∑ k, D.b k`. Then for every `n` both
components of the `n`-th iterate `D.emStep^[n] (π, θ)` are probability vectors and every
fragment factor `D.fragmentLik` at that iterate is positive.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", E-step and M-step displays. -/
theorem emStep_iterate_isDist [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : IsDist π)
    (hθ : IsDist θ) (hπ0 : ∀ j, 0 < π j) (hθ0 : ∀ j, 0 < θ j) (hq : ∀ i, ∃ j, 0 < D.q i j)
    (hN : 0 < (Fintype.card ι : ℝ) + ∑ k, D.a k) (hY : 0 < ∑ i, (D.y i : ℝ) + ∑ k, D.b k)
    (n : ℕ) : IsDist (D.emStep^[n] (π, θ)).1 ∧ IsDist (D.emStep^[n] (π, θ)).2
      ∧ ∀ i, 0 < D.fragmentLik (D.emStep^[n] (π, θ)).1 (D.emStep^[n] (π, θ)).2 i := by
  obtain ⟨h1, h2, h3⟩ := D.emStep_iterate_aux hπ hθ (D.penalizedLik_pos hπ0 hθ0 hq) hN hY n
  exact ⟨h1, h2, fun i => lt_of_le_of_ne
    (sum_nonneg fun j _ => D.weight_nonneg h1.1 h2.1 i j)
    (D.fragmentLik_ne_zero_of_penalizedLik_pos h3 i).symm⟩

/-- **A uniquely aligned fragment stays assigned to its transcript.** Under the hypotheses of
`emStep_iterate_isDist` (probability vectors `π`, `θ` with positive entries, a positive mapping
quality for every fragment, `0 < card ι + ∑ k, D.a k` and `0 < ∑ i, y i + ∑ k, D.b k`), if
`D.aligned i = {j}`, then the E-step weight of fragment `i` at `j` is `1` at every iterate.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(likelihood of a uniquely aligned fragment) and "Parameter estimation and fragment reassignment by
EM" (E-step display). -/
theorem eStep_iterate_eq_one [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : IsDist π)
    (hθ : IsDist θ) (hπ0 : ∀ j, 0 < π j) (hθ0 : ∀ j, 0 < θ j) (hq : ∀ i, ∃ j, 0 < D.q i j)
    (hN : 0 < (Fintype.card ι : ℝ) + ∑ k, D.a k) (hY : 0 < ∑ i, (D.y i : ℝ) + ∑ k, D.b k)
    {i : ι} {j : κ} (h : D.aligned i = {j}) (n : ℕ) :
    D.eStep (D.emStep^[n] (π, θ)).1 (D.emStep^[n] (π, θ)).2 i j = 1 :=
  D.eStep_eq_one_of_aligned_eq_singleton h
    ((D.emStep_iterate_isDist hπ hθ hπ0 hθ0 hq hN hY n).2.2 i).ne'

/-- **The penalized likelihood is monotone along the EM iterates.** Under the hypotheses of
`emStep_iterate_isDist` (probability vectors `π`, `θ` with positive entries, a positive mapping
quality for every fragment, `0 < card ι + ∑ k, D.a k` and `0 < ∑ i, y i + ∑ k, D.b k`), the
sequence `n ↦ D.penalizedLik (D.emStep^[n] (π, θ)).1 (D.emStep^[n] (π, θ)).2` is monotone.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", the EM iteration of the E-step and M-step displays. -/
theorem monotone_penalizedLik_iterate [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : IsDist π)
    (hθ : IsDist θ) (hπ0 : ∀ j, 0 < π j) (hθ0 : ∀ j, 0 < θ j) (hq : ∀ i, ∃ j, 0 < D.q i j)
    (hN : 0 < (Fintype.card ι : ℝ) + ∑ k, D.a k) (hY : 0 < ∑ i, (D.y i : ℝ) + ∑ k, D.b k) :
    Monotone fun n => D.penalizedLik (D.emStep^[n] (π, θ)).1 (D.emStep^[n] (π, θ)).2 := by
  refine monotone_nat_of_le_succ fun n => ?_
  obtain ⟨h1, h2, -⟩ := D.emStep_iterate_isDist hπ hθ hπ0 hθ0 hq hN hY n
  simp only [Function.iterate_succ_apply']
  exact D.penalizedLik_le_penalizedLik_emStep h1 h2

/-- **The penalized log-likelihood is monotone along the EM iterates.** Under the hypotheses of
`emStep_iterate_isDist` (probability vectors `π`, `θ` with positive entries, a positive mapping
quality for every fragment, `0 < card ι + ∑ k, D.a k` and `0 < ∑ i, y i + ∑ k, D.b k`), the
sequence `n ↦ D.penalizedLogLik (D.emStep^[n] (π, θ)).1 (D.emStep^[n] (π, θ)).2` is monotone.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM", the EM iteration of the E-step and M-step displays. -/
theorem monotone_penalizedLogLik_iterate [Fintype ι] [Fintype κ] {π θ : κ → ℝ} (hπ : IsDist π)
    (hθ : IsDist θ) (hπ0 : ∀ j, 0 < π j) (hθ0 : ∀ j, 0 < θ j) (hq : ∀ i, ∃ j, 0 < D.q i j)
    (hN : 0 < (Fintype.card ι : ℝ) + ∑ k, D.a k) (hY : 0 < ∑ i, (D.y i : ℝ) + ∑ k, D.b k) :
    Monotone fun n => D.penalizedLogLik (D.emStep^[n] (π, θ)).1 (D.emStep^[n] (π, θ)).2 := by
  refine monotone_nat_of_le_succ fun n => ?_
  obtain ⟨h1, h2, h3⟩ :=
    D.emStep_iterate_aux hπ hθ (D.penalizedLik_pos hπ0 hθ0 hq) hN hY n
  simp only [Function.iterate_succ_apply']
  exact D.penalizedLogLik_le_penalizedLogLik_emStep h1 h2 h3

/-! ### Clause 3: equal mapping qualities and the pull of unique fragments -/

/-- **Equal mapping qualities give E-step weights proportional to πⱼθⱼ.** If fragment `i` is
ambiguous (`1 < #(D.aligned i)`), `c > 0` and `D.q i j = c` for every `j ∈ D.aligned i`, then for
every `j`, writing $A_i$ for `D.aligned i`,
$$\texttt{D.eStep}\ \pi\ \theta\ i\ j
  = \frac{[j \in A_i]\, \pi_j \theta_j}{\sum_{k \in A_i} \pi_k \theta_k},$$
where $[j \in A_i]$ is $1$ if $j \in A_i$ and $0$ otherwise.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model"
(likelihood of an ambiguous fragment) and "Parameter estimation and fragment reassignment by EM"
(E-step display). -/
theorem eStep_eq_of_q_eq [Fintype κ] [DecidableEq κ] {i : ι} {c : ℝ} (hy : 1 < #(D.aligned i))
    (hc : 0 < c) (hq : ∀ j ∈ D.aligned i, D.q i j = c) (π θ : κ → ℝ) (j : κ) :
    D.eStep π θ i j
      = (if j ∈ D.aligned i then π j * θ j else 0) / ∑ k ∈ D.aligned i, π k * θ k := by
  rw [eStep, responsibility_of_eq_const_mul _ (fun k => if k ∈ D.aligned i then π k * θ k else 0)
    hc.ne' (fun k => ?_), sum_ite_mem, univ_inter]
  by_cases hk : k ∈ D.aligned i
  · simp only [weight, y, hy, ↓reduceIte, hk, hq k hk, pow_one]
    ring
  · simp [weight, hk, D.q_eq_zero_of_notMem i k hk]

/-- **Unique fragments pull up the proportion update.** If `π j ≥ 0` and `θ j ≥ 0` for every `j`
and `D.fragmentLik π θ i ≠ 0` for every `i`, then for every transcript `j`,
`(D.uniqueCount j + D.a j) / (card ι + ∑ k, D.a k) ≤ (D.emStep (π, θ)).1 j`.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453,
<https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment
reassignment by EM" (M-step display, and the priors read as added fragments). -/
theorem uniqueCount_add_div_le_emStep_fst [Fintype ι] [Fintype κ] [DecidableEq κ] {π θ : κ → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hθ : ∀ j, 0 ≤ θ j) (hS : ∀ i, D.fragmentLik π θ i ≠ 0) (j : κ) :
    ((D.uniqueCount j : ℝ) + D.a j) / ((Fintype.card ι : ℝ) + ∑ k, D.a k)
      ≤ (D.emStep (π, θ)).1 j := by
  change _ ≤ (∑ i, D.eStep π θ i j + D.a j) / (∑ i, ∑ k, D.eStep π θ i k + ∑ k, D.a k)
  rw [D.sum_sum_eStep hS]
  refine div_le_div_of_nonneg_right ?_ (add_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun k _ => D.a_nonneg k))
  refine add_le_add_left ?_ _
  have hone : ∀ i ∈ (univ.filter fun i => D.aligned i = {j}), D.eStep π θ i j = 1 :=
    fun i hi => D.eStep_eq_one_of_aligned_eq_singleton (mem_filter.1 hi).2 (hS i)
  calc (D.uniqueCount j : ℝ) = ∑ i ∈ univ.filter (fun i => D.aligned i = {j}), D.eStep π θ i j := by
        rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one, uniqueCount]
    _ ≤ ∑ i, D.eStep π θ i j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => D.eStep_nonneg hπ hθ i j

end ReassignmentData

end Domains.Biology.Transcriptomics.FragmentReassignment
