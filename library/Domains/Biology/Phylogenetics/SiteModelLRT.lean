/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CodonOmega
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import MathlibExt.Probability.Statistics.NestedMixtureLRT

/-!
# Site-model likelihood ratio tests for positive selection

The data at a codon site `h` of an alignment on a fixed rooted tree with branch lengths are the
codons `x_h` at the leaves. Under the Goldman–Yang codon model with codon frequencies `π`,
transition/transversion ratio `κ` and nonsynonymous/synonymous rate ratio `ω` (a reversible rate
matrix, `isDetailedBalance_gyRate`), the site likelihood `f(x_h | ω)` is Felsenstein's column
likelihood (`CodonModelData.siteLik`), which the pruning algorithm computes
(`CodonModelData.siteLik_eq_sum_prune`). Every site model shares the tree, `π` and `κ`
(`CodonModelData`).

A site model (`SiteModel`) has `dim` free parameters of the `ω` distribution and `K` site
classes: class `k` has proportion `p_k` and ratio `ω_k`, the site likelihood is the mixture
`f(x_h) = ∑ k, p_k f(x_h | ω_k)` and the log-likelihood is `ℓ = ∑ h, log f(x_h)`. The models are

* `m0` (one ratio): one class, `ω > 0`;
* `m1a` (nearly neutral): `(p₀, ω₀)` with `0 ≤ p₀ ≤ 1`, `0 < ω₀ < 1`, and `p₁ = 1 - p₀` with
  `ω₁ = 1` (2 free parameters);
* `m2a` (positive selection): `(p₀, p₁, ω₀, ω₂)`, adding `p₂ = 1 - p₀ - p₁` with `ω₂ > 1`
  (4 free parameters);
* `m7 K` (beta): `Beta(p, q)` on `[0, 1]` discretized into `K` classes of probability `1/K`,
  each represented by its median (2 free parameters);
* `m8 K` (beta & ω): `(p₀, p, q, ω_s)`, the `K` beta classes with total proportion `p₀` and a
  class `1 - p₀` with `ω_s > 1` (4 free parameters).

The likelihood ratio test of a null model against an alternative (`LRTRejects`) rejects at level
`α` when `2Δℓ = 2(ℓ₁ - ℓ₀)`, with `ℓ₀`, `ℓ₁` the maximized log-likelihoods (`SiteModel.maxLogLik`),
exceeds the upper critical value of `χ²` with the difference in free parameters as degrees of
freedom: 2 for both pairs (M1a, M2a) and (M7, M8), with critical values `5.99` at `5%` and `9.21`
at `1%` (`ProbabilityTheory.chiSquareCriticalValue_two_five_percent`,
`ProbabilityTheory.chiSquareCriticalValue_two_one_percent`). M1a and M7 admit no class of
positively selected sites, M2a and M8 do (`SiteModel.HasPositiveSelection`); M1a contains M0 for
`ω ≤ 1` and has no class with `ω > 1`, so the comparison of M0 with M1a concerns the variation of
`ω` among sites.

## Main results

* `CodonModelData.siteLik_eq_sum_prune`, `CodonModelData.siteLik_mem_Icc`: the codon site
  likelihood is computed by pruning and lies in `[0, 1]`.
* `isAdmissible_m0`, `isAdmissible_m1a`, `isAdmissible_m2a`, `isAdmissible_m7`,
  `isAdmissible_m8`: class proportions are nonnegative with sum `1` and ratios are nonnegative.
* `SiteModel.logLik_nonpos`: log-likelihoods of admissible models are at most `0`.
* `siteLik_m2a_extend`, `siteLik_m8_extend`, `exists_m1a_siteLik_eq_m0`: M1a is M2a with
  `p₂ = 0`, M7 is M8 with `p₀ = 1`, and M0 with `ω ≤ 1` is a case of M1a.
* `maxLogLik_m1a_le_m2a`, `maxLogLik_m7_le_m8`, `lrtStatistic_m1a_m2a_nonneg`,
  `lrtStatistic_m7_m8_nonneg`: nesting gives `2Δℓ ≥ 0`.
* `not_hasPositiveSelection_m1a`, `not_hasPositiveSelection_m7`, `hasPositiveSelection_m2a_iff`,
  `hasPositiveSelection_m8_iff`: which parameters carry a class with `ω > 1`.
* `lrtRejects_m1a_m2a_iff`, `lrtRejects_m7_m8_iff`: both tests have 2 degrees of freedom and
  reject at level `α` exactly when `exp (ℓ₀ - ℓ₁) < α`.

## References

* S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
  Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
  Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1, and Protocol, "Site
  Models With Heterogeneous ω Across Sites", Table 3.
* J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*,
  J. Mol. Evol. 17 (1981), 368–376.
* N. Goldman and Z. Yang, *A codon-based model of nucleotide substitution for protein-coding DNA
  sequences*, Mol. Biol. Evol. 11 (1994), 725–736.
-/

open Finset MeasureTheory ProbabilityTheory Set Real
open MathlibExt.Biology.Phylogenetics.CodonModel Cslib.Bioinformatics.Phylogenetics
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning (prune likelihood_eq_sum_prune)
open MathlibExt.Probability.Statistics.NestedMixtureLRT

namespace Domains.Biology.Phylogenetics.SiteModelLRT

@[expose] public section

noncomputable section

/-- **Codon alignment model shared by all site models.** The data shared by every site model: a
rooted binary tree `tree` with leaf labels `Lf` and branch lengths, codon frequencies
`freq : ι → ℝ` on the codon states `ι`, the codon word `nuc i` and the amino acid `aa i` of each
state, and the transition/transversion rate ratio `κ`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 3, note (branch lengths,
equilibrium frequencies and `κ` are free parameters of every model besides the `ω` distribution). -/
structure CodonModelData (Lf ι α : Type*) where
  /-- The rooted binary tree with branch lengths. -/
  tree : BranchLengthTree Lf
  /-- The codon frequencies. -/
  freq : ι → ℝ
  /-- The codon word of each state. -/
  nuc : ι → Codon
  /-- The amino acid of each state. -/
  aa : ι → α
  /-- The transition/transversion rate ratio. -/
  κ : ℝ

namespace CodonModelData

variable {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- **Codon site likelihood under one ω ratio.** For the leaf codons `x : Lf → ι` of one site and
a ratio $\omega$, $f(x \mid \omega)$ is Felsenstein's column likelihood of `x` on `D.tree` under
the Goldman–Yang rate matrix with frequencies `D.freq`, words `D.nuc`, amino acids `D.aa`, ratio
`D.κ` and `ω`, with root distribution `D.freq`:
`D.tree.columnLik (gyRate D.freq D.nuc D.aa D.κ ω) D.freq x`.

Source: J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, J.
Mol. Evol. 17 (1981), 368–376; N. Goldman and Z. Yang, *A codon-based model of nucleotide
substitution for protein-coding DNA sequences*, Mol. Biol. Evol. 11 (1994), 725–736; S.
Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect Positive
Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive
Molecular Evolution Under Models of Codon Substitution", first paragraph. -/
def siteLik (D : CodonModelData Lf ι α) (ω : ℝ) (x : Lf → ι) : ℝ :=
  D.tree.columnLik (gyRate D.freq D.nuc D.aa D.κ ω) D.freq x

/-- **Admissible codon model data.** Every branch of `D.tree` has positive length, the codon
frequencies are nonnegative with $\sum_i \pi_i = 1$, and $\kappa \ge 0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", first paragraph (Goldman–Yang
codon models). -/
def IsAdmissible (D : CodonModelData Lf ι α) : Prop :=
  D.tree.LengthsPos ∧ (∀ i, 0 ≤ D.freq i) ∧ ∑ i, D.freq i = 1 ∧ 0 ≤ D.κ

/-- **Pruning computes the codon site likelihood.** For every ratio $\omega$ and leaf codons
$x$, $f(x \mid \omega) = \sum_s \pi_s P_s$, where $P_s$ is Felsenstein's pruning recursion for
the indicator leaf data of $x$ on the pruning tree of the Goldman–Yang model.

Source: J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, J.
Mol. Evol. 17 (1981), 368–376; N. Goldman and Z. Yang, *A codon-based model of nucleotide
substitution for protein-coding DNA sequences*, Mol. Biol. Evol. 11 (1994), 725–736; S.
Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect Positive
Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive
Molecular Evolution Under Models of Codon Substitution", first paragraph. -/
theorem siteLik_eq_sum_prune (D : CodonModelData Lf ι α) (ω : ℝ) (x : Lf → ι) :
    D.siteLik ω x = ∑ s, D.freq s *
      prune (fun l => Pi.single (x l) 1) (D.tree.toTree (gyRate D.freq D.nuc D.aa D.κ ω)) s := by
  rw [siteLik, BranchLengthTree.columnLik, likelihood_eq_sum_prune]

private theorem sum_ctmc_mul_mem_Icc {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsRateMatrix Q) {t : ℝ} (ht : 0 ≤ t) (s : S) {g : S → ℝ}
    (hg : ∀ u, g u ∈ Icc (0 : ℝ) 1) : ∑ u, ctmcTransition Q t s u * g u ∈ Icc (0 : ℝ) 1 := by
  have hP := fun u => hQ.ctmcTransition_nonneg ht s u
  refine ⟨Finset.sum_nonneg fun u _ => mul_nonneg (hP u) (hg u).1, ?_⟩
  calc ∑ u, ctmcTransition Q t s u * g u ≤ ∑ u, ctmcTransition Q t s u :=
        Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (hP u) (hg u).2
    _ = 1 := hQ.sum_ctmcTransition t s

private theorem prune_mem_Icc {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsRateMatrix Q) (c : Lf → S) (T : BranchLengthTree Lf) (hT : T.LengthsPos) (s : S) :
    prune (fun l => Pi.single (c l) (1 : ℝ)) (T.toTree Q) s ∈ Icc (0 : ℝ) 1 := by
  induction T generalizing s with
  | leaf l =>
    simp only [BranchLengthTree.toTree, prune, Pi.single_apply]
    split_ifs <;> norm_num
  | node a l b r ihl ihr =>
    obtain ⟨ha, hl, hb, hr⟩ := hT
    simp only [BranchLengthTree.toTree, prune]
    obtain ⟨h1, h2⟩ := sum_ctmc_mul_mem_Icc hQ ha.le s (fun u => ihl hl u)
    obtain ⟨h3, h4⟩ := sum_ctmc_mul_mem_Icc hQ hb.le s (fun u => ihr hr u)
    exact ⟨mul_nonneg h1 h3, by nlinarith⟩

/-- **The codon site likelihood is a probability.** For admissible codon model data, every ratio
$\omega \ge 0$ and all leaf codons $x$, $0 \le f(x \mid \omega) \le 1$.

Source: J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, J.
Mol. Evol. 17 (1981), 368–376; N. Goldman and Z. Yang, *A codon-based model of nucleotide
substitution for protein-coding DNA sequences*, Mol. Biol. Evol. 11 (1994), 725–736; S.
Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect Positive
Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of Adaptive
Molecular Evolution Under Models of Codon Substitution", first paragraph. -/
theorem siteLik_mem_Icc {D : CodonModelData Lf ι α} (hD : D.IsAdmissible) {ω : ℝ} (hω : 0 ≤ ω)
    (x : Lf → ι) : D.siteLik ω x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hT, hfreq, hsum, hκ⟩ := hD
  have hQ := isRateMatrix_gyRate D.nuc D.aa hfreq hκ hω
  have hp := prune_mem_Icc hQ x D.tree hT
  rw [siteLik_eq_sum_prune]
  refine ⟨Finset.sum_nonneg fun s _ => mul_nonneg (hfreq s) (hp s).1, ?_⟩
  calc _ ≤ ∑ s, D.freq s := Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (hfreq s) (hp s).2
    _ = 1 := hsum

end CodonModelData

/-- **Site model of ω heterogeneity.** A site model has `dim` free parameters of the $\omega$
distribution, `K` site classes, a parameter set `space` of vectors in $\mathbb{R}^{dim}$ and,
for each parameter vector `θ`, the class proportions `prop θ k` and class ratios `omega θ k`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph, and Table 1. -/
structure SiteModel where
  /-- The number of free parameters of the `ω` distribution. -/
  dim : ℕ
  /-- The number of site classes. -/
  K : ℕ
  /-- The parameter set. -/
  space : Set (Fin dim → ℝ)
  /-- The class proportions. -/
  prop : (Fin dim → ℝ) → Fin K → ℝ
  /-- The class ratios `ω`. -/
  omega : (Fin dim → ℝ) → Fin K → ℝ

namespace SiteModel

variable {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- **Site likelihood of a site model.** For parameters `θ` and leaf codons `x`, the mixture
$f(x) = \sum_k p_k f(x \mid \omega_k)$ of the codon site likelihoods over the classes, with
$p_k$ = `M.prop θ k` and $\omega_k$ = `M.omega θ k`.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph, and Table 1. -/
def siteLik (M : SiteModel) (D : CodonModelData Lf ι α) (θ : Fin M.dim → ℝ) (x : Lf → ι) : ℝ :=
  mixtureLik (M.prop θ) D.siteLik (M.omega θ) x

/-- **Log-likelihood of a site model.** For parameters `θ` and an alignment of $n$ sites with
leaf codons $x_h$, $\ell(\theta) = \sum_h \log f(x_h)$ (Lean's `Real.log`, with $\log 0 = 0$).

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites" (log-likelihood values $\ell$). -/
def logLik (M : SiteModel) (D : CodonModelData Lf ι α) (θ : Fin M.dim → ℝ) {n : ℕ}
    (X : Fin n → Lf → ι) : ℝ :=
  mixtureLogLik (M.prop θ) D.siteLik (M.omega θ) X

/-- **Maximized log-likelihood of a site model.** The supremum of $\ell(\theta)$ over the
parameter set, Mathlib's real `sSup`, which is $0$ for an empty or unbounded set of values.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites" ($\ell_0$ and $\ell_1$ of the null and alternative models). -/
def maxLogLik (M : SiteModel) (D : CodonModelData Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) : ℝ :=
  sSup ((fun θ => M.logLik D θ X) '' M.space)

/-- **Admissible site model.** For every parameter vector in the parameter set, the class
proportions are nonnegative with $\sum_k p_k = 1$ and the class ratios are nonnegative.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1. -/
def IsAdmissible (M : SiteModel) : Prop :=
  ∀ θ ∈ M.space, (∀ k, 0 ≤ M.prop θ k) ∧ ∑ k, M.prop θ k = 1 ∧ ∀ k, 0 ≤ M.omega θ k

/-- **Class of positively selected sites.** The parameter vector `θ` has a class $k$ with
positive proportion $p_k > 0$ and ratio $\omega_k > 1$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (positive
selection is the presence of codons with $\omega > 1$). -/
def HasPositiveSelection (M : SiteModel) (θ : Fin M.dim → ℝ) : Prop :=
  ∃ k, 0 < M.prop θ k ∧ 1 < M.omega θ k

/-- **Site likelihoods of admissible models are probabilities.** For an admissible site model,
admissible codon model data, a parameter vector in the parameter set and leaf codons $x$,
$0 \le f(x) \le 1$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1. -/
theorem siteLik_mem_Icc {M : SiteModel} (hM : M.IsAdmissible) {D : CodonModelData Lf ι α}
    (hD : D.IsAdmissible) {θ : Fin M.dim → ℝ} (hθ : θ ∈ M.space) (x : Lf → ι) :
    M.siteLik D θ x ∈ Icc (0 : ℝ) 1 :=
  mixtureLik_mem_Icc (hM θ hθ).1 (hM θ hθ).2.1.le
    fun k => D.siteLik_mem_Icc hD ((hM θ hθ).2.2 k) x

/-- **Log-likelihoods of admissible models are nonpositive.** For an admissible site model,
admissible codon model data, a parameter vector in the parameter set and every alignment,
$\ell(\theta) \le 0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", Table 3. -/
theorem logLik_nonpos {M : SiteModel} (hM : M.IsAdmissible) {D : CodonModelData Lf ι α}
    (hD : D.IsAdmissible) {θ : Fin M.dim → ℝ} (hθ : θ ∈ M.space) {n : ℕ}
    (X : Fin n → Lf → ι) : M.logLik D θ X ≤ 0 :=
  mixtureLogLik_nonpos (hM θ hθ).1 (hM θ hθ).2.1.le
    fun h k => D.siteLik_mem_Icc hD ((hM θ hθ).2.2 k) (X h)

/-- **Log-likelihoods of admissible models have an upper bound.** For an admissible site model,
admissible codon model data and every alignment, $0$ bounds $\ell$ on the parameter set.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", Table 3. -/
theorem bddAbove_logLik {M : SiteModel} (hM : M.IsAdmissible) {D : CodonModelData Lf ι α}
    (hD : D.IsAdmissible) {n : ℕ} (X : Fin n → Lf → ι) :
    BddAbove ((fun θ => M.logLik D θ X) '' M.space) :=
  ⟨0, by
    rintro _ ⟨θ, hθ, rfl⟩
    exact logLik_nonpos hM hD hθ X⟩

end SiteModel

/-- **Likelihood ratio test of two site models.** At level `α`, the test of the null model `M₀`
against the alternative `M₁` rejects when
$2\Delta\ell = 2(\ell_1 - \ell_0)$, with $\ell_0$ and $\ell_1$ the maximized log-likelihoods,
exceeds the upper critical value of $\chi^2$ with `M₁.dim - M₀.dim` degrees of freedom
(truncated subtraction of natural numbers).

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites" ($2\Delta\ell$ compared with the $\chi^2$ distribution with the
difference in free parameters as degrees of freedom). -/
def LRTRejects {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (M₀ M₁ : SiteModel)
    (D : CodonModelData Lf ι α) {n : ℕ} (X : Fin n → Lf → ι) (α' : ℝ) : Prop :=
  ChiSquareLRTRejects (M₁.dim - M₀.dim) α' (M₀.maxLogLik D X) (M₁.maxLogLik D X)

/-- **Model M0 (one ratio).** One free parameter $\omega$ with parameter set $\omega > 0$, and
one class with proportion $1$ and ratio $\omega$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "One Ratio With
Homogeneous ω Across Lineages and Sites" (one $\omega$ ratio for all sites and lineages). -/
abbrev m0 : SiteModel where
  dim := 1
  K := 1
  space := {θ | 0 < θ 0}
  prop := fun _ _ => 1
  omega := fun θ _ => θ 0

/-- **Model M1a (nearly neutral).** Free parameters $(p_0, \omega_0)$ with $0 \le p_0 \le 1$ and
$0 < \omega_0 < 1$; two classes, $(p_0, \omega_0)$ and $(1 - p_0, 1)$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M1a). -/
abbrev m1a : SiteModel where
  dim := 2
  K := 2
  space := {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ 0 < θ 1 ∧ θ 1 < 1}
  prop := fun θ => ![θ 0, 1 - θ 0]
  omega := fun θ => ![θ 1, 1]

/-- **Model M2a (positive selection).** Free parameters $(p_0, p_1, \omega_0, \omega_2)$ with
$p_0, p_1 \ge 0$, $p_0 + p_1 \le 1$, $0 < \omega_0 < 1$ and $\omega_2 > 1$; three classes,
$(p_0, \omega_0)$, $(p_1, 1)$ and $(1 - p_0 - p_1, \omega_2)$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M2a). -/
abbrev m2a : SiteModel where
  dim := 4
  K := 3
  space := {θ | 0 ≤ θ 0 ∧ 0 ≤ θ 1 ∧ θ 0 + θ 1 ≤ 1 ∧ 0 < θ 2 ∧ θ 2 < 1 ∧ 1 < θ 3}
  prop := fun θ => ![θ 0, θ 1, 1 - θ 0 - θ 1]
  omega := fun θ => ![θ 2, 1, θ 3]

/-- **Model M7 (beta).** Free parameters $(p, q)$ with $p, q > 0$; `K` classes, the $k$-th with
proportion $1/K$ and ratio the $k$-th class median of $\mathrm{Beta}(p, q)$ (the quantile of
level $(2k + 1)/(2K)$, `classMedian`).

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7, 10 site classes). -/
abbrev m7 (K : ℕ) : SiteModel where
  dim := 2
  K := K
  space := {θ | 0 < θ 0 ∧ 0 < θ 1}
  prop := fun _ _ => 1 / K
  omega := fun θ => classMedian (betaMeasure (θ 0) (θ 1)) K

/-- **Model M8 (beta & ω).** Free parameters $(p_0, p, q, \omega_s)$ with $0 \le p_0 \le 1$,
$p, q > 0$ and $\omega_s > 1$; `K + 1` classes: for $k < K$ proportion $p_0 / K$ and ratio the
$k$-th class median of $\mathrm{Beta}(p, q)$, and a last class with proportion $1 - p_0$ and
ratio $\omega_s$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M8, 11 site classes). -/
abbrev m8 (K : ℕ) : SiteModel where
  dim := 4
  K := K + 1
  space := {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ 0 < θ 1 ∧ 0 < θ 2 ∧ 1 < θ 3}
  prop := fun θ => Fin.snoc (α := fun _ => ℝ) (fun _ => θ 0 / K) (1 - θ 0)
  omega := fun θ => Fin.snoc (α := fun _ => ℝ) (classMedian (betaMeasure (θ 1) (θ 2)) K) (θ 3)

variable {Lf ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

private theorem logLik_eq (M : SiteModel) (D : CodonModelData Lf ι α) (θ : Fin M.dim → ℝ) {n : ℕ}
    (X : Fin n → Lf → ι) : M.logLik D θ X = ∑ h, Real.log (M.siteLik D θ (X h)) := rfl

/-- **M0 is admissible.** For every $\omega > 0$, the one class of M0 has proportion $1$ and
ratio $\omega \ge 0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "One Ratio With
Homogeneous ω Across Lineages and Sites". -/
theorem isAdmissible_m0 : m0.IsAdmissible := by
  intro θ hθ
  refine ⟨fun _ => zero_le_one, by simp [m0], fun _ => le_of_lt hθ⟩

/-- **M1a is admissible.** For $0 \le p_0 \le 1$ and $0 < \omega_0 < 1$, the proportions
$p_0, 1 - p_0$ are nonnegative with sum $1$ and the ratios $\omega_0, 1$ are nonnegative.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M1a). -/
theorem isAdmissible_m1a : m1a.IsAdmissible := by
  rintro θ ⟨h0, h1, h2, -⟩
  refine ⟨fun k => ?_, by simp [m1a, Fin.sum_univ_two], fun k => ?_⟩
  · fin_cases k
    · simpa using h0
    · simpa using h1
  · fin_cases k
    · simpa using h2.le
    · simp

/-- **M2a is admissible.** For $p_0, p_1 \ge 0$ with $p_0 + p_1 \le 1$, $0 < \omega_0 < 1$ and
$\omega_2 > 1$, the proportions are nonnegative with sum $1$ and the ratios are nonnegative.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M2a). -/
theorem isAdmissible_m2a : m2a.IsAdmissible := by
  rintro θ ⟨h0, h1, h01, h2, -, h3⟩
  refine ⟨fun k => ?_, by simp [m2a, Fin.sum_univ_three], fun k => ?_⟩
  · fin_cases k <;> simp [m2a] <;> linarith
  · fin_cases k <;> simp [m2a] <;> linarith

/-- **M7 is admissible.** For $K > 0$ classes and $p, q > 0$, the proportions $1/K$ are
nonnegative with sum $1$ and the beta class medians are nonnegative.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7). -/
theorem isAdmissible_m7 {K : ℕ} (hK : 0 < K) : (m7 K).IsAdmissible := by
  rintro θ ⟨hp, hq⟩
  refine ⟨fun _ => by positivity, ?_, fun k => (classMedian_betaMeasure_mem_Icc hp hq k).1⟩
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp [m7, hK']

/-- **M8 is admissible.** For $K > 0$ classes, $0 \le p_0 \le 1$, $p, q > 0$ and
$\omega_s > 1$, the proportions $p_0/K$ and $1 - p_0$ are nonnegative with sum $1$ and the
ratios are nonnegative.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M8). -/
theorem isAdmissible_m8 {K : ℕ} (hK : 0 < K) : (m8 K).IsAdmissible := by
  rintro θ ⟨h0, h1, hp, hq, hs⟩
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · induction k using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; linarith
    | cast j => simp only [Fin.snoc_castSucc]; positivity
  · simp only [m8, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · induction k using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; linarith
    | cast j => simp only [Fin.snoc_castSucc]; exact (classMedian_betaMeasure_mem_Icc hp hq j).1

/-- **M1a is M2a with no positively selected class.** For every parameter vector
$(p_0, \omega_0)$ of M1a, codon model data and leaf codons $x$, the M2a site likelihood at
$(p_0, 1 - p_0, \omega_0, 2)$, whose class $p_2 = 0$, equals the M1a site likelihood.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M1a vs. M2a). -/
theorem siteLik_m2a_extend (D : CodonModelData Lf ι α) (θ : Fin 2 → ℝ) (x : Lf → ι) :
    m2a.siteLik D ![θ 0, 1 - θ 0, θ 1, 2] x = m1a.siteLik D θ x := by
  simp [SiteModel.siteLik, mixtureLik, m1a, m2a, Fin.sum_univ_three, Fin.sum_univ_two]

/-- **M7 is M8 with all sites in the beta classes.** For $K$ classes, every parameter vector
$(p, q)$ of M7, codon model data and leaf codons $x$, the M8 site likelihood at $(1, p, q, 2)$,
whose last class has proportion $0$, equals the M7 site likelihood.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M7 vs. M8). -/
theorem siteLik_m8_extend (K : ℕ) (D : CodonModelData Lf ι α) (θ : Fin 2 → ℝ) (x : Lf → ι) :
    (m8 K).siteLik D ![1, θ 0, θ 1, 2] x = (m7 K).siteLik D θ x := by
  simp only [SiteModel.siteLik, m8, m7, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, sub_self, one_div]
  exact mixtureLik_snoc_zero _ _ _ _ x

/-- **M0 with ω ≤ 1 is a case of M1a.** For every ratio $0 < \omega \le 1$ there is a parameter
vector of M1a whose site likelihood equals the M0 site likelihood at $\omega$ for all codon model
data and all leaf codons.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites" (M0 and M1a compared with the LRT). -/
theorem exists_m1a_siteLik_eq_m0 {ω : ℝ} (h0 : 0 < ω) (h1 : ω ≤ 1) :
    ∃ θ ∈ m1a.space, ∀ (D : CodonModelData Lf ι α) (x : Lf → ι),
      m1a.siteLik D θ x = m0.siteLik D ![ω] x := by
  rcases h1.lt_or_eq with h | rfl
  · refine ⟨![1, ω], ⟨by norm_num, by norm_num, by simpa using h0, by simpa using h⟩,
      fun D x => ?_⟩
    simp [SiteModel.siteLik, mixtureLik, m0, m1a, Fin.sum_univ_two]
  · refine ⟨![0, 1 / 2], ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun D x => ?_⟩
    simp [SiteModel.siteLik, mixtureLik, m0, m1a, Fin.sum_univ_two]

/-- **The maximized log-likelihood of M2a is at least that of M1a.** For admissible codon model
data and every alignment, $\sup \ell_{\mathrm{M1a}} \le \sup \ell_{\mathrm{M2a}}$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", Table 3 (M1a vs. M2a). -/
theorem maxLogLik_m1a_le_m2a {D : CodonModelData Lf ι α} (hD : D.IsAdmissible) {n : ℕ}
    (X : Fin n → Lf → ι) : m1a.maxLogLik D X ≤ m2a.maxLogLik D X := by
  refine sSup_image_le_sSup_image_of_nested ⟨![1 / 2, 1 / 2], ?_⟩
    (SiteModel.bddAbove_logLik isAdmissible_m2a hD X) ?_
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rintro (θ : Fin 2 → ℝ) ⟨h0, h1, h2, h3⟩
    refine ⟨![θ 0, 1 - θ 0, θ 1, 2], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    · rw [logLik_eq, logLik_eq]
      simp only [siteLik_m2a_extend]

/-- **The maximized log-likelihood of M8 is at least that of M7.** For $K > 0$ classes,
admissible codon model data and every alignment,
$\sup \ell_{\mathrm{M7}} \le \sup \ell_{\mathrm{M8}}$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", Table 3 (M7 vs. M8). -/
theorem maxLogLik_m7_le_m8 {K : ℕ} (hK : 0 < K) {D : CodonModelData Lf ι α}
    (hD : D.IsAdmissible) {n : ℕ} (X : Fin n → Lf → ι) :
    (m7 K).maxLogLik D X ≤ (m8 K).maxLogLik D X := by
  refine sSup_image_le_sSup_image_of_nested ⟨![1, 1], ?_⟩
    (SiteModel.bddAbove_logLik (isAdmissible_m8 hK) hD X) ?_
  · exact ⟨by norm_num, by norm_num⟩
  · rintro (θ : Fin 2 → ℝ) ⟨hp, hq⟩
    refine ⟨![1, θ 0, θ 1, 2], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    · rw [logLik_eq, logLik_eq]
      simp only [siteLik_m8_extend]

/-- **The M1a–M2a likelihood ratio statistic is nonnegative.** For admissible codon model data
and every alignment, $2(\ell_{\mathrm{M2a}} - \ell_{\mathrm{M1a}}) \ge 0$ for the maximized
log-likelihoods.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", Table 3 (M1a vs. M2a). -/
theorem lrtStatistic_m1a_m2a_nonneg {D : CodonModelData Lf ι α} (hD : D.IsAdmissible) {n : ℕ}
    (X : Fin n → Lf → ι) : 0 ≤ lrtStatistic (m1a.maxLogLik D X) (m2a.maxLogLik D X) := by
  have := maxLogLik_m1a_le_m2a hD X
  rw [lrtStatistic]
  linarith

/-- **The M7–M8 likelihood ratio statistic is nonnegative.** For $K > 0$ classes, admissible
codon model data and every alignment, $2(\ell_{\mathrm{M8}} - \ell_{\mathrm{M7}}) \ge 0$ for the
maximized log-likelihoods.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, Protocol, "Site Models
With Heterogeneous ω Across Sites", Table 3 (M7 vs. M8). -/
theorem lrtStatistic_m7_m8_nonneg {K : ℕ} (hK : 0 < K) {D : CodonModelData Lf ι α}
    (hD : D.IsAdmissible) {n : ℕ} (X : Fin n → Lf → ι) :
    0 ≤ lrtStatistic ((m7 K).maxLogLik D X) ((m8 K).maxLogLik D X) := by
  have := maxLogLik_m7_le_m8 hK hD X
  rw [lrtStatistic]
  linarith

/-- **M1a has no positively selected class.** For every parameter vector of M1a, no class has a
positive proportion and a ratio $\omega > 1$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (the null model
allows no codons with $\omega > 1$), and Table 1. -/
theorem not_hasPositiveSelection_m1a {θ : Fin 2 → ℝ} (hθ : θ ∈ m1a.space) :
    ¬ m1a.HasPositiveSelection θ := by
  obtain ⟨-, -, -, h1⟩ := hθ
  rintro ⟨k, -, hk⟩
  fin_cases k
  · simp at hk
    linarith
  · simp at hk

/-- **M7 has no positively selected class.** For $K$ classes and every parameter vector
$(p, q)$ of M7, no class has a ratio $\omega > 1$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (the null model
allows no codons with $\omega > 1$), and Table 1. -/
theorem not_hasPositiveSelection_m7 {K : ℕ} {θ : Fin 2 → ℝ} (hθ : θ ∈ (m7 K).space) :
    ¬ (m7 K).HasPositiveSelection θ := by
  obtain ⟨hp, hq⟩ := hθ
  rintro ⟨k, -, hk⟩
  exact absurd (classMedian_betaMeasure_mem_Icc hp hq k).2 (not_le.2 hk)

/-- **When M2a has a positively selected class.** For every parameter vector
$(p_0, p_1, \omega_0, \omega_2)$ of M2a, some class has a positive proportion and a ratio
$\omega > 1$ exactly when $p_0 + p_1 < 1$, that is $p_2 > 0$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M2a). -/
theorem hasPositiveSelection_m2a_iff {θ : Fin 4 → ℝ} (hθ : θ ∈ m2a.space) :
    m2a.HasPositiveSelection θ ↔ θ 0 + θ 1 < 1 := by
  obtain ⟨-, -, -, -, h2, h3⟩ := hθ
  constructor
  · rintro ⟨k, hp, hk⟩
    fin_cases k <;> simp [m2a] at hp hk <;> linarith
  · intro h
    exact ⟨(2 : Fin 3), by simp; linarith, by simpa using h3⟩

/-- **When M8 has a positively selected class.** For $K$ classes and every parameter vector
$(p_0, p, q, \omega_s)$ of M8, some class has a positive proportion and a ratio $\omega > 1$
exactly when $p_0 < 1$.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", Table 1 (M8). -/
theorem hasPositiveSelection_m8_iff {K : ℕ} {θ : Fin 4 → ℝ} (hθ : θ ∈ (m8 K).space) :
    (m8 K).HasPositiveSelection θ ↔ θ 0 < 1 := by
  obtain ⟨-, -, hp, hq, hs⟩ := hθ
  constructor
  · rintro ⟨k, hpk, hωk⟩
    induction k using Fin.lastCases with
    | last => simp only [Fin.snoc_last] at hpk; linarith
    | cast j =>
      simp only [Fin.snoc_castSucc] at hωk
      linarith [(classMedian_betaMeasure_mem_Icc hp hq j).2]
  · intro h
    exact ⟨Fin.last K, by simp only [Fin.snoc_last]; linarith,
      by simp only [Fin.snoc_last]; exact hs⟩

/-- **The M1a–M2a test.** It has $2$ degrees of freedom and, for every level $0 < \alpha < 1$,
rejects M1a in favour of M2a exactly when $e^{\ell_0 - \ell_1} < \alpha$, with $\ell_0$ and
$\ell_1$ the maximized log-likelihoods of M1a and M2a.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (M1a has 2 free
parameters and M2a has 4, so the degree of freedom is 2). -/
theorem lrtRejects_m1a_m2a_iff (D : CodonModelData Lf ι α) {n : ℕ} (X : Fin n → Lf → ι)
    {α' : ℝ} (hα : α' ∈ Ioo (0 : ℝ) 1) :
    LRTRejects m1a m2a D X α' ↔ exp (m1a.maxLogLik D X - m2a.maxLogLik D X) < α' :=
  chiSquareLRTRejects_two_iff hα

/-- **The M7–M8 test.** For $K$ classes it has $2$ degrees of freedom and, for every level
$0 < \alpha < 1$, rejects M7 in favour of M8 exactly when $e^{\ell_0 - \ell_1} < \alpha$, with
$\ell_0$ and $\ell_1$ the maximized log-likelihoods of M7 and M8.

Source: S. Álvarez-Carretero, P. Kapli and Z. Yang, *Beginner's Guide on the Use of PAML to Detect
Positive Selection*, Molecular Biology and Evolution 40(4) (2023) msad041, section "Detection of
Adaptive Molecular Evolution Under Models of Codon Substitution", third paragraph (the M7-M8
comparison also has 2 degrees of freedom), and Table 1. -/
theorem lrtRejects_m7_m8_iff (K : ℕ) (D : CodonModelData Lf ι α) {n : ℕ} (X : Fin n → Lf → ι)
    {α' : ℝ} (hα : α' ∈ Ioo (0 : ℝ) 1) :
    LRTRejects (m7 K) (m8 K) D X α' ↔
      exp ((m7 K).maxLogLik D X - (m8 K).maxLogLik D X) < α' :=
  chiSquareLRTRejects_two_iff hα

end

end

end Domains.Biology.Phylogenetics.SiteModelLRT
