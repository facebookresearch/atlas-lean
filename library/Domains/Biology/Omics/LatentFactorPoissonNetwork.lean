/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.PoissonMarkovNetwork
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Probability.Statistics.ElasticNet
import Mathlib.Algebra.Order.Star.Real
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.Statistics.GLM.CountData.ExactTest

/-!
# Latent-factor Poisson neighbourhood regression

Žitnik and Zupan's Poisson model for gene network inference (FuseNet) fits, for each gene `s`, a
Poisson log-linear regression of its count `X_s` on the other genes, with the edge weights
written through latent factors: gene `s` has a factor `u_s ∈ ℝ^r` (the column `s` of
`U : Matrix (Fin r) V ℝ`), `W ∈ ℝ^{r×r}` models the interactions of the latent components, and
`θ_st = u_sᵀ Wᵀ W u_t`.

* `edgeWeights U W`: the matrix `(u_sᵀ Wᵀ W u_t)_{s,t}`. `edgeWeights_gram`: it equals
  `(W U)ᵀ (W U)`, so it is symmetric and positive semidefinite, of rank at most `r`.
* `nodeLaw θ U W s x`: the model's law of `X_s` given the other counts `x_t`, Poisson with mean
  `exp(θ_s + ∑_{t ≠ s} θ_st x_t)`. `nodeLaw_poisson`: its masses `μ^k e^{-μ} / k!` and its
  mean `μ`.
* `neighbourhood`, `edgeSet`: the estimated neighbourhoods `N̂(s) = {t ≠ s : θ_st ≠ 0}` and
  network `Ê = ⋃_s {(s, t) : t ∈ N̂(s)}`. `edgeSet_symm`: the weights, the network and the
  effect of one count on another gene's Poisson mean are symmetric.
* `nodeLoss`, `objective`: the nodewise negative conditional log-likelihoods and the penalized
  objective `∑_s ℓ_s + α (Reg U + Reg W)`, with the elastic-net penalty `elasticNetPenalty`
  on the columns. `objective_eq`: for every `(U, W)` it is a sum of univariate Poisson
  regression losses.
* `latentPoisson_joint`, `latentPoisson_markovGraph`: through the Poisson Markov network
  (`Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork`), the node laws are the
  conditionals of a law on `ℕ^V` iff `θ_st ≤ 0` for all `s ≠ t`; that law is then unique, and
  its Markov graph is `{(s, t) : θ_st ≠ 0}`. `latentPoisson_positive_weights`: the
  factorization allows positive weights, and two genes with `θ_12 = 1` and zero intercepts
  have weights `e^{n²} / (n!)²` at `(n, n)`, which tend to infinity.

## References

* M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
  *Bioinformatics* 31(12) (2015), i230–i239, Sections 3.1–3.4.
* E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
  models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology Matrix
open Cslib.MachineLearning.GraphicalModels
open Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork
open MathlibExt.Probability.Statistics.ElasticNet
open scoped NNReal ENNReal Nat

namespace Domains.Biology.Omics.LatentFactorPoissonNetwork

variable {V : Type*} {r : ℕ}

section Model

variable [Fintype V] [DecidableEq V]

/-- **Edge weights of the latent-factor Poisson model.** For latent factors
`U : Matrix (Fin r) V ℝ`, whose column `u_s` is the factor of gene `s`, and a matrix
`W : Matrix (Fin r) (Fin r) ℝ` of interactions between the `r` latent components, the
`V × V` matrix with entries `θ_st = u_sᵀ Wᵀ W u_t`. The entries are given by the same formula
for `t = s`; the model uses only those with `t ≠ s`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.3, Eq. (6). -/
def edgeWeights (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) : Matrix V V ℝ :=
  Matrix.of fun s t => Uᵀ s ⬝ᵥ ((Wᵀ * W) *ᵥ Uᵀ t)

/-- **Latent-factor Poisson neighbourhood model.** Let `V` be a finite set of genes, `r : ℕ` a
rank, `θ : V → ℝ` intercepts, `U : Matrix (Fin r) V ℝ` the latent factors (column `u_s` for gene
`s`) and `W : Matrix (Fin r) (Fin r) ℝ`. For a gene `s` and counts `x : V → ℕ`, the model's law of
`X_s` given `X_t = x_t` for `t ≠ s` is the Poisson law (`poissonMeasure`) with mean

$$\exp\Big(\theta_s + \sum_{t \ne s} \theta_{st} x_t\Big), \qquad
  \theta_{st} = u_s^{\top} W^{\top} W u_t \ (\texttt{edgeWeights}).$$

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.3, Eq. (6), whose intercept, written `u_s`
there, is the node weight `θ_s` of its Eq. (4). -/
noncomputable def nodeLaw (θ : V → ℝ) (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ)
    (s : V) (x : V → ℕ) : Measure ℕ :=
  poissonMeasure (condMean θ (edgeWeights U W) s x)

/-- **Estimated neighbourhood in the latent-factor Poisson model.** For latent factors `U` and
`W`, the neighbourhood of a gene `s` is the set of genes `t ≠ s` with `u_sᵀ Wᵀ W u_t ≠ 0`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.4. -/
noncomputable def neighbourhood (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) (s : V) :
    Finset V :=
  {t | t ≠ s ∧ edgeWeights U W s t ≠ 0}

/-- **Estimated network of the latent-factor Poisson model.** For latent factors `U` and `W`,
the set `⋃_s {(s, t) : t ∈ N̂(s)}` of ordered pairs of genes, `N̂(s)` the estimated
neighbourhood of `s` (`neighbourhood`).

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.2, Eq. (5). -/
noncomputable def edgeSet (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) : Set (V × V) :=
  ⋃ s, (fun t => (s, t)) '' (neighbourhood U W s : Set V)

/-- **Nodewise loss of the latent-factor Poisson model.** For observations
`x : Fin n → V → ℕ` and a gene `s`, the average negative conditional log-likelihood

$$\ell_s = -\frac{1}{n} \sum_{i} \log P\big(X_s = x^{(i)}_s \mid X_t = x^{(i)}_t,\ t \ne s\big),$$

where `P(X_s = k | …)` is the mass of `k` under the model's node law (`nodeLaw`). For `n = 0`
the factor `1 / n` is `0`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.4, Eq. (9). -/
noncomputable def nodeLoss (θ : V → ℝ) (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ)
    (s : V) {n : ℕ} (x : Fin n → V → ℕ) : ℝ :=
  -(1 / n : ℝ) * ∑ i, Real.log ((nodeLaw θ U W s (x i)).real {x i s})

/-- **Penalized objective of the latent-factor Poisson model.** For observations
`x : Fin n → V → ℕ`, a penalty weight `α` and a mixing weight `λ`, the value at `(U, W)` of

$$\sum_{s \in V} \ell_s(U, W) + \alpha\big(\mathrm{Reg}(U) + \mathrm{Reg}(W)\big),$$

where `ℓ_s` is the nodewise loss (`nodeLoss`) and `Reg` sums over the columns `a_j` of a
matrix the elastic-net penalty `((1 - λ)/2) ‖a_j‖² + λ ‖a_j‖₁` (`elasticNetPenalty`).

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.4, Eq. (8), with the elastic-net penalty of
H. Zou and T. Hastie, "Regularization and variable selection via the elastic net", *Journal of the
Royal Statistical Society: Series B* 67 (2005), 301–320, which the source names, summed over the
columns. The source's display `Reg(U) = (1 − λ)½‖U‖²_{2,1} + λ‖U‖_{1,1}`, with
`‖U‖_{2,1} = ∑_s ‖u_s‖²₂`, read literally, squares a sum of squares. -/
noncomputable def objective (θ : V → ℝ) (α lam : ℝ) {n : ℕ} (x : Fin n → V → ℕ)
    (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ s, nodeLoss θ U W s x +
    α * (∑ s, elasticNetPenalty lam (Uᵀ s) + ∑ j, elasticNetPenalty lam (Wᵀ j))

/-! ### The edge weights -/

omit [Fintype V] [DecidableEq V] in
theorem edgeWeights_eq_gram (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    edgeWeights U W = (W * U)ᵀ * (W * U) := by
  have h : (W * U)ᵀ * (W * U) = Uᵀ * (Wᵀ * W) * U := by
    rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h]
  ext s t
  rw [mul_mul_apply, edgeWeights, of_apply]

omit [Fintype V] [DecidableEq V] in
theorem edgeWeights_apply (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) (s t : V) :
    edgeWeights U W s t = Uᵀ s ⬝ᵥ ((Wᵀ * W) *ᵥ Uᵀ t) := rfl

omit [DecidableEq V] in
/-- **Gram form of the latent-factor Poisson edge weights.** Let `V` be a finite set of genes,
`U : Matrix (Fin r) V ℝ` the latent factors (column `u_s` for gene `s`) and
`W : Matrix (Fin r) (Fin r) ℝ`. The matrix `Θ` of edge weights `θ_st = u_sᵀ Wᵀ W u_t`
(`edgeWeights`, all `s, t` included) equals `(W U)ᵀ (W U)`; it is symmetric (`θ_st = θ_ts`),
positive semidefinite, and of rank at most `r`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.3 (the symmetry of the pairwise weights of
Eq. (6)). -/
theorem edgeWeights_gram (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    edgeWeights U W = (W * U)ᵀ * (W * U) ∧ (edgeWeights U W).IsSymm ∧
      (edgeWeights U W).PosSemidef ∧ (edgeWeights U W).rank ≤ r := by
  classical
  have h := edgeWeights_eq_gram U W
  have hpsd : ((W * U)ᵀ * (W * U)).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self (W * U)
  refine ⟨h, ?_, h ▸ hpsd, ?_⟩
  · rw [h]; exact isSymm_transpose_mul_self (W * U)
  · rw [h]
    exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans (Fintype.card_fin r).le)

omit [Fintype V] [DecidableEq V] in
theorem edgeWeights_symm (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) (s t : V) :
    edgeWeights U W s t = edgeWeights U W t s := by
  rw [edgeWeights_eq_gram]
  exact (isSymm_transpose_mul_self (W * U)).apply t s

omit [Fintype V] [DecidableEq V] in
theorem edgeWeights_isSymm (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    (edgeWeights U W).IsSymm := by
  rw [edgeWeights_eq_gram]; exact isSymm_transpose_mul_self (W * U)

/-! ### The node laws and the losses -/

/-- **Poisson node laws of the latent-factor model.** Let `V` be a finite set of genes,
`θ : V → ℝ`, `U : Matrix (Fin r) V ℝ`, `W : Matrix (Fin r) (Fin r) ℝ`, `s` a gene and `x : V → ℕ`
counts, and let `μ = exp(θ_s + ∑_{t ≠ s} θ_st x_t)` with `θ_st = u_sᵀ Wᵀ W u_t`. The model's node
law of `X_s` (`nodeLaw`) is a probability measure on `ℕ` with `P(X_s = k) = μ^k e^{-μ} / k!` for
every `k`, and its mean is `μ`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.3: the node law of Eq. (6) and the univariate
Poisson mass function `P(X = x) = λ^x exp(−λ)/x!`, with `λ = exp(θ_s + ∑_{t ≠ s} θ_st X_t)`, given
before Eq. (7). That the mean of `Po(μ)` is `μ` is
`ProbabilityTheory.integral_natCast_poissonMeasure`. -/
theorem nodeLaw_poisson (θ : V → ℝ) (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ)
    (s : V) (x : V → ℕ) :
    IsProbabilityMeasure (nodeLaw θ U W s x) ∧
      (∀ k : ℕ, (nodeLaw θ U W s x).real {k} =
        Real.exp (θ s + ∑ t ∈ univ.erase s, edgeWeights U W s t * x t) ^ k *
          Real.exp (-Real.exp (θ s + ∑ t ∈ univ.erase s, edgeWeights U W s t * x t)) /
            (k ! : ℝ)) ∧
      ∫ n, (n : ℝ) ∂(nodeLaw θ U W s x) =
        Real.exp (θ s + ∑ t ∈ univ.erase s, edgeWeights U W s t * x t) := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (poissonMeasure _)), fun k => ?_, ?_⟩
  · rw [nodeLaw, poissonMeasure_real_singleton, coe_condMean]
    ring
  · rw [nodeLaw, integral_natCast_poissonMeasure, coe_condMean]

/-- **Nodewise Poisson losses of the latent-factor model.** Let `V` be a finite set of genes,
`θ : V → ℝ`, `α, λ : ℝ`, observations `x : Fin n → V → ℕ`, and latent factors `U`, `W`. Write
`η_{s,i} = θ_s + ∑_{t ≠ s} θ_st x^{(i)}_t` with `θ_st = u_sᵀ Wᵀ W u_t`. For every `(U, W)`, each
conditional probability `P(X_s = x^{(i)}_s | X_t = x^{(i)}_t, t ≠ s)` of the model is positive,
and the penalized objective (`objective`) is the sum over genes of the univariate Poisson
regression losses plus the penalty:

$$\sum_{s} \frac{1}{n} \sum_{i} \big(e^{\eta_{s,i}} - x^{(i)}_s \eta_{s,i} + \log x^{(i)}_s!\big)
  + \alpha\big(\mathrm{Reg}(U) + \mathrm{Reg}(W)\big).$$

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.4, Eqs. (8) and (9) (with the node-wise terms
`θ_s` kept). -/
theorem objective_eq (θ : V → ℝ) (α lam : ℝ) {n : ℕ} (x : Fin n → V → ℕ)
    (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    (∀ s i, 0 < (nodeLaw θ U W s (x i)).real {x i s}) ∧
      objective θ α lam x U W =
        ∑ s, (1 / n : ℝ) * ∑ i,
            (Real.exp (θ s + ∑ t ∈ univ.erase s, edgeWeights U W s t * x i t) -
              x i s * (θ s + ∑ t ∈ univ.erase s, edgeWeights U W s t * x i t) +
              Real.log ((x i s)! : ℝ)) +
          α * (∑ s, elasticNetPenalty lam (Uᵀ s) + ∑ j, elasticNetPenalty lam (Wᵀ j)) := by
  have hpos : ∀ s (y : V → ℕ), 0 < condMean θ (edgeWeights U W) s y := fun s y => by
    rw [← NNReal.coe_pos, coe_condMean]; exact Real.exp_pos _
  refine ⟨fun s i => poissonMeasure_real_singleton_pos _ (hpos s (x i)), ?_⟩
  rw [objective]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [nodeLoss, neg_mul_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nodeLaw, MathlibExt.Probability.Statistics.GLM.CountData.log_poissonMeasure_real_singleton
    (hpos s (x i)), coe_condMean, Real.log_exp]
  ring

/-! ### The estimated network -/

/-- **Symmetry of the latent-factor Poisson network estimate.** Let `V` be a finite set of genes
and `U`, `W` latent factors, with `θ_st = u_sᵀ Wᵀ W u_t`. Then
`θ_st = θ_ts`; `t ∈ N̂(s)` iff `s ∈ N̂(t)` (`neighbourhood`); `(s, t) ∈ Ê` iff `(t, s) ∈ Ê`
(`edgeSet`), and `(s, t) ∈ Ê` iff `s` and `t` are adjacent in `markovGraph Θ`, where
`Θ = (θ_st)` is the matrix of edge weights (`edgeWeights U W`): the graph of the pairs of distinct
genes with `θ_st ≠ 0`. Moreover, for intercepts `θ`, counts `x` and genes
`t ≠ s`, raising `x_t` by one multiplies the Poisson mean `exp(θ_s + ∑_{u ≠ s} θ_su x_u)` of
`X_s` by `exp θ_st`, which equals `exp θ_ts`, the factor by which raising `x_s` multiplies the
mean of `X_t`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Section 3.3 (the contribution of `X_t` to
`P(X_s | X_{V∖s})` is that of `X_s` to `P(X_t | X_{V∖t})`) and Section 3.4. -/
theorem edgeSet_symm (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    (∀ s t, edgeWeights U W s t = edgeWeights U W t s) ∧
      (∀ s t, t ∈ neighbourhood U W s ↔ s ∈ neighbourhood U W t) ∧
      (∀ s t, (s, t) ∈ edgeSet U W ↔ (t, s) ∈ edgeSet U W) ∧
      (∀ s t, (s, t) ∈ edgeSet U W ↔ (markovGraph (edgeWeights U W)).Adj s t) ∧
      ∀ (θ : V → ℝ) (x : V → ℕ) (s t : V) (k : ℕ), t ≠ s →
        (condMean θ (edgeWeights U W) s (update x t (k + 1)) : ℝ) =
          condMean θ (edgeWeights U W) s (update x t k) * Real.exp (edgeWeights U W s t) := by
  have hsym := edgeWeights_symm U W
  have hmem : ∀ s t, t ∈ neighbourhood U W s ↔ t ≠ s ∧ edgeWeights U W s t ≠ 0 := fun s t => by
    simp [neighbourhood]
  have hE : ∀ s t, (s, t) ∈ edgeSet U W ↔ t ∈ neighbourhood U W s := fun s t => by
    simp only [edgeSet, Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Prod.mk.injEq]
    constructor
    · rintro ⟨s', t', ht', rfl, rfl⟩; exact ht'
    · intro h; exact ⟨s, t, h, rfl, rfl⟩
  have hN : ∀ s t, t ∈ neighbourhood U W s ↔ s ∈ neighbourhood U W t := fun s t => by
    rw [hmem, hmem, hsym s t, ne_comm]
  refine ⟨hsym, hN, fun s t => by rw [hE, hE, hN], fun s t => ?_, ?_⟩
  · rw [hE, hmem, markovGraph_adj (edgeWeights_isSymm U W), ne_comm]
  · intro θ x s t k hts
    have ht : t ∈ univ.erase s := mem_erase.2 ⟨hts, mem_univ t⟩
    rw [coe_condMean, coe_condMean, ← Real.exp_add]
    congr 1
    rw [← Finset.add_sum_erase _ _ ht, ← Finset.add_sum_erase _ _ ht]
    have : ∑ u ∈ (univ.erase s).erase t, edgeWeights U W s u * (update x t (k + 1) u : ℝ) =
        ∑ u ∈ (univ.erase s).erase t, edgeWeights U W s u * (update x t k u : ℝ) :=
      Finset.sum_congr rfl fun u hu => by
        rw [update_of_ne (ne_of_mem_erase hu), update_of_ne (ne_of_mem_erase hu)]
    rw [this, update_self, update_self]
    push_cast
    ring

end Model

section Joint

variable [Fintype V] [LinearOrder V]

/-! ### The joint law -/

/-- **Joint law of the latent-factor Poisson model.** Let `V` be a finite linearly ordered set
of genes, `θ : V → ℝ` intercepts and `U`, `W` latent factors, with `θ_st = u_sᵀ Wᵀ W u_t`.
1. The weight `exp(∑_s θ_s x_s + ∑_{s<t} θ_st x_s x_t − ∑_s log x_s!)` of the Poisson Markov
   network (`weight`) is summable over `ℕ^V` iff `θ_st ≤ 0` for all `s ≠ t`.
2. Some probability mass function `P` on `ℕ^V` has the model's node laws as its conditionals —
   for every gene `s` and counts `x` whose event `{y | y t = x t for all t ≠ s}` has positive
   probability, the law of `X_s` under `P` conditioned on that event is `nodeLaw θ U W s x` —
   iff `θ_st ≤ 0` for all `s ≠ t`.
3. When the weight is summable, its normalization (`joint`) has the node laws as its
   conditionals, given every `x`, and it is the only such `P`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Sections 3.3–3.4, for the node laws only: the restriction
to `θ_st ≤ 0` is not theirs, as their Section 3.4 states that the node conditionals define a global
distribution, with no restriction. E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models
via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012),
Section 2: `A(θ) < ∞` implies `θ_st ≤ 0` for the Poisson graphical model, and Proposition 1, the
joint law that the node conditionals specify. -/
theorem latentPoisson_joint (θ : V → ℝ) (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    (Summable (weight θ (edgeWeights U W)) ↔ ∀ s t, s ≠ t → edgeWeights U W s t ≤ 0) ∧
      ((∃ P : PMF (V → ℕ), ∀ s x, P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 →
          (P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map (fun y => y s) = nodeLaw θ U W s x) ↔
        ∀ s t, s ≠ t → edgeWeights U W s t ≤ 0) ∧
      ∀ h : Summable (weight θ (edgeWeights U W)),
        (∀ s x, ((joint θ (edgeWeights U W) h).toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map
            (fun y => y s) = nodeLaw θ U W s x) ∧
        ∀ P : PMF (V → ℕ), (∀ s x, P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 →
            (P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map (fun y => y s) =
              nodeLaw θ U W s x) →
          P = joint θ (edgeWeights U W) h := by
  have hΘ := edgeWeights_isSymm U W
  refine ⟨summable_weight_iff_of_isSymm θ hΘ, exists_cond_eq_poissonMeasure_iff θ hΘ,
    fun h => ⟨fun s x => cond_map_eval_joint θ hΘ h s x, fun P hP => ?_⟩⟩
  obtain ⟨_, hP'⟩ := eq_joint_of_cond θ hΘ P hP
  exact hP'

/-- **Markov graph of the latent-factor Poisson model.** Let `V` be a finite linearly ordered
set of genes, `θ : V → ℝ` intercepts and `U`, `W` latent factors with `θ_st = u_sᵀ Wᵀ W u_t ≤ 0`
for all `s ≠ t`, and let `P` be the joint law of the Poisson Markov network with these weights
(`joint`). For distinct genes `s` and `t`, `X_s` and `X_t` are conditionally independent given
all other genes under `P` (`CondIndepGivenRest`) iff `θ_st = 0`. Hence `P` is pairwise Markov
with respect to a simple graph `G` (`PairwiseMarkovMeasure`) iff `markovGraph Θ ≤ G`, where
`Θ = (θ_st)` is the matrix of edge weights (`edgeWeights U W`) and `s` and `t` are adjacent in
`markovGraph Θ` iff `s ≠ t` and `θ_st ≠ 0`: the Markov graph of `P` is `{(s, t) : θ_st ≠ 0}`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
*Bioinformatics* 31(12) (2015), i230–i239, Sections 3.1.1 and 3.2, Eq. (4); E. Yang, P. Ravikumar,
G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural
Information Processing Systems* 25 (2012), Section 2, Eq. (9). -/
theorem latentPoisson_markovGraph (θ : V → ℝ) (U : Matrix (Fin r) V ℝ)
    (W : Matrix (Fin r) (Fin r) ℝ) (hneg : ∀ s t, s ≠ t → edgeWeights U W s t ≤ 0) :
    (∀ s t, s ≠ t → (CondIndepGivenRest (joint θ (edgeWeights U W)
        ((summable_weight_iff_of_isSymm θ (edgeWeights_isSymm U W)).2 hneg)).toMeasure s t ↔
          edgeWeights U W s t = 0)) ∧
      (∀ G : SimpleGraph V, PairwiseMarkovMeasure G (joint θ (edgeWeights U W)
        ((summable_weight_iff_of_isSymm θ (edgeWeights_isSymm U W)).2 hneg)).toMeasure ↔
          markovGraph (edgeWeights U W) ≤ G) ∧
      ∀ s t, (markovGraph (edgeWeights U W)).Adj s t ↔ s ≠ t ∧ edgeWeights U W s t ≠ 0 := by
  have hΘ := edgeWeights_isSymm U W
  exact ⟨fun s t hst => condIndepGivenRest_joint_iff θ hΘ _ hst,
    fun G => pairwiseMarkovMeasure_joint_iff θ hΘ _ G, fun s t => markovGraph_adj hΘ⟩

end Joint

variable (V) in
/-- **Positive edge weights in the latent-factor Poisson model.** The factorization allows
positive weights between distinct genes: for every type `V` of genes and every rank `r ≥ 1` there
are latent factors `U : Matrix (Fin r) V ℝ` and `W` with `θ_st = u_sᵀ Wᵀ W u_t = 1` for all genes
`s` and `t`. For two genes `0` and `1` (the genes `1` and `2` when numbered from `1`), latent
factors `U : Matrix (Fin r) (Fin 2) ℝ` and `W` with `θ_01 = 1`, and zero intercepts, give the
Poisson Markov network weight `e^{n²} / (n!)²` at the counts `(n, n)`; these weights tend to
infinity, so they do not tend to zero, and the weight is not summable.

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2 (normalizability
of the Poisson graphical model), for the latent-factor weights of M. Žitnik and B. Zupan, "Gene
network inference by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015),
i230–i239, Section 3.3. -/
theorem latentPoisson_positive_weights :
    (∀ r : ℕ, 0 < r → ∃ (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ),
      ∀ s t, edgeWeights U W s t = 1) ∧
      ∀ {r : ℕ} (U : Matrix (Fin r) (Fin 2) ℝ) (W : Matrix (Fin r) (Fin r) ℝ),
        edgeWeights U W 0 1 = 1 →
          (∀ n : ℕ, weight 0 (edgeWeights U W) ![n, n] =
            Real.exp ((n : ℝ) ^ 2) / (n ! : ℝ) ^ 2) ∧
          Tendsto (fun n : ℕ => weight 0 (edgeWeights U W) ![n, n]) atTop atTop ∧
          ¬ Summable (weight 0 (edgeWeights U W)) := by
  refine ⟨fun r hr => ?_, fun {r} U W hΘ => ?_⟩
  · refine ⟨Matrix.of fun i _ => if i = ⟨0, hr⟩ then 1 else 0, 1, fun s t => ?_⟩
    rw [edgeWeights_eq_gram, Matrix.one_mul, Matrix.mul_apply]
    simp
  · have hv : ∀ n : ℕ, (![n, n] : Fin 2 → ℕ) = update (update (0 : Fin 2 → ℕ) 0 n) 1 n :=
      fun n => by funext i; fin_cases i <;> simp
    have h01 : (0 : Fin 2) < 1 := Fin.zero_lt_one
    refine ⟨fun n => ?_, ?_, ?_⟩
    · rw [hv, weight_update_update_zero 0 _ h01, hΘ]
      simp [sq]
    · simp_rw [hv]
      exact tendsto_weight_update_update 0 _ h01 (by rw [hΘ]; exact one_pos)
    · rw [summable_weight_iff]
      intro h
      have := h 0 1 h01
      rw [hΘ] at this
      exact absurd this (by norm_num)


end Domains.Biology.Omics.LatentFactorPoissonNetwork
