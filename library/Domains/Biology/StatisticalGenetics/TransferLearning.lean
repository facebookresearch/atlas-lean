/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Transfer learning of polygenic scores

Transfer-learning polygenic scores (TL-PRS) start from source-population marker effects and
follow the coordinate gradient of the squared residual loss, updating all markers simultaneously,
with or without restricting the Gram matrix to LD blocks, and select the learning rate and the
number of steps by validation accuracy over a finite candidate set. This file defines the loss,
the updates and the selection, and proves `transferLearningUpdate` (the update recursions, their
agreement when the Gram matrix has no entries across LD blocks, the selection and the
summary-statistics and mixture forms).
-/

@[expose] public section

namespace WantedExt.Biology.TransferLearningWanted

open Matrix
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction

/-- Squared residual loss with the covariate effects held fixed. -/
noncomputable def squaredLoss {N M P : ℕ} (G : Matrix (Fin N) (Fin M) ℝ)
    (C : Matrix (Fin N) (Fin P) ℝ) (Y : Fin N → ℝ) (γ : Fin P → ℝ)
    (β : Fin M → ℝ) : ℝ :=
  ∑ i, (Y i - (G *ᵥ β) i - (C *ᵥ γ) i) ^ 2

/-- `β + α (s - H β - q)`: one simultaneous step with rate `α` from the cross products `s`, `H`
and `q` (in use `GᵀY`, `GᵀG` and `GᵀCγ`). -/
noncomputable def update {M : ℕ} (α : ℝ) (s : Fin M → ℝ)
    (H : Matrix (Fin M) (Fin M) ℝ) (q β : Fin M → ℝ) : Fin M → ℝ :=
  β + α • (s - H *ᵥ β - q)

/-- The `r`-fold iterate of `update α s H q` started at `βpre`, that is `r` full simultaneous
updates. -/
noncomputable def iterate {M : ℕ} (α : ℝ) (s : Fin M → ℝ)
    (H : Matrix (Fin M) (Fin M) ℝ) (q βpre : Fin M → ℝ) (r : ℕ) : Fin M → ℝ :=
  (update α s H q)^[r] βpre

/-- Retain Gram entries within each LD block. -/
def blockGram {M B : ℕ} (block : Fin M → Fin B)
    (H : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun j k => if block j = block k then H j k else 0

/-- Estimate the target Gram matrix by the reference-panel mean cross product,
scaled to the target sample size; the panel uses the same genotype coding. -/
noncomputable def referenceGram {M Rn : ℕ} (N : ℕ)
    (R : Matrix (Fin Rn) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ((N : ℝ) / Rn) • (Rᵀ * R)

/-- Choose a candidate with maximal supplied validation accuracy; ties are unspecified. -/
noncomputable def selectParameters {M : ℕ} (accuracy : (Fin M → ℝ) → ℝ)
    (fits : ℝ × ℕ → Fin M → ℝ) (candidates : Finset (ℝ × ℕ))
    (hCandidates : candidates.Nonempty) : ℝ × ℕ :=
  Classical.choose (Finset.exists_max_image candidates (fun p => accuracy (fits p)) hCandidates)

/-- The delivered TL-PRS effects are the fit at the validation-selected parameters. -/
noncomputable def selectedFit {M : ℕ} (accuracy : (Fin M → ℝ) → ℝ)
    (fits : ℝ × ℕ → Fin M → ℝ) (candidates : Finset (ℝ × ℕ))
    (hCandidates : candidates.Nonempty) : Fin M → ℝ :=
  fits (selectParameters accuracy fits candidates hCandidates)

/-- **The transfer-learning identities hold without the model hypotheses.** Let $N$, $M$, $P$,
$V$, $B$ and $R_n$ be natural numbers. Let $G$ be a real $N \times M$ genotype matrix, $C$ a real
$N \times P$ covariate matrix, $Y \in \mathbb{R}^N$ a phenotype vector, $\gamma \in \mathbb{R}^P$
covariate effects, $\beta_{\mathrm{pre}} \in \mathbb{R}^M$ initial effects and $b$ a map assigning
each of the $M$ markers to one of $B$ LD blocks. Write $s = G^{\top} Y$, $A = G^{\top} G$ and
$q = G^{\top} C \gamma$, and let $A^{b}$ be the matrix with entries $A_{jk}$ when $b(j) = b(k)$
and $0$ otherwise. For a rate $\alpha$, vectors $u, c \in \mathbb{R}^M$, a real $M \times M$
matrix $H$ and a start $\beta^{(0)}$, the iteration updates all markers at once by
$\beta^{(r+1)} = \beta^{(r)} + \alpha (u - H \beta^{(r)} - c)$. The full iteration uses $u = s$,
$H = A$ and $c = q$; the LD-block iteration uses $u = s$, $H = A^{b}$ and $c = q$; both start at
$\beta_{\mathrm{pre}}$.

For every $\beta \in \mathbb{R}^M$ and every marker $j$, the derivative of
$t \mapsto L(\beta_{j \leftarrow t})$ at $t = \beta_j$ is $-2 (s - A \beta - q)_j$, where
$L(\beta) = \sum_i (Y_i - (G \beta)_i - (C \gamma)_i)^2$ is the squared loss and
$\beta_{j \leftarrow t}$ is $\beta$ with its $j$-th entry replaced by $t$. For
every marker $j$, $s_j = A_{jj} \hat\beta_j$, where $\hat\beta_j = s_j / A_{jj}$ is the marginal
least-squares estimate, with the convention $x / 0 = 0$. The full iteration satisfies
$\beta^{(r+1)}_j = \beta^{(r)}_j + \alpha (G^{\top} (Y - G \beta^{(r)} - C \gamma))_j$, the
LD-block iteration satisfies
$\beta^{(r+1)}_j = \beta^{(r)}_j + \alpha (s_j - \sum_{b(k) = b(j)} A_{jk} \beta^{(r)}_k - q_j)$,
and the two agree when $A_{jk} = 0$ whenever $b(j) \ne b(k)$.

Let the candidates be a finite nonempty set of pairs $(\alpha, r)$ of a rate and a number of
steps, all with $\alpha > 0$, and let the validation accuracy of effects $\beta$ be
$a(C_{\mathrm{val}}, Y_{\mathrm{val}}, G_{\mathrm{val}} \beta)$ for a real function $a$ and
validation data $G_{\mathrm{val}}$ ($V \times M$), $C_{\mathrm{val}}$ ($V \times P$) and
$Y_{\mathrm{val}} \in \mathbb{R}^V$. For any $u$, $H$, $c$ and start, pick a candidate whose
iterate has maximal validation accuracy (ties unspecified). Then the picked pair is a candidate
with $\alpha > 0$, no candidate's iterate has a larger validation accuracy, and the delivered
effects $\beta_{\mathrm{TL}}$ are its iterate, with score $x \mapsto x \cdot \beta_{\mathrm{TL}}$.

For a real $R_n \times M$ reference panel $R$ and given $\tilde s, \tilde q \in \mathbb{R}^M$, the
summary-statistics iteration uses $u = \tilde s$, $c = \tilde q$ and the block restriction of
$(N / R_n) R^{\top} R$ for $H$, starts at $\beta_{\mathrm{pre}}$, satisfies the LD-block
recursion with these inputs, and equals the LD-block iteration when $\tilde s = s$,
$(N / R_n) R^{\top} R = A$ and $\tilde q = q$. For every real $\pi$ and
$\beta_1, \beta_2 \in \mathbb{R}^M$, the mixture
$\beta_\pi = \pi \beta_1 + (1 - \pi) \beta_2$ has score
$x \cdot \beta_\pi = \pi (x \cdot \beta_1) + (1 - \pi) (x \cdot \beta_2)$ for every
$x \in \mathbb{R}^M$, and the LD-block iteration from $\beta_\pi$ starts at $\beta_\pi$.

When $N = 0$, $s$, $q$ and $A$ vanish; when $R_n = 0$ the panel has no rows, so $R^{\top} R = 0$.
None of $N > 0$, $M > 0$, $V > 0$ and $R_n > 0$, no intercept column in $C$ or
$C_{\mathrm{val}}$, no model for $Y$ and no bound $0 \le \pi \le 1$ is needed.

Source: Derived here from the repository page [Transfer Learning Update](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/Biology/statistical-genetics/polygenic-scores/genomic-prediction-from-summary-statistics/transfer-learning-update.md), which credits
[Z. Zhao et al., *The construction of cross-population polygenic risk scores using transfer
learning* (Material and methods: "Polygenic risk score construction using single-ancestry GWAS
summary statistics", "Transfer learning (TL-PRS) using single-ancestry GWAS summary statistics",
"Combining multiple GWAS summary statistics from different ancestries" and "Analysis of SAS and
AFR samples in the UK Biobank")][zhao2022construction] (not read; unverified). -/
private theorem transferLearningUpdate_spec
    (N M P V B Rn : ℕ)
    (G : Matrix (Fin N) (Fin M) ℝ) (C : Matrix (Fin N) (Fin P) ℝ)
    (Y : Fin N → ℝ) (γ : Fin P → ℝ) (βpre : Fin M → ℝ)
    (block : Fin M → Fin B)
    (Gval : Matrix (Fin V) (Fin M) ℝ) (Cval : Matrix (Fin V) (Fin P) ℝ) (Yval : Fin V → ℝ)
    (validationAccuracy : Matrix (Fin V) (Fin P) ℝ →
      (Fin V → ℝ) → (Fin V → ℝ) → ℝ)
    (candidates : Finset (ℝ × ℕ)) (hCandidates : candidates.Nonempty)
    (hRates : ∀ p ∈ candidates, 0 < p.1)
    (targetCross covariateCross : Fin M → ℝ)
    (R : Matrix (Fin Rn) (Fin M) ℝ)
    (β₁ β₂ : Fin M → ℝ) (π : ℝ) :
    let s := Gᵀ *ᵥ Y
    let A := Gᵀ * G
    let q := Gᵀ *ᵥ (C *ᵥ γ)
    let Ablock := blockGram block A
    let Aref := referenceGram N R
    let full := fun α => iterate α s A q βpre
    let blocked := fun α => iterate α s Ablock q βpre
    let summary := fun α =>
      iterate α targetCross (blockGram block Aref) covariateCross βpre
    let mixed := π • β₁ + (1 - π) • β₂
    let accuracy := fun β : Fin M → ℝ =>
      validationAccuracy Cval Yval (Gval *ᵥ β)
    (∀ (β : Fin M → ℝ) (j : Fin M),
      HasDerivAt (fun t : ℝ => squaredLoss G C Y γ (Function.update β j t))
        (-2 * (s - A *ᵥ β - q) j) (β j)) ∧
    (s = gramDiag G *ᵥ marginalEstimate G Y) ∧
    (∀ α : ℝ, full α 0 = βpre ∧
      ∀ (r : ℕ) (j : Fin M),
        full α (r + 1) j = full α r j +
          α * (Gᵀ *ᵥ (Y - G *ᵥ full α r - C *ᵥ γ)) j) ∧
    (∀ α : ℝ, blocked α 0 = βpre ∧
      ∀ (r : ℕ) (j : Fin M),
        blocked α (r + 1) j = blocked α r j +
          α * (s j -
            (∑ k, if block j = block k then A j k * blocked α r k else 0) - q j)) ∧
    ((∀ (j k : Fin M), block j ≠ block k → A j k = 0) →
      ∀ (α : ℝ) (r : ℕ), blocked α r = full α r) ∧
    (∀ (s' : Fin M → ℝ) (H' : Matrix (Fin M) (Fin M) ℝ)
        (q' start : Fin M → ℝ),
      let fits := fun p : ℝ × ℕ => iterate p.1 s' H' q' start p.2
      let p := selectParameters accuracy fits candidates hCandidates
      let βTL := selectedFit accuracy fits candidates hCandidates
      let PRSTL := fun x : Fin M → ℝ => dotProduct x βTL
      p ∈ candidates ∧ 0 < p.1 ∧
        (∀ p' ∈ candidates, accuracy (fits p') ≤ accuracy βTL) ∧
        βTL = iterate p.1 s' H' q' start p.2 ∧
        (∀ x : Fin M → ℝ,
          PRSTL x = dotProduct x (iterate p.1 s' H' q' start p.2))) ∧
    (∀ α : ℝ, summary α 0 = βpre ∧
      ∀ (r : ℕ) (j : Fin M),
        summary α (r + 1) j = summary α r j +
          α * (targetCross j -
            (∑ k, if block j = block k then Aref j k * summary α r k else 0) -
            covariateCross j)) ∧
    ((targetCross = s ∧ Aref = A ∧ covariateCross = q) →
      ∀ (α : ℝ) (r : ℕ), summary α r = blocked α r) ∧
    ((∀ x : Fin M → ℝ,
      dotProduct x mixed = π * dotProduct x β₁ + (1 - π) * dotProduct x β₂) ∧
      ∀ α : ℝ, iterate α s Ablock q mixed 0 = mixed) := by
  intro s A q Ablock Aref full blocked summary mixed accuracy
  -- The cross products in residual form.
  have hres : ∀ β : Fin M → ℝ, s - A *ᵥ β - q = Gᵀ *ᵥ (Y - G *ᵥ β - C *ᵥ γ) := by
    intro β
    simp only [s, A, q, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  -- Entries of a block-restricted Gram matrix applied to a vector.
  have hblock : ∀ (H : Matrix (Fin M) (Fin M) ℝ) (β : Fin M → ℝ) (j : Fin M),
      (blockGram block H *ᵥ β) j = ∑ k, if block j = block k then H j k * β k else 0 := by
    intro H β j
    simp only [Matrix.mulVec, dotProduct, blockGram, ite_mul, zero_mul]
  -- One step of `iterate`.
  have hstep : ∀ (α : ℝ) (s' : Fin M → ℝ) (H : Matrix (Fin M) (Fin M) ℝ) (q' start : Fin M → ℝ)
      (r : ℕ) (j : Fin M), iterate α s' H q' start (r + 1) j =
        iterate α s' H q' start r j + α * (s' - H *ᵥ iterate α s' H q' start r - q') j := by
    intro α s' H q' start r j
    simp only [iterate, Function.iterate_succ_apply', update, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The coordinate derivative of the squared loss.
    intro β j
    have hupd : ∀ (t : ℝ) (i : Fin N),
        (G *ᵥ Function.update β j t) i = (G *ᵥ β) i + G i j * (t - β j) := by
      intro t i
      have h : ∀ k, Function.update β j t k = β k + if k = j then t - β j else 0 := by
        intro k
        by_cases hk : k = j
        · subst hk
          simp
        · simp [hk]
      simp only [Matrix.mulVec, dotProduct, h, mul_add, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hfun : (fun t : ℝ => squaredLoss G C Y γ (Function.update β j t)) =
        fun t => ∑ i, ((Y i - (G *ᵥ β) i - (C *ᵥ γ) i) - G i j * (t - β j)) ^ 2 := by
      funext t
      simp only [squaredLoss, hupd]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hfun]
    have hder : HasDerivAt
        (fun t : ℝ => ∑ i, ((Y i - (G *ᵥ β) i - (C *ᵥ γ) i) - G i j * (t - β j)) ^ 2)
        (∑ i, 2 * ((Y i - (G *ᵥ β) i - (C *ᵥ γ) i) - G i j * (β j - β j)) * -G i j) (β j) := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => G i j * (t - β j)) (G i j * 1) (β j) :=
        ((hasDerivAt_id (β j)).sub_const (β j)).const_mul (G i j)
      have h2 := (h1.const_sub (Y i - (G *ᵥ β) i - (C *ᵥ γ) i)).pow 2
      refine h2.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    refine hder.congr_deriv ?_
    rw [hres]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, sub_self,
      mul_zero, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · exact transpose_mulVec_eq_gramDiag_mulVec G Y
  · intro α
    refine ⟨rfl, fun r j => ?_⟩
    change iterate α s A q βpre (r + 1) j = _
    rw [hstep, hres]
  · intro α
    refine ⟨rfl, fun r j => ?_⟩
    change iterate α s Ablock q βpre (r + 1) j = _
    rw [hstep]
    simp only [Pi.sub_apply, Ablock, hblock]
    rfl
  · intro hA α r
    have hAb : Ablock = A := by
      ext j k
      simp only [Ablock, blockGram]
      split_ifs with h
      · rfl
      · exact (hA j k h).symm
    change iterate α s Ablock q βpre r = iterate α s A q βpre r
    rw [hAb]
  · intro s' H' q' start fits p βTL PRSTL
    have hspec := Classical.choose_spec
      (Finset.exists_max_image candidates (fun p => accuracy (fits p)) hCandidates)
    exact ⟨hspec.1, hRates _ hspec.1, fun p' hp' => hspec.2 p' hp', rfl, fun x => rfl⟩
  · intro α
    refine ⟨rfl, fun r j => ?_⟩
    change iterate α targetCross (blockGram block Aref) covariateCross βpre (r + 1) j = _
    rw [hstep]
    simp only [Pi.sub_apply, hblock]
    rfl
  · rintro ⟨h1, h2, h3⟩ α r
    change iterate α targetCross (blockGram block Aref) covariateCross βpre r =
      iterate α s Ablock q βpre r
    rw [h1, h2, h3]
  · refine ⟨fun x => ?_, fun α => rfl⟩
    simp only [mixed, dotProduct_add, dotProduct_smul, smul_eq_mul]

-- Derived from `transferLearningUpdate_spec`, which needs neither the positivity of the sample
-- sizes and the marker count, the intercept columns, the phenotype model nor `π ∈ [0, 1]`.
set_option linter.unusedVariables false in
/-- TL-PRS starts from source-population effects and follows the squared-residual
coordinate gradient, with covariate effects fixed. Each iteration updates all markers
simultaneously. LD-block updates retain only within-block Gram entries and agree with
the full update when the cross-block entries vanish, including the one-block case.
A positive learning rate and a finite stopping count are selected by maximizing
validation prediction accuracy over a finite nonempty candidate set. The supplied
`validationAccuracy Cval Yval predictions` represents the source's predicted R²;
its covariate-adjustment and evaluation procedure are left abstract. It is distinct
from the squared training loss and from the population-moment quantity
`PRSModel.accuracySq`. The delivered effects `selectedFit` are the iterate at the
selected pair, and the delivered score is their dot product with the genotypes.
Ties are unspecified. Early stopping does not assert a global training-loss minimum.

In summary-statistics mode, `targetCross` estimates $G^{\top}Y$ from target-population GWAS,
`R` is a reference panel of the target ancestry, and `covariateCross` supplies the
covariate adjustment in cross-product form. These inputs must use matching scales and
genotype coding. Their exact-statistics specialization recovers the block update;
no statistical accuracy guarantee for the estimates is asserted. Two ordinary source
effect vectors may be mixed with a weight in $[0, 1]$, either to form a score directly
or to initialize the same iteration. Sample sizes and marker counts are positive;
the finite nonempty validation candidate set makes parameter selection explicit.

Source: Z. Zhao et al., "The construction of cross-population polygenic risk scores
using transfer learning", American Journal of Human Genetics 109 (2022),
DOI 10.1016/j.ajhg.2022.09.010 (PMC9674947), Material and methods: "Polygenic risk score
construction using single-ancestry GWAS summary statistics" (the score), "Transfer
learning (TL-PRS) using single-ancestry GWAS summary statistics" (the model, the squared
loss, Equation 1 with initial value `βpre`, LD blocks, early stopping, the learning rate
and number of iterations chosen by validation prediction accuracy over a small grid, and
$G^{\top}Y$ from target summary statistics with $G^{\top}G$ from a target-ancestry reference panel),
"Combining multiple GWAS summary statistics from different ancestries" (the mixture with
weight in $[0, 1]$, also as initial value) and "Analysis of SAS and AFR samples in the UK
Biobank" (R² adjusted for age, sex and the top four principal components). The agreement
of the LD-block update with the full update when the cross-block entries vanish, and the
exact-statistics recovery of the block update, are derived here; the source does not
state them. -/
@[nolint unusedArguments]
public theorem transferLearningUpdate
    (N M P V B Rn : ℕ) (hN : 0 < N) (hM : 0 < M) (hV : 0 < V) (hRn : 0 < Rn)
    (G : Matrix (Fin N) (Fin M) ℝ) (C : Matrix (Fin N) (Fin P) ℝ)
    (Y ε : Fin N → ℝ) (γ : Fin P → ℝ)
    (βpre βtrue τ : Fin M → ℝ)
    (intercept : Fin P) (hIntercept : ∀ i, C i intercept = 1)
    (hTransfer : βtrue = βpre + τ)
    (hPhenotype : Y = G *ᵥ βtrue + C *ᵥ γ + ε)
    (block : Fin M → Fin B)
    (Gval : Matrix (Fin V) (Fin M) ℝ) (Cval : Matrix (Fin V) (Fin P) ℝ)
    (Yval : Fin V → ℝ) (hValIntercept : ∀ i, Cval i intercept = 1)
    (validationAccuracy : Matrix (Fin V) (Fin P) ℝ →
      (Fin V → ℝ) → (Fin V → ℝ) → ℝ)
    (candidates : Finset (ℝ × ℕ)) (hCandidates : candidates.Nonempty)
    (hRates : ∀ p ∈ candidates, 0 < p.1)
    (targetCross covariateCross : Fin M → ℝ)
    (R : Matrix (Fin Rn) (Fin M) ℝ)
    (β₁ β₂ : Fin M → ℝ) (π : ℝ) (hπ : π ∈ Set.Icc (0 : ℝ) 1) :
    let s := Gᵀ *ᵥ Y
    let A := Gᵀ * G
    let q := Gᵀ *ᵥ (C *ᵥ γ)
    let Ablock := blockGram block A
    let Aref := referenceGram N R
    let full := fun α => iterate α s A q βpre
    let blocked := fun α => iterate α s Ablock q βpre
    let summary := fun α =>
      iterate α targetCross (blockGram block Aref) covariateCross βpre
    let mixed := π • β₁ + (1 - π) • β₂
    let accuracy := fun β : Fin M → ℝ =>
      validationAccuracy Cval Yval (Gval *ᵥ β)
    (∀ (β : Fin M → ℝ) (j : Fin M),
      HasDerivAt (fun t : ℝ => squaredLoss G C Y γ (Function.update β j t))
        (-2 * (s - A *ᵥ β - q) j) (β j)) ∧
    (s = gramDiag G *ᵥ marginalEstimate G Y) ∧
    (∀ α : ℝ, full α 0 = βpre ∧
      ∀ (r : ℕ) (j : Fin M),
        full α (r + 1) j = full α r j +
          α * (Gᵀ *ᵥ (Y - G *ᵥ full α r - C *ᵥ γ)) j) ∧
    (∀ α : ℝ, blocked α 0 = βpre ∧
      ∀ (r : ℕ) (j : Fin M),
        blocked α (r + 1) j = blocked α r j +
          α * (s j -
            (∑ k, if block j = block k then A j k * blocked α r k else 0) - q j)) ∧
    ((∀ (j k : Fin M), block j ≠ block k → A j k = 0) →
      ∀ (α : ℝ) (r : ℕ), blocked α r = full α r) ∧
    (∀ (s' : Fin M → ℝ) (H' : Matrix (Fin M) (Fin M) ℝ)
        (q' start : Fin M → ℝ),
      let fits := fun p : ℝ × ℕ => iterate p.1 s' H' q' start p.2
      let p := selectParameters accuracy fits candidates hCandidates
      let βTL := selectedFit accuracy fits candidates hCandidates
      let PRSTL := fun x : Fin M → ℝ => dotProduct x βTL
      p ∈ candidates ∧ 0 < p.1 ∧
        (∀ p' ∈ candidates, accuracy (fits p') ≤ accuracy βTL) ∧
        βTL = iterate p.1 s' H' q' start p.2 ∧
        (∀ x : Fin M → ℝ,
          PRSTL x = dotProduct x (iterate p.1 s' H' q' start p.2))) ∧
    (∀ α : ℝ, summary α 0 = βpre ∧
      ∀ (r : ℕ) (j : Fin M),
        summary α (r + 1) j = summary α r j +
          α * (targetCross j -
            (∑ k, if block j = block k then Aref j k * summary α r k else 0) -
            covariateCross j)) ∧
    ((targetCross = s ∧ Aref = A ∧ covariateCross = q) →
      ∀ (α : ℝ) (r : ℕ), summary α r = blocked α r) ∧
    ((∀ x : Fin M → ℝ,
      dotProduct x mixed = π * dotProduct x β₁ + (1 - π) * dotProduct x β₂) ∧
      ∀ α : ℝ, iterate α s Ablock q mixed 0 = mixed) :=
  transferLearningUpdate_spec N M P V B Rn G C Y γ βpre block Gval Cval Yval validationAccuracy
    candidates hCandidates hRates targetCross covariateCross R β₁ β₂ π

end WantedExt.Biology.TransferLearningWanted
