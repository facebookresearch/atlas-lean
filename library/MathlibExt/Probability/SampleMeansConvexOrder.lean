/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.CyclicLadderLemma
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The mean is the best weighted average of exchangeable samples

Let `X i`, `i ∈ I`, be a finite family of exchangeable random vectors: every permutation of them has
the same joint law. Write `E` for integration against the given measure, which need not be a
probability measure unless specified. If a weight vector `w` is a mixture of permutations of `v`,
then each permuted sum `∑ i, v (σ i) • X i` has the law of `∑ i, v i • X i`, and Jensen's inequality
for the finite mixture gives `E φ (∑ i, w i • X i) ≤ E φ (∑ i, v i • X i)` under the measurability,
convexity, domain and integrability hypotheses of `integral_sum_smul_le_of_majorized`. The weights
`w = D v` with `D` doubly stochastic are such mixtures by Birkhoff's theorem
(`exists_eq_sum_perm_of_mem_doublyStochastic`), and so are the vectors `w` majorized by `v`, by
`MathlibExt.LinearAlgebra.Matrix.MajorizationWanted.majorize_iff_exists_sum_perm`. For real
variables on a probability space and a loss convex on all of `ℝ`, the majorized form is a case of
the inequality of Marshall and Proschan (1965).

With `N ≥ 1` and all entries of `D` equal to `1 / N`, the sample mean `X̄ N` minimizes the integral
of the convex loss among weighted averages of `N` exchangeable samples satisfying the domain and
integrability hypotheses of `integral_sampleMean_le`: `E φ (X̄ N) ≤ E φ (∑ i, v i • X i)` when the
weights `v` sum to `1`, in particular `E φ (X̄ N) ≤ E φ (X̄ n)` for `1 ≤ n ≤ N` under those
hypotheses. On a probability space, Jensen's bound `φ (E X 0) ≤ E φ (X̄ N)` holds under the
additional hypotheses of item 3. Independent identically distributed variables are exchangeable, as
the tests show.

Two consequences:

* `integral_sup_sampleMean`: for exchangeable integrable random vectors with a finite nonempty set
  of coordinates, `E maxₐ X̄ₐ n` does not increase with `n ≥ 1` and stays at least `maxₐ E Xₐ 0`. On
  a probability space, the bias of the maximum of sample means as an estimate of the largest mean is
  nonincreasing in the number of samples. For independent identically distributed samples on a
  probability space this follows from the inequality for minima of Mak, Morton and Wood (1999) by
  negating the quantities.
* `integral_log_sampleMean`: for exchangeable positive weights on a probability space with `W 0` and
  `log (W 0)` integrable, `E log (W̄ n)` does not decrease with `n ≥ 1` and stays at most `log E W
  0`. For independent identically distributed importance weights whose mean is the likelihood, these
  are the monotonicity and upper bound of Theorem 1 of Burda, Grosse and Salakhutdinov (2016).

Exchangeability is stated for the finitely many variables involved, as equality of the laws of the
permuted vectors; for real variables indexed by `Fin n` it is `CyclicLadderLemma.IsExchangeable`.

## References

* A. W. Marshall and F. Proschan, *An inequality for convex functions involving majorization*,
  Journal of Mathematical Analysis and Applications 12(1), 87–90, 1965 (not read; unverified),
  the theorem.
* W.-K. Mak, D. P. Morton and R. K. Wood, *Monte Carlo bounding techniques for determining
  solution quality in stochastic programs*, Operations Research Letters 24(1–2), 47–56, 1999 (not
  read; unverified).
* Y. Burda, R. Grosse and R. Salakhutdinov, *Importance Weighted Autoencoders*, International
  Conference on Learning Representations, 2016, arXiv:1509.00519, Theorem 1, p. 4 of arXiv version
  4, with its proof in Appendix A (not read; unverified).
-/

@[expose] public section

open MeasureTheory Finset Matrix
open MathlibExt.Probability.CyclicLadderLemma (IsExchangeable)

namespace MathlibExt.Probability.SampleMeansConvexOrder

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/- Exchangeability transfers the integrability and the integral of a measurable function of the
vector. -/
private lemma perm_transfer {I E G : Type*} [Countable I] [MeasurableSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {X : I → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ)
    (σ : Equiv.Perm I) (h : μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω))
    {F : (I → E) → G} (hF : Measurable F) :
    (Integrable (fun ω ↦ F fun i ↦ X (σ i) ω) μ ↔ Integrable (fun ω ↦ F fun i ↦ X i ω) μ) ∧
      ∫ ω, F (fun i ↦ X (σ i) ω) ∂μ = ∫ ω, F (fun i ↦ X i ω) ∂μ := by
  have h1 : AEMeasurable (fun ω i ↦ X (σ i) ω) μ := AEMeasurable.of_eval fun i ↦ hX _
  have h2 : AEMeasurable (fun ω i ↦ X i ω) μ := AEMeasurable.of_eval fun i ↦ hX _
  have e1 := integrable_map_measure (g := F) hF.aestronglyMeasurable h1
  have e2 := integrable_map_measure (g := F) hF.aestronglyMeasurable h2
  rw [h] at e1
  refine ⟨e1.symm.trans e2, ?_⟩
  rw [← integral_map h1 hF.aestronglyMeasurable, h, integral_map h2 hF.aestronglyMeasurable]

/- Exchangeability transfers almost sure properties of the vector. -/
private lemma perm_ae {I E : Type*} [Countable I] [MeasurableSpace E] {X : I → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (σ : Equiv.Perm I)
    (h : μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω))
    {S : Set (I → E)} (hS : MeasurableSet S) :
    (∀ᵐ ω ∂μ, (fun i ↦ X (σ i) ω) ∈ S) ↔ ∀ᵐ ω ∂μ, (fun i ↦ X i ω) ∈ S := by
  have h1 : AEMeasurable (fun ω i ↦ X (σ i) ω) μ := AEMeasurable.of_eval fun i ↦ hX _
  have h2 : AEMeasurable (fun ω i ↦ X i ω) μ := AEMeasurable.of_eval fun i ↦ hX _
  have e1 := ae_map_iff h1 (p := fun y ↦ y ∈ S) hS
  have e2 := ae_map_iff h2 (p := fun y ↦ y ∈ S) hS
  rw [h] at e1
  exact e1.symm.trans e2

/- The inequality for a mixture of permutations of the weights. -/
private lemma integral_mix_le {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : I → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ)
    (hexch : ∀ σ : Equiv.Perm I, μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω))
    (v : I → ℝ) {lam : Equiv.Perm I → ℝ} (hlam0 : ∀ σ, 0 ≤ lam σ) (hlam1 : ∑ σ, lam σ = 1)
    {C : Set E} (hCm : MeasurableSet C) (hvC : ∀ᵐ ω ∂μ, ∑ i, v i • X i ω ∈ C)
    {φ : E → ℝ} (hφ : ConvexOn ℝ C φ) (hφm : Measurable φ)
    (hv : Integrable (fun ω ↦ φ (∑ i, v i • X i ω)) μ)
    (hw : Integrable (fun ω ↦
      φ (∑ i, (∑ σ, lam σ • (σ.permMatrix ℝ *ᵥ v)) i • X i ω)) μ) :
    ∫ ω, φ (∑ i, (∑ σ, lam σ • (σ.permMatrix ℝ *ᵥ v)) i • X i ω) ∂μ ≤
      ∫ ω, φ (∑ i, v i • X i ω) ∂μ := by
  -- The weighted sum, as a measurable function of the vector.
  set F : (I → E) → E := fun y ↦ ∑ j, v j • y j with hF_def
  have hF : Measurable F :=
    Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).const_smul _
  -- The weighted sum with the permuted weights `v ∘ σ` is `F` of a permuted vector.
  have hperm : ∀ (σ : Equiv.Perm I) ω,
      ∑ i, v (σ i) • X i ω = F fun j ↦ X (σ.symm j) ω := by
    intro σ ω
    simp only [hF_def]
    rw [← Equiv.sum_comp σ.symm (fun i ↦ v (σ i) • X i ω)]
    simp only [Equiv.apply_symm_apply]
  have hmix : ∀ ω, ∑ i, (∑ σ, lam σ • (σ.permMatrix ℝ *ᵥ v)) i • X i ω =
      ∑ σ, lam σ • F fun j ↦ X (σ.symm j) ω := by
    intro ω
    simp only [Finset.sum_apply, Pi.smul_apply, permMatrix_mulVec, Function.comp_apply,
      smul_eq_mul, sum_smul, mul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← smul_sum, hperm]
  -- Each permuted sum lies in `C` and has the law of the original sum.
  have hmem : ∀ᵐ ω ∂μ, ∀ σ : Equiv.Perm I, (F fun j ↦ X (σ.symm j) ω) ∈ C := by
    refine ae_all_iff.2 fun σ ↦ ?_
    exact (perm_ae hX σ.symm (hexch _) (S := F ⁻¹' C) (hF hCm)).2 hvC
  have hlaw : ∀ σ : Equiv.Perm I, Integrable (fun ω ↦ φ (F fun j ↦ X (σ.symm j) ω)) μ ∧
      ∫ ω, φ (F fun j ↦ X (σ.symm j) ω) ∂μ = ∫ ω, φ (∑ i, v i • X i ω) ∂μ := by
    intro σ
    obtain ⟨h1, h2⟩ := perm_transfer hX σ.symm (hexch _) (hφm.comp hF)
    exact ⟨h1.2 hv, h2⟩
  have hpt : ∀ᵐ ω ∂μ, φ (∑ i, (∑ σ, lam σ • (σ.permMatrix ℝ *ᵥ v)) i • X i ω) ≤
      ∑ σ, lam σ * φ (F fun j ↦ X (σ.symm j) ω) := by
    filter_upwards [hmem] with ω hω
    rw [hmix]
    simpa only [smul_eq_mul] using hφ.map_sum_le (t := univ) (w := lam)
      (p := fun σ ↦ F fun j ↦ X (σ.symm j) ω) (fun σ _ ↦ hlam0 σ) hlam1 (fun σ _ ↦ hω σ)
  calc ∫ ω, φ (∑ i, (∑ σ, lam σ • (σ.permMatrix ℝ *ᵥ v)) i • X i ω) ∂μ
      ≤ ∫ ω, ∑ σ, lam σ * φ (F fun j ↦ X (σ.symm j) ω) ∂μ :=
        integral_mono_ae hw (integrable_finsetSum _ fun σ _ ↦ (hlaw σ).1.const_mul _) hpt
    _ = ∑ σ, lam σ * ∫ ω, φ (F fun j ↦ X (σ.symm j) ω) ∂μ := by
        rw [integral_finsetSum _ fun σ _ ↦ (hlaw σ).1.const_mul _]
        simp only [integral_const_mul]
    _ = ∫ ω, φ (∑ i, v i • X i ω) ∂μ := by
        simp only [fun σ ↦ (hlaw σ).2, ← sum_mul, hlam1, one_mul]

/-- **Weighted sums of exchangeable vectors and majorization.** Let $E$ be a real normed space with
a countable base of open sets and its Borel sets, let $I$ be a finite set, and let $X_i$, $i \in I$,
be almost everywhere measurable random vectors in $E$ on a measure space that are exchangeable: for
every permutation $\sigma$ of $I$, the family $(X_{\sigma(i)})_{i \in I}$ has the same law as
$(X_i)_{i \in I}$. Write $\mathbb{E}$ for integration against the given measure. Let $v \in
\mathbb{R}^I$, let $C \subseteq E$ be a measurable convex set with $\sum_i v_i X_i \in C$ almost
everywhere, and let $\varphi : E \to \mathbb{R}$ be measurable and convex on $C$ with
$\varphi(\sum_i v_i X_i)$ integrable. Then:

1. for every doubly stochastic matrix $D$ (nonnegative entries, every row and every column summing
   to $1$) with $\varphi(\sum_i w_i X_i)$ integrable, where $w = D v$,
   $\mathbb{E}\,\varphi(\sum_i w_i X_i) \le \mathbb{E}\,\varphi(\sum_i v_i X_i)$;
2. the same holds for every $w \in \mathbb{R}^I$ majorized by $v$ with $\varphi(\sum_i w_i X_i)$
   integrable: here $w$ is majorized by $v$ when the entries of $w$ and of $v$ have the same sum and
   every sum of $k$ entries of $w$ is at most some sum of $k$ entries of $v$.

Source: for exchangeable real random variables on a probability space and $C = \mathbb{R}$, item 2
is a case of the theorem of A. W. Marshall and F. Proschan, *An inequality for convex functions
involving majorization*, Journal of Mathematical Analysis and Applications 12(1), 87–90, 1965 (not
read; unverified), applied to the convex function $x \mapsto \varphi(\sum_i x_i)$ on $\mathbb{R}^I$,
which is invariant under permutations of the coordinates. In the same setting item 1 is a case as
well, since $Dv$ is majorized by $v$. Derived here: random vectors in $E$, the convex set $C$ and
arbitrary measures. -/
theorem integral_sum_smul_le_of_majorized {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : I → Ω → E} (hX : ∀ i, AEMeasurable (X i) μ)
    (hexch : ∀ σ : Equiv.Perm I, μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω))
    (v : I → ℝ) {C : Set E} (hCm : MeasurableSet C)
    (hvC : ∀ᵐ ω ∂μ, ∑ i, v i • X i ω ∈ C) {φ : E → ℝ} (hφ : ConvexOn ℝ C φ)
    (hφm : Measurable φ) (hv : Integrable (fun ω ↦ φ (∑ i, v i • X i ω)) μ) :
    (∀ D ∈ doublyStochastic ℝ I, Integrable (fun ω ↦ φ (∑ i, (D *ᵥ v) i • X i ω)) μ →
      ∫ ω, φ (∑ i, (D *ᵥ v) i • X i ω) ∂μ ≤ ∫ ω, φ (∑ i, v i • X i ω) ∂μ) ∧
    ∀ w : I → ℝ, ∑ i, w i = ∑ i, v i →
      (∀ s : Finset I, ∃ t : Finset I, t.card = s.card ∧ ∑ i ∈ s, w i ≤ ∑ i ∈ t, v i) →
      Integrable (fun ω ↦ φ (∑ i, w i • X i ω)) μ →
      ∫ ω, φ (∑ i, w i • X i ω) ∂μ ≤ ∫ ω, φ (∑ i, v i • X i ω) ∂μ := by
  refine ⟨fun D hD hw ↦ ?_, fun w hsum hsub hw ↦ ?_⟩
  · obtain ⟨lam, hlam0, hlam1, hD'⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
    have e : D *ᵥ v = ∑ σ, lam σ • (σ.permMatrix ℝ *ᵥ v) := by
      rw [← hD', sum_mulVec]
      simp only [smul_mulVec]
    rw [e] at hw ⊢
    exact integral_mix_le hX hexch v hlam0 hlam1 hCm hvC hφ hφm hv hw
  · obtain ⟨lam, hlam0, hlam1, e⟩ :=
      MathlibExt.LinearAlgebra.Matrix.MajorizationWanted.majorize_iff_exists_sum_perm.1
        ⟨hsum, hsub⟩
    rw [e] at hw ⊢
    exact integral_mix_le hX hexch v hlam0 hlam1 hCm hvC hφ hφm hv hw

/-- **The mean is the best weighted average of exchangeable samples for every convex loss.** Let $E$
be a real normed space with a countable base of open sets and its Borel sets, let $N \ge 1$, and let
$X_0, \dots, X_{N-1}$ be almost everywhere measurable random vectors in $E$ on a measure space that
are exchangeable: for every permutation $\sigma$ of $\{0, \dots, N-1\}$, the vector $(X_{\sigma(0)},
\dots, X_{\sigma(N-1)})$ has the same law as $(X_0, \dots, X_{N-1})$. Write $\mathbb{E}$ for
integration against the given measure and $\bar X_k = (X_0 + \dots + X_{k-1})/k$ for $1 \le k \le
N$. Let $C \subseteq E$ be a measurable convex set and $\varphi : E \to \mathbb{R}$ measurable and
convex on $C$, with $\varphi(\bar X_N)$ integrable. Then:

1. for all real $v_0, \dots, v_{N-1}$ with $\sum_i v_i = 1$, $\sum_i v_i X_i \in C$ almost
   everywhere and $\varphi(\sum_i v_i X_i)$ integrable,
   $\mathbb{E}\,\varphi(\bar X_N) \le \mathbb{E}\,\varphi(\sum_i v_i X_i)$;
2. for every $n$ with $1 \le n \le N$, $\bar X_n \in C$ almost everywhere and $\varphi(\bar X_n)$
   integrable, $\mathbb{E}\,\varphi(\bar X_N) \le \mathbb{E}\,\varphi(\bar X_n)$;
3. if moreover the measure is a probability, $E$ is complete, $C$ is closed, $\varphi$ is continuous
   on $C$, $X_0$ is integrable and $\bar X_N \in C$ almost everywhere, then
   $\varphi(\mathbb{E} X_0) \le \mathbb{E}\,\varphi(\bar X_N)$.

Source: for exchangeable real random variables on a probability space and $C = \mathbb{R}$, items 1
and 2 are cases of the theorem of A. W. Marshall and F. Proschan, *An inequality for convex
functions involving majorization*, Journal of Mathematical Analysis and Applications 12(1), 87–90,
1965 (not read; unverified), applied to the convex function $x \mapsto \varphi(\sum_i x_i)$ on
$\mathbb{R}^N$, which is invariant under permutations of the coordinates: the vector $(1/N, \dots,
1/N)$ is majorized by every $v$ with $\sum_i v_i = 1$, and in particular by the vector with $n$
entries $1/n$ and $N - n$ entries $0$. Item 3 is Jensen's inequality for $\bar X_N$, whose mean is
$\mathbb{E} X_0$. Derived here: items 1 and 2 for random vectors in $E$, the convex set $C$ and
arbitrary measures. -/
theorem integral_sampleMean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {X : ℕ → Ω → E} {N : ℕ}
    (hN : 0 < N) (hX : ∀ i < N, AEMeasurable (X i) μ)
    (hexch : ∀ σ : Equiv.Perm (Fin N),
      μ.map (fun ω (i : Fin N) ↦ X (σ i) ω) = μ.map (fun ω (i : Fin N) ↦ X i ω))
    {C : Set E} (hCm : MeasurableSet C) {φ : E → ℝ} (hφ : ConvexOn ℝ C φ)
    (hφm : Measurable φ) (hint : Integrable (fun ω ↦ φ ((N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω)) μ) :
    (∀ v : ℕ → ℝ, ∑ i ∈ range N, v i = 1 → (∀ᵐ ω ∂μ, ∑ i ∈ range N, v i • X i ω ∈ C) →
      Integrable (fun ω ↦ φ (∑ i ∈ range N, v i • X i ω)) μ →
      ∫ ω, φ ((N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω) ∂μ ≤ ∫ ω, φ (∑ i ∈ range N, v i • X i ω) ∂μ) ∧
    (∀ n, 0 < n → n ≤ N → (∀ᵐ ω ∂μ, (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω ∈ C) →
      Integrable (fun ω ↦ φ ((n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω)) μ →
      ∫ ω, φ ((N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω) ∂μ ≤
        ∫ ω, φ ((n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω) ∂μ) ∧
    ∀ [IsProbabilityMeasure μ] [CompleteSpace E], IsClosed C → ContinuousOn φ C →
      Integrable (X 0) μ → (∀ᵐ ω ∂μ, (N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω ∈ C) →
      φ (∫ ω, X 0 ω ∂μ) ≤ ∫ ω, φ ((N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω) ∂μ := by
  classical
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hY : ∀ i : Fin N, AEMeasurable (X i) μ := fun i ↦ hX i i.isLt
  -- Item 1, from the Marshall–Proschan inequality with all entries of `D` equal to `1 / N`.
  have item1 : ∀ v : ℕ → ℝ, ∑ i ∈ range N, v i = 1 →
      (∀ᵐ ω ∂μ, ∑ i ∈ range N, v i • X i ω ∈ C) →
      Integrable (fun ω ↦ φ (∑ i ∈ range N, v i • X i ω)) μ →
      ∫ ω, φ ((N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω) ∂μ ≤
        ∫ ω, φ (∑ i ∈ range N, v i • X i ω) ∂μ := by
    intro v hv1 hvC hv
    set D : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ (N : ℝ)⁻¹ with hD_def
    have hcard : ∑ _j : Fin N, (N : ℝ)⁻¹ = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN']
    have hD : D ∈ doublyStochastic ℝ (Fin N) :=
      mem_doublyStochastic_iff_sum.2 ⟨fun _ _ ↦ by simp [hD_def],
        fun _ ↦ by simp only [hD_def, of_apply]; exact hcard,
        fun _ ↦ by simp only [hD_def, of_apply]; exact hcard⟩
    have hsv : ∀ ω, ∑ i : Fin N, v i • X i ω = ∑ i ∈ range N, v i • X i ω := fun ω ↦
      Fin.sum_univ_eq_sum_range (fun i ↦ v i • X i ω) N
    have hDv : ∀ ω, ∑ i : Fin N, (D *ᵥ fun j : Fin N ↦ v j) i • X i ω =
        (N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω := by
      intro ω
      have e : ∀ i : Fin N, (D *ᵥ fun j : Fin N ↦ v j) i = (N : ℝ)⁻¹ := by
        intro i
        simp only [hD_def, mulVec, dotProduct, of_apply, ← mul_sum]
        rw [Fin.sum_univ_eq_sum_range v N, hv1, mul_one]
      simp only [e, ← smul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) N]
    have h := (integral_sum_smul_le_of_majorized (X := fun i : Fin N ↦ X i) hY hexch
      (fun j ↦ v j) hCm (by simpa only [hsv] using hvC) hφ hφm
      (by simpa only [hsv] using hv)).1 D hD
      (by simpa only [hDv] using hint)
    simpa only [hsv, hDv] using h
  -- Item 2, from item 1 with the weights `1 / n` on the first `n` samples.
  have item2 : ∀ n, 0 < n → n ≤ N → (∀ᵐ ω ∂μ, (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω ∈ C) →
      Integrable (fun ω ↦ φ ((n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω)) μ →
      ∫ ω, φ ((N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω) ∂μ ≤
        ∫ ω, φ ((n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω) ∂μ := by
    intro n hn hnN hnC hnint
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hfilter : (range N).filter (· < n) = range n := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    have hw : ∀ ω, ∑ i ∈ range N, (if i < n then (n : ℝ)⁻¹ else 0) • X i ω =
        (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω := by
      intro ω
      simp only [ite_smul, zero_smul]
      rw [← sum_filter, hfilter, smul_sum]
    have hw1 : ∑ i ∈ range N, (if i < n then (n : ℝ)⁻¹ else 0) = 1 := by
      rw [← sum_filter, hfilter, sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hn']
    simpa only [hw] using item1 (fun i ↦ if i < n then (n : ℝ)⁻¹ else 0) hw1
      (by simpa only [hw] using hnC) (by simpa only [hw] using hnint)
  refine ⟨item1, item2, ?_⟩
  -- Item 3: Jensen's inequality, as the samples have the mean of the first.
  intro _ _ hCc hφc hX0 hNC
  have hid : ∀ i : Fin N, Integrable (X i) μ ∧ ∫ ω, X i ω ∂μ = ∫ ω, X 0 ω ∂μ := by
    intro i
    have h0 : 0 < N := hN
    obtain ⟨h1, h2⟩ := perm_transfer hY (Equiv.swap ⟨0, h0⟩ i) (hexch _)
      (F := fun y ↦ y ⟨0, h0⟩) (measurable_pi_apply _)
    simp only [Equiv.swap_apply_left] at h1 h2
    exact ⟨h1.2 hX0, h2⟩
  have hsum : Integrable (fun ω ↦ ∑ i ∈ range N, X i ω) μ :=
    integrable_finsetSum _ fun i hi ↦ (hid ⟨i, mem_range.1 hi⟩).1
  have hmint : Integrable (fun ω ↦ (N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω) μ := hsum.smul _
  have hEmean : ∫ ω, (N : ℝ)⁻¹ • ∑ i ∈ range N, X i ω ∂μ = ∫ ω, X 0 ω ∂μ := by
    rw [integral_smul, integral_finsetSum _ fun i hi ↦ (hid ⟨i, mem_range.1 hi⟩).1,
      sum_congr rfl fun i hi ↦ (hid ⟨i, mem_range.1 hi⟩).2, sum_const, card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN', one_smul]
  have := hφ.map_integral_le hφc hCc hNC hmint hint
  rwa [hEmean] at this

/- The maximum of the coordinates is convex. -/
private lemma convexOn_sup' {A : Type*} [Fintype A] [Nonempty A] :
    ConvexOn ℝ Set.univ fun x : A → ℝ ↦ univ.sup' univ_nonempty x := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ Finset.sup'_le _ _ fun c _ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_sup' x (mem_univ c)) ha)
    (mul_le_mul_of_nonneg_left (le_sup' y (mem_univ c)) hb)

/- The maximum of the coordinates is at most the norm. -/
private lemma abs_sup'_le {A : Type*} [Fintype A] [Nonempty A] (x : A → ℝ) :
    |univ.sup' univ_nonempty x| ≤ ‖x‖ := by
  obtain ⟨c⟩ := ‹Nonempty A›
  have hn : ∀ a, |x a| ≤ ‖x‖ := fun a ↦ by simpa using norm_le_pi_norm x a
  rw [abs_le]
  constructor
  · linarith [le_sup' x (mem_univ c), neg_abs_le (x c), hn c]
  · exact sup'_le _ _ fun a _ ↦ (le_abs_self _).trans (hn a)

/-- **The integral of the maximum of sample means is nonincreasing in the number of samples.** Let
$A$ be a finite nonempty set and, for $i = 0, 1, \dots$, let $X_i = (X_i^a)_{a \in A}$ be almost
everywhere measurable random vectors on a measure space, with $X_0$ integrable, such that for every
$n$ the vectors $X_0, \dots, X_{n-1}$ are exchangeable: every permutation of them has the same joint
law. Write $\mathbb{E}$ for integration against the given measure and let $\bar X_k^a = (X_0^a +
\dots + X_{k-1}^a)/k$ for $k \ge 1$. Then $k \mapsto \mathbb{E} \max_{a \in A} \bar X_k^a$ is
nonincreasing for $k \ge 1$, and $\max_{a \in A} \mathbb{E} X_0^a \le \mathbb{E} \max_{a \in A} \bar
X_k^a$ for every $k \ge 1$.

Source: for independent identically distributed samples on a probability space, the statement is the
finite-choice maximum form of the inequality $\mathbb{E} z^*_N \le \mathbb{E} z^*_{N+1} \le z^*$ for
the optimal values $z^*_N$ of sample average minimization problems with $N$ samples and the optimal
value $z^*$ of the true problem, in W.-K. Mak, D. P. Morton and R. K. Wood, *Monte Carlo bounding
techniques for determining solution quality in stochastic programs*, Operations Research Letters
24(1–2), 47–56, 1999 (not read; unverified). Minimize the negatives of the quantities and negate the
resulting inequalities. Derived here: exchangeable samples and arbitrary measures. -/
theorem integral_sup_sampleMean {A : Type*} [Fintype A] [Nonempty A] {X : ℕ → Ω → A → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hX0 : Integrable (X 0) μ)
    (hexch : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      μ.map (fun ω (i : Fin n) ↦ X (σ i) ω) = μ.map (fun ω (i : Fin n) ↦ X i ω)) :
    Antitone (fun n : ℕ ↦ ∫ ω, univ.sup' univ_nonempty
      (fun a ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), X i ω a) ∂μ) ∧
    ∀ n : ℕ, univ.sup' univ_nonempty (fun a ↦ ∫ ω, X 0 ω a ∂μ) ≤
      ∫ ω, univ.sup' univ_nonempty
        (fun a ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), X i ω a) ∂μ := by
  classical
  have hφm : Measurable fun x : A → ℝ ↦ univ.sup' univ_nonempty x := by
    have e : (fun x : A → ℝ ↦ univ.sup' univ_nonempty x) =
        univ.sup' univ_nonempty fun a (x : A → ℝ) ↦ x a := by
      funext x
      simp [Finset.sup'_apply]
    rw [e]
    exact Finset.measurable_sup' _ fun a _ ↦ measurable_pi_apply a
  have hφmean : ∀ (k : ℕ) ω, univ.sup' univ_nonempty ((k : ℝ)⁻¹ • ∑ i ∈ range k, X i ω) =
      univ.sup' univ_nonempty (fun a ↦ (k : ℝ)⁻¹ * ∑ i ∈ range k, X i ω a) := by
    intro k ω
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  -- The variables are identically distributed.
  have hid : ∀ i, Integrable (X i) μ ∧ ∀ a, ∫ ω, X i ω a ∂μ = ∫ ω, X 0 ω a ∂μ := by
    intro i
    have hσ := hexch (i + 1) (Equiv.swap 0 (Fin.last i))
    have hσ0 : ((Equiv.swap (0 : Fin (i + 1)) (Fin.last i)) 0 : ℕ) = i := by simp
    obtain ⟨h1, -⟩ := perm_transfer (X := fun j : Fin (i + 1) ↦ X j) (fun j ↦ hX j) _ hσ
      (F := fun y ↦ y 0) (measurable_pi_apply 0)
    simp only [hσ0, Fin.val_zero] at h1
    refine ⟨h1.2 hX0, fun a ↦ ?_⟩
    obtain ⟨-, h2⟩ := perm_transfer (X := fun j : Fin (i + 1) ↦ X j) (fun j ↦ hX j) _ hσ
      (F := fun y ↦ y 0 a)
      ((measurable_pi_apply a).comp (measurable_pi_apply 0))
    simpa only [hσ0, Fin.val_zero] using h2
  have hmint : ∀ k : ℕ, Integrable (fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ range k, X i ω) μ := fun k ↦ by
    have h : Integrable (fun ω ↦ ∑ i ∈ range k, X i ω) μ :=
      integrable_finsetSum _ fun i _ ↦ (hid i).1
    exact h.smul ((k : ℝ)⁻¹)
  have hint : ∀ k : ℕ, Integrable
      (fun ω ↦ univ.sup' univ_nonempty ((k : ℝ)⁻¹ • ∑ i ∈ range k, X i ω)) μ := fun k ↦
    (hmint k).norm.mono' (hφm.comp_aemeasurable (hmint k).aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_sup'_le _)
  refine ⟨antitone_nat_of_succ_le fun n ↦ ?_, fun n ↦ ?_⟩
  · have h := (integral_sampleMean_le (N := n + 1 + 1) (n + 1).succ_pos (fun i _ ↦ hX i)
      (hexch (n + 1 + 1)) MeasurableSet.univ convexOn_sup' hφm (hint _)).2.1
      (n + 1) n.succ_pos (Nat.le_succ _) (ae_of_all _ fun _ ↦ Set.mem_univ _) (hint _)
    simpa only [hφmean] using h
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    have hk : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcoord : ∀ i, Integrable (fun ω ↦ X i ω a) μ := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a).integrable_comp (hid i).1
    calc ∫ ω, X 0 ω a ∂μ = ∫ ω, ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), X i ω a ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hcoord i,
            sum_congr rfl fun i _ ↦ (hid i).2 a, sum_const, card_range, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
      _ ≤ ∫ ω, univ.sup' univ_nonempty
            (fun a ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), X i ω a) ∂μ := by
          refine integral_mono ((integrable_finsetSum _ fun i _ ↦ hcoord i).const_mul _)
            (by simpa only [hφmean] using hint (n + 1)) fun ω ↦ ?_
          exact le_sup' (fun a ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), X i ω a)
            (mem_univ a)

/-- **The expected logarithm of the sample mean of positive exchangeable weights is nondecreasing in
the number of samples.** Let $W_0, W_1, \dots$ be almost everywhere measurable real random variables
on a probability space, with $W_0 > 0$ almost surely, $W_0$ and $\log W_0$ integrable, and such that
for every $n$ the variables $W_0, \dots, W_{n-1}$ are exchangeable: every permutation of them has
the same joint law. Let $\bar W_k = (W_0 + \dots + W_{k-1})/k$. Then $k \mapsto \mathbb{E} \log \bar
W_k$ is nondecreasing for $k \ge 1$, and $\mathbb{E} \log \bar W_k \le \log \mathbb{E} W_0$ for
every $k \ge 1$.

Source: for independent identically distributed importance weights of a latent-variable model with
mean $\mathbb{E} W_0 = p(x)$, the likelihood of an observation $x$, the monotonicity and upper bound
are those of Theorem 1 of Y. Burda, R. Grosse and R. Salakhutdinov, *Importance Weighted
Autoencoders*, International Conference on Learning Representations, 2016, arXiv:1509.00519, p. 4 of
arXiv version 4, with its proof in Appendix A (not read; unverified). Derived here: exchangeable
positive weights under the stated integrability assumptions. -/
theorem integral_log_sampleMean [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ}
    (hW : ∀ i, AEMeasurable (W i) μ) (hW0 : Integrable (W 0) μ) (hpos : ∀ᵐ ω ∂μ, 0 < W 0 ω)
    (hlog : Integrable (fun ω ↦ Real.log (W 0 ω)) μ) (hexch : ∀ n, IsExchangeable W n μ) :
    Monotone (fun n : ℕ ↦
      ∫ ω, Real.log (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), W i ω) ∂μ) ∧
    ∀ n : ℕ, ∫ ω, Real.log (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), W i ω) ∂μ ≤
      Real.log (∫ ω, W 0 ω ∂μ) := by
  classical
  -- The variables are identically distributed.
  have hid : ∀ i, Integrable (W i) μ ∧ ∫ ω, W i ω ∂μ = ∫ ω, W 0 ω ∂μ ∧
      Integrable (fun ω ↦ Real.log (W i ω)) μ ∧ ∀ᵐ ω ∂μ, 0 < W i ω := by
    intro i
    have hσ := hexch (i + 1) (Equiv.swap 0 (Fin.last i))
    have hσ0 : ((Equiv.swap (0 : Fin (i + 1)) (Fin.last i)) 0 : ℕ) = i := by simp
    obtain ⟨h1, h2⟩ := perm_transfer (X := fun j : Fin (i + 1) ↦ W j) (fun j ↦ hW j) _ hσ
      (F := fun y ↦ y 0) (measurable_pi_apply 0)
    obtain ⟨h3, -⟩ := perm_transfer (X := fun j : Fin (i + 1) ↦ W j) (fun j ↦ hW j) _ hσ
      (F := fun y ↦ Real.log (y 0))
      (Real.measurable_log.comp (measurable_pi_apply 0))
    have h4 := perm_ae (X := fun j : Fin (i + 1) ↦ W j) (fun j ↦ hW j) _ hσ (S := {y | 0 < y 0})
      (measurableSet_lt measurable_const (measurable_pi_apply 0))
    simp only [hσ0, Fin.val_zero, Set.mem_ofPred_eq] at h1 h2 h3 h4
    exact ⟨h1.2 hW0, h2, h3.2 hlog, h4.2 hpos⟩
  have hall : ∀ᵐ ω ∂μ, ∀ i, 0 < W i ω := ae_all_iff.2 fun i ↦ (hid i).2.2.2
  -- The sample means: positivity, integrability, mean, and integrability of their logarithm.
  have hMint : ∀ k : ℕ, Integrable (fun ω ↦ (k : ℝ)⁻¹ * ∑ i ∈ range k, W i ω) μ := fun k ↦
    (integrable_finsetSum _ fun i _ ↦ (hid i).1).const_mul _
  have hMpos : ∀ k : ℕ, 0 < k → ∀ᵐ ω ∂μ, 0 < (k : ℝ)⁻¹ * ∑ i ∈ range k, W i ω := by
    intro k hk
    filter_upwards [hall] with ω hω
    exact mul_pos (by positivity) (sum_pos (fun i _ ↦ hω i) (nonempty_range_iff.2 hk.ne'))
  have hMmean : ∀ k : ℕ, 0 < k → ∫ ω, (k : ℝ)⁻¹ * ∑ i ∈ range k, W i ω ∂μ = ∫ ω, W 0 ω ∂μ := by
    intro k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hid i).1,
      sum_congr rfl fun i _ ↦ (hid i).2.1, sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hk', one_mul]
  have hlogint : ∀ k : ℕ, 0 < k →
      Integrable (fun ω ↦ Real.log ((k : ℝ)⁻¹ * ∑ i ∈ range k, W i ω)) μ := by
    intro k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    refine integrable_of_le_of_le
      (Real.measurable_log.comp_aemeasurable (hMint k).aemeasurable).aestronglyMeasurable
      (g₁ := fun ω ↦ (k : ℝ)⁻¹ * ∑ i ∈ range k, Real.log (W i ω))
      (g₂ := fun ω ↦ (k : ℝ)⁻¹ * ∑ i ∈ range k, W i ω - 1) ?_ ?_
      ((integrable_finsetSum _ fun i _ ↦ (hid i).2.2.1).const_mul _)
      ((hMint k).sub (integrable_const 1))
    · filter_upwards [hall] with ω hω
      have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range k)
        (w := fun _ ↦ (k : ℝ)⁻¹) (p := fun i ↦ W i ω) (fun _ _ ↦ by positivity)
        (by rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hk'])
        (fun i _ ↦ hω i)
      simpa only [smul_eq_mul, ← mul_sum] using h
    · filter_upwards [hMpos k hk] with ω hω
      exact Real.log_le_sub_one_of_pos hω
  refine ⟨monotone_nat_of_le_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · have hconv : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ ↦ -Real.log x :=
      strictConcaveOn_log_Ioi.concaveOn.neg
    have h := (integral_sampleMean_le (N := n + 1 + 1) (n + 1).succ_pos (fun i _ ↦ hW i)
      (hexch (n + 1 + 1)) measurableSet_Ioi hconv Real.measurable_log.neg
      (hlogint (n + 1 + 1) (n + 1).succ_pos).neg).2.1 (n + 1) n.succ_pos (Nat.le_succ _)
      (by simpa only [smul_eq_mul, Set.mem_Ioi] using hMpos (n + 1) n.succ_pos)
      (hlogint (n + 1) n.succ_pos).neg
    simp only [smul_eq_mul, integral_neg, neg_le_neg_iff] at h
    exact h
  · set m := ∫ ω, W 0 ω ∂μ with hm_def
    have hm : 0 < m := by
      refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun ω h ↦ h.le) hW0).2 ?_
      rw [pos_iff_ne_zero]
      intro h0
      have h0' : ∀ᵐ ω ∂μ, W 0 ω = 0 := by
        rw [ae_iff]
        simpa [Function.support] using h0
      obtain ⟨ω, h1, h2⟩ := (hpos.and h0').exists
      linarith
    have hk : 0 < n + 1 := n.succ_pos
    have i1 : Integrable (fun ω ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), W i ω) / m) μ :=
      (hMint _).div_const m
    have i2 : Integrable
        (fun ω ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), W i ω) / m - 1) μ :=
      i1.sub (integrable_const 1)
    calc ∫ ω, Real.log (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), W i ω) ∂μ
        ≤ ∫ ω, (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), W i ω) / m - 1 + Real.log m ∂μ := by
          refine integral_mono_ae (hlogint _ hk) (i2.add (integrable_const _)) ?_
          filter_upwards [hMpos _ hk] with ω hω
          have h := Real.log_le_sub_one_of_pos (div_pos hω hm)
          rw [Real.log_div hω.ne' hm.ne'] at h
          linarith
      _ = Real.log m := by
          rw [integral_add i2 (integrable_const _), integral_sub i1 (integrable_const 1),
            integral_div, hMmean _ hk, div_self hm.ne']
          simp

end MathlibExt.Probability.SampleMeansConvexOrder
