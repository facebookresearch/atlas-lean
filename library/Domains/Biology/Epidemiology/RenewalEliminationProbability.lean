/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HierarchicalCountPooled
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.HittingTime
public import Domains.Biology.Omics.PseudobulkGammaPoisson

import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Elimination probability under a renewal model with gamma posterior

In the renewal model of an epidemic, the count `I_s` of new cases on day `s` is, given the counts
of the earlier days, Poisson with mean `R Λ_s`, where `Λ_s = ∑_{u=1}^{s-1} I_{s-u} w_u` is the
total infectiousness and `w_u` are the serial-interval probabilities. With `R` constant over the
look-back window `τ(s) = {s - k + 1, …, s}` and a `Gam(a, 1/c)` prior (shape–scale, `a, c > 0`),
the posterior of `R` is `Gam(α, β)` with `α = a + ∑_{u ∈ τ(s)} I_u` and
`β = 1 / (c + ∑_{u ∈ τ(s)} Λ_u)` when every day `u ∈ τ(s)` with `Λ_u = 0` has `I_u = 0`
(otherwise the counts of the window have likelihood `0` for every `R`). The one-step posterior
predictive of `I_{s+1}`, the Poisson law of mean `R Λ_{s+1}` mixed over `Gam(α, β)`, is negative
binomial with zero class `(1 + Λ_{s+1} β)^{-α}`. Parag, Donnelly, Jha and Thompson (2020)
condition the next counts on hypothesized zeros, one day at a time, and obtain the probability
that no case follows day `s` as the infinite product of these zero classes along the zero-extended
curve; an outbreak is declared over with confidence `μ%` at the first day at which it reaches
`μ / 100`.

## Main definitions

* `RenewalGammaModel`: the parameters `w`, `a`, `c` and `k`.
* `totalInfectiousness w I s`: `Λ_s`.
* `RenewalGammaModel.incidenceKernel R j`: the Poisson law of the count of day `j + 1` given the
  counts up to day `j`, for the reproduction number `R`.
* `RenewalGammaModel.posteriorPredictive j`: that Poisson law mixed over the gamma posterior of
  the window `τ(j)`.
* `RenewalGammaModel.eliminationProbability I s`: `z_s`, the probability that every count after
  day `s` is `0` when each count is drawn from the posterior predictive of the counts before it.
* `RenewalGammaModel.declarationTime μ`: the first day `s ≥ 1` with `z_s ≥ μ / 100`.

## Main results

* `RenewalGammaModel.hasProd_eliminationProbability`: the conjugate gamma posterior, its mean, the
  negative binomial predictive and its mean, `z_s = ∏_{j ≥ s} (1 + Î_{j+1} / α_{τ(j)})^{-α_{τ(j)}}`
  along the zero-extended curve, and that the declaration time is a stopping time.

## Implementation notes

Days are the natural numbers; the counts are read on the days `u ≥ 1` and the count of day `0` is
never read. The window `τ(s)` is cut at day `1` (`Finset.Ioc (s - k) s`), which reads the counts
and infectiousness of the days `u ≤ 0` that `τ(s)` contains for `s < k` as `0`.

The probability `z_s = Pr(I_{s+1} = I_{s+2} = ⋯ = 0 | I_1^s)` is that of the law of the curve in
which, from day `s` on, the count of each day `j + 1` is drawn from the one-step posterior
predictive of the counts of days `0, …, j`: the Ionescu–Tulcea trajectory law
(`ProbabilityTheory.Kernel.traj`) of these kernels. Each kernel puts a fresh `Gam(a, 1/c)` prior
on the reproduction number of its own window, as the source does. Along the zero-extended curve,
the probability of zeros on the days `s + 1, …, s + n` is the product of the zero classes of these
kernels, which are the factors `Pr(I_{j+1} = 0 | I_1^j)` of the source's sequential decomposition,
each conditioning on the observed curve followed by hypothesized zeros.

The posterior is stated for the likelihood that the renewal model gives the counts of the window,
given the counts of the earlier days (`windowLikelihood`): by the chain rule it is the product of
the Poisson masses of the window days (`windowLikelihood_eq_prod`), the pooled Gamma–Poisson
likelihood with exposures `Λ_u`, so conjugacy is
`MathlibExt.Biology.Omics.HierarchicalCountPooled.pooledPosterior_eq_gammaPDFReal` on the days of
positive infectiousness. A day with `Λ_u = 0` and `I_u > 0` makes the likelihood vanish
(`windowLikelihood_eq_zero`), so the posterior is undefined there.

Reuse: the negative binomial law is MathlibExt's `ProbabilityTheory.negBinomialMeasure` (size and
mean) and `ProbabilityTheory.negBinomialPMF` (size `r` and success probability `q`, with mass
`r⁽ʸ⁾ / y! · q ^ r · (1 - q) ^ y`); the gamma–Poisson mixture is identified with it by
`Domains.Biology.Omics.PseudobulkGammaPoisson.negBinomialMeasure_eq_comp`, whose kernel
`subjectPoissonKernel m`, `R ↦ Po(m R)` with a negative mean read as `0`, is the kernel that the
posterior predictive mixes; the Poisson law is Mathlib's `ProbabilityTheory.poissonMeasure`; the
trajectory law, the hitting time and the stopping times are Mathlib's.

## References

* K. V. Parag, C. A. Donnelly, R. Jha and R. N. Thompson, *An exact method for quantifying the
  reliability of end-of-epidemic declarations in real time*, PLoS Computational Biology 16 (2020),
  e1008478, Methods (Eqs. (1)–(2)) and Results (Eqs. (5)–(9), Theorem 1),
  <https://doi.org/10.1371/journal.pcbi.1008478>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Preorder
open Domains.Biology.Omics.PseudobulkGammaPoisson (subjectPoissonKernel)
open scoped NNReal ENNReal Nat

namespace Domains.Biology.Epidemiology.RenewalEliminationProbability

/-! ### Paths of a trajectory law -/

section Traj

variable {κ : (n : ℕ) → Kernel (Π _ : Iic n, ℕ) ℕ} [∀ n, IsMarkovKernel (κ n)]

-- One step of a trajectory: the mass that `partialTraj κ m (m + 1)` puts on the restriction of a
-- path `y` to the days up to `m + 1`.
private lemma partialTraj_succ_self_singleton (y : ℕ → ℕ) (m : ℕ) (z : Π _ : Iic m, ℕ) :
    Kernel.partialTraj (X := fun _ => ℕ) κ m (m + 1) z {fun i : Iic (m + 1) => y i} =
      ({fun i : Iic m => y i} : Set (Π _ : Iic m, ℕ)).indicator
        (fun _ => κ m (fun i => y i) {y (m + 1)}) z := by
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply' _ (by fun_prop) _ (measurableSet_singleton _),
    Kernel.id_prod_apply' _ _ MeasurableSet.of_discrete,
    Kernel.map_apply' _ (by fun_prop) _ MeasurableSet.of_discrete]
  by_cases hz : z = fun i : Iic m => y i
  · subst hz
    rw [Set.indicator_of_mem (Set.mem_singleton _)]
    congr 1
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      simpa [IicProdIoc, MeasurableEquiv.piSingleton] using congrFun h ⟨m + 1, mem_Iic.2 le_rfl⟩
    · rintro rfl
      funext i
      by_cases hi : (i : ℕ) ≤ m
      · simp [IicProdIoc, hi]
      · have : (i : ℕ) = m + 1 := by have := mem_Iic.1 i.2; omega
        simp only [IicProdIoc, hi, dite_false]
        obtain ⟨i, hi'⟩ := i
        simp only at this
        subst this
        rfl
  · rw [Set.indicator_of_notMem (by simpa using hz)]
    convert measure_empty (μ := κ m z)
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    apply hz
    funext i
    simpa [IicProdIoc, mem_Iic.1 i.2] using
      congrFun h ⟨i, mem_Iic.2 ((mem_Iic.1 i.2).trans m.le_succ)⟩

-- The mass that `partialTraj κ a (a + n)`, started from the restriction of a path `y` to the days
-- up to `a`, puts on its restriction to the days up to `a + n`.
private lemma partialTraj_singleton (y : ℕ → ℕ) (a n : ℕ) :
    Kernel.partialTraj (X := fun _ => ℕ) κ a (a + n) (fun i => y i)
        {fun i : Iic (a + n) => y i} =
      ∏ i ∈ range n, κ (a + i) (fun l => y l) {y (a + i + 1)} := by
  induction n with
  | zero =>
    change Kernel.partialTraj (X := fun _ => ℕ) κ a a (fun i => y i) {fun i : Iic a => y i} = _
    rw [Kernel.partialTraj_self, Kernel.id_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _),
      range_zero, prod_empty]
  | succ n ih =>
    rw [← add_assoc, Kernel.partialTraj_succ_eq_comp (Nat.le_add_right a n),
      Kernel.comp_apply' _ _ _ (measurableSet_singleton _)]
    simp_rw [partialTraj_succ_self_singleton y (a + n)]
    rw [lintegral_indicator_const (measurableSet_singleton _), ih, prod_range_succ, mul_comm]

-- Under `traj κ a x`, the days up to `a` carry `x` almost surely.
private lemma ae_frestrictLe_traj (a : ℕ) (x : Π _ : Iic a, ℕ) :
    ∀ᵐ ω ∂(Kernel.traj (X := fun _ => ℕ) κ a x), frestrictLe a ω = x := by
  have h := Kernel.traj_map_frestrictLe_apply (X := fun _ => ℕ) (κ := κ) a a x
  rw [Kernel.partialTraj_self, Kernel.id_apply] at h
  rw [ae_iff]
  change Kernel.traj (X := fun _ => ℕ) κ a x (frestrictLe a ⁻¹' {x}ᶜ) = 0
  rw [← Measure.map_apply (measurable_frestrictLe a) MeasurableSet.of_discrete, h]
  simp

-- The probability that a trajectory started from the restriction of a path `y` to the days up to
-- `a` follows `y` on the days `a + 1, …, a + n`: the product of the one-step masses.
private lemma traj_path (y : ℕ → ℕ) (a n : ℕ) :
    Kernel.traj (X := fun _ => ℕ) κ a (fun i => y i) {ω | ∀ j, a < j → j ≤ a + n → ω j = y j} =
      ∏ i ∈ range n, κ (a + i) (fun l => y l) {y (a + i + 1)} := by
  have hset : {ω : ℕ → ℕ | ∀ j, a < j → j ≤ a + n → ω j = y j}
      =ᵐ[Kernel.traj (X := fun _ => ℕ) κ a (fun i => y i)]
      (frestrictLe (π := fun _ : ℕ => ℕ) (a + n) ⁻¹' {fun i : Iic (a + n) => y i}) := by
    filter_upwards [ae_frestrictLe_traj a (fun i => y i)] with ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      by_cases hi : (i : ℕ) ≤ a
      · exact congrFun hω ⟨i, mem_Iic.2 hi⟩
      · exact h i (not_le.1 hi) (mem_Iic.1 i.2)
    · intro h j _ hj
      exact congrFun h ⟨j, mem_Iic.2 hj⟩
  rw [measure_congr hset,
    ← Measure.map_apply (measurable_frestrictLe _) (measurableSet_singleton _),
    Kernel.traj_map_frestrictLe_apply, partialTraj_singleton]

end Traj

-- An infinite product of factors in `[0, 1]` whose partial products tend to `z` has product `z`.
private lemma hasProd_of_tendsto_of_le_one {f : ℕ → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1)
    {z : ℝ} (hz : Tendsto (fun n => ∏ i ∈ range n, f i) atTop (𝓝 z)) : HasProd f z := by
  have hanti : Antitone fun t : Finset ℕ => ∏ i ∈ t, f i := by
    intro t t' htt'
    change ∏ i ∈ t', f i ≤ ∏ i ∈ t, f i
    rw [← prod_sdiff htt']
    exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i)
      (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)
  have hseq : Antitone fun n => ∏ i ∈ range n, f i :=
    fun n m hnm => hanti (range_subset_range.2 hnm)
  refine tendsto_atTop_isGLB hanti ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, t ⊆ range N :=
      ⟨t.sup id + 1, fun i hi => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hi))⟩
    exact (hseq.le_of_tendsto hz N).trans (hanti hN)
  · exact fun b hb => ge_of_tendsto' hz fun n => hb ⟨range n, rfl⟩

/-! ### The model -/

/-- **Renewal model with a gamma prior on the reproduction number.** The parameters of the
renewal model of daily incidence with a gamma prior on the reproduction number of each look-back
window: serial-interval weights `w_u ≥ 0` (only the `w_u` with `u ≥ 1` are read, and they need not
sum to `1`), the prior `Gam(a, 1/c)` of shape `a > 0` and scale `1/c` (rate `c > 0`), and the
window length `k`.

Source: Parag, Donnelly, Jha and Thompson (2020), Methods (serial-interval probabilities `w_u`, the
`Gam(a, 1/c)` prior and the look-back window of length `k`); allowing weights that do not sum to
`1` is original to this formalization. -/
structure RenewalGammaModel where
  /-- The serial-interval weight `w_u` of a delay of `u` days. -/
  w : ℕ → ℝ
  w_nonneg : ∀ u, 0 ≤ w u
  /-- The shape `a` of the gamma prior. -/
  a : ℝ
  a_pos : 0 < a
  /-- The rate `c` of the gamma prior, whose scale is `1/c`. -/
  c : ℝ
  c_pos : 0 < c
  /-- The length `k` of the look-back window. -/
  k : ℕ

/-- **Total infectiousness of the renewal model.** For serial-interval weights `w` and an
incidence curve `I`, `Λ_s = ∑_{u=1}^{s-1} I_{s-u} w_u`, a sum over the counts of the days
`1, …, s - 1` (an empty sum, `0`, for `s ≤ 1`).

Source: Parag, Donnelly, Jha and Thompson (2020), Methods. -/
noncomputable def totalInfectiousness (w : ℕ → ℝ) (I : ℕ → ℕ) (s : ℕ) : ℝ :=
  ∑ u ∈ Ico 1 s, (I (s - u) : ℝ) * w u

-- The look-back window `τ(s) = {s - k + 1, …, s}` of length `k`, cut at day `1`.
def window (k s : ℕ) : Finset ℕ :=
  Ioc (s - k) s

-- The curve that is the history `x` up to day `j` and `0` after.
def extendHistory {j : ℕ} (x : Π _ : Iic j, ℕ) : ℕ → ℕ :=
  fun u => if h : u ≤ j then x ⟨u, mem_Iic.2 h⟩ else 0

/-- **Incidence curve extended by zeros.** For an incidence curve $I$ and a day $s$, the curve that
equals $I$ on the days $u \le s$ and $0$ on the days $u > s$: the observed curve followed by the
hypothesized zeros $I_{s+1} = I_{s+2} = \cdots = 0$.

Source: as defined on the repository page
`elimination-probability-under-a-renewal-model-with-gamma-posterior.md` in the folder
`end-of-epidemic-declaration/` of
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing/`
`inference-from-surveillance-data/`, which credits [K. V. Parag, C. A. Donnelly, R. Jha and
R. N. Thompson, *An exact method for quantifying the reliability of end-of-epidemic declarations in
real time*][parag2020exact] (Methods (Eqs. (1)–(2)) and Results (Eqs. (5)–(7), Theorem 1))
(not read; unverified). -/
def zeroExtend (I : ℕ → ℕ) (s : ℕ) : ℕ → ℕ :=
  fun u => if u ≤ s then I u else 0

theorem totalInfectiousness_nonneg {w : ℕ → ℝ} (hw : ∀ u, 0 ≤ w u) (I : ℕ → ℕ) (s : ℕ) :
    0 ≤ totalInfectiousness w I s :=
  sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _) (hw u)

-- `Λ_s` reads only the counts of the days `1, …, s - 1`.
theorem totalInfectiousness_congr (w : ℕ → ℝ) {I J : ℕ → ℕ} {s : ℕ}
    (h : ∀ u, 0 < u → u < s → I u = J u) :
    totalInfectiousness w I s = totalInfectiousness w J s := by
  unfold totalInfectiousness
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_Ico.1 hu
  rw [h (s - u) (by omega) (by omega)]

theorem extendHistory_restrict {j : ℕ} (J : ℕ → ℕ) {u : ℕ} (hu : u ≤ j) :
    extendHistory (fun i : Iic j => J i) u = J u := by
  simp [extendHistory, hu]

namespace RenewalGammaModel

variable (M : RenewalGammaModel)

-- The posterior shape `α_{τ(s)} = a + ∑_{u ∈ τ(s)} I_u`.
noncomputable def posteriorShape (I : ℕ → ℕ) (s : ℕ) : ℝ :=
  M.a + ∑ u ∈ window M.k s, (I u : ℝ)

-- The posterior scale `β_{τ(s)} = 1 / (c + ∑_{u ∈ τ(s)} Λ_u)`.
noncomputable def posteriorScale (I : ℕ → ℕ) (s : ℕ) : ℝ :=
  (M.c + ∑ u ∈ window M.k s, totalInfectiousness M.w I u)⁻¹

/-- **Parameter of the negative binomial predictive.** For an incidence curve $I$ and a day $s$, the
parameter $p = \Lambda_{s+1} \beta_{\tau(s)} / (1 + \Lambda_{s+1} \beta_{\tau(s)})$ of the one-step
posterior predictive $\mathrm{NB}(\alpha_{\tau(s)}, p)$ of the count of day $s + 1$, where
$\Lambda_{s+1}$ is the total infectiousness of day $s + 1$ and $\alpha_{\tau(s)}$ and
$\beta_{\tau(s)}$ are the shape and the scale of the gamma posterior of the reproduction number over
the look-back window $\tau(s)$.

Allowing days $s < k$, where the look-back window is cut at day $1$, is introduced here; the days
$s \ge k$, whose windows $\tau(s) = \{s - k + 1, \dots, s\}$ have $k$ days, are the intended ones.

Source: as defined on the repository page
`elimination-probability-under-a-renewal-model-with-gamma-posterior.md` in the folder
`end-of-epidemic-declaration/` of
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing/`
`inference-from-surveillance-data/`, which credits [K. V. Parag, C. A. Donnelly, R. Jha and
R. N. Thompson, *An exact method for quantifying the reliability of end-of-epidemic declarations in
real time*][parag2020exact] (Methods (Eqs. (1)–(2)) and Results (Eqs. (5)–(7), Theorem 1))
(not read; unverified). -/
noncomputable def predictiveProb (I : ℕ → ℕ) (s : ℕ) : ℝ :=
  totalInfectiousness M.w I (s + 1) * M.posteriorScale I s /
    (1 + totalInfectiousness M.w I (s + 1) * M.posteriorScale I s)

/-- **Factor of the elimination probability.** For an incidence curve $J$ and a day $j$, the factor
$(1 + \hat I_{j+1} / \alpha_{\tau(j)})^{-\alpha_{\tau(j)}}$, with
$\hat I_{j+1} = \Lambda_{j+1} \alpha_{\tau(j)} \beta_{\tau(j)}$ the mean of the one-step posterior
predictive, all computed from $J$.

Allowing days $j < k$, where the look-back window is cut at day $1$, is introduced here; the days
$j \ge k$, whose windows $\tau(j) = \{j - k + 1, \dots, j\}$ have $k$ days, are the intended ones.

Source: as defined on the repository page
`elimination-probability-under-a-renewal-model-with-gamma-posterior.md` in the folder
`end-of-epidemic-declaration/` of
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing/`
`inference-from-surveillance-data/`, which credits [K. V. Parag, C. A. Donnelly, R. Jha and
R. N. Thompson, *An exact method for quantifying the reliability of end-of-epidemic declarations in
real time*][parag2020exact] (Methods (Eqs. (1)–(2)) and Results (Eqs. (5)–(7), Theorem 1))
(not read; unverified). -/
noncomputable def eliminationFactor (J : ℕ → ℕ) (j : ℕ) : ℝ :=
  (1 + totalInfectiousness M.w J (j + 1) * (M.posteriorShape J j * M.posteriorScale J j) /
    M.posteriorShape J j) ^ (-M.posteriorShape J j)

theorem posteriorShape_pos (I : ℕ → ℕ) (s : ℕ) : 0 < M.posteriorShape I s :=
  add_pos_of_pos_of_nonneg M.a_pos (sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem posteriorScale_inv_pos (I : ℕ → ℕ) (s : ℕ) : 0 < (M.posteriorScale I s)⁻¹ := by
  rw [posteriorScale, inv_inv]
  exact add_pos_of_pos_of_nonneg M.c_pos
    (sum_nonneg fun _ _ => totalInfectiousness_nonneg M.w_nonneg _ _)

theorem posteriorScale_pos (I : ℕ → ℕ) (s : ℕ) : 0 < M.posteriorScale I s :=
  inv_pos.1 (M.posteriorScale_inv_pos I s)

/-- **Next-day incidence law of the renewal model.** For a reproduction number `R`, the law of the
count of day `j + 1` given the counts `x_0, …, x_j` of the days `0, …, j`: the Poisson law of mean
`Λ_{j+1} R`, where `Λ_{j+1} = ∑_{u=1}^{j} x_{j+1-u} w_u` is the total infectiousness of the curve
that is `x` up to day `j` and `0` after, and a negative mean is read as `0`. The count of day `0` is
not read.

Source: Parag, Donnelly, Jha and Thompson (2020), Methods (`I_s ∼ Poiss(R_{s-1} Λ_s)`), here with a
reproduction number that does not depend on the day; reading a negative mean as `0` is original to
this formalization. -/
noncomputable def incidenceKernel (R : ℝ) (j : ℕ) : Kernel (Π _ : Iic j, ℕ) ℕ :=
  Kernel.ofFunOfCountable fun x : Π _ : Iic j, ℕ =>
    poissonMeasure (totalInfectiousness M.w (extendHistory x) (j + 1) * R).toNNReal

instance (R : ℝ) (j : ℕ) : IsMarkovKernel (M.incidenceKernel R j) :=
  ⟨fun _ => by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

/-- **One-step posterior predictive of the renewal model with gamma posterior.** Given the counts
`x_0, …, x_j` of the days `0, …, j`, the law of the count of day `j + 1`: the Poisson law of mean
`Λ_{j+1} R` mixed over `R ∼ Gam(α_{τ(j)}, β_{τ(j)})` (shape and scale), where, for the curve that is
`x` up to day `j` and `0` after, `Λ_u` is the total infectiousness, `τ(j) = {j - k + 1, …, j}` is
the look-back window cut at day `1`, `α_{τ(j)} = a + ∑_{u ∈ τ(j)} x_u` and
`β_{τ(j)} = 1 / (c + ∑_{u ∈ τ(j)} Λ_u)`. The mixing law is Mathlib's `gammaMeasure` of shape
`α_{τ(j)}` and rate `1 / β_{τ(j)}`; a negative mean is read as `0`, and the count of day `0` is not
read.

Source: Parag, Donnelly, Jha and Thompson (2020), Methods: the posterior predictive of the next
count, the Poisson renewal model marginalised over the gamma posterior of Eq. (1); cutting the
window at day `1` and reading a negative mean as `0` are original to this formalization. -/
noncomputable def posteriorPredictive (j : ℕ) : Kernel (Π _ : Iic j, ℕ) ℕ :=
  Kernel.ofFunOfCountable fun x : Π _ : Iic j, ℕ =>
    subjectPoissonKernel (totalInfectiousness M.w (extendHistory x) (j + 1)) ∘ₘ
      gammaMeasure (M.posteriorShape (extendHistory x) j) (M.posteriorScale (extendHistory x) j)⁻¹

instance (j : ℕ) : IsMarkovKernel (M.posteriorPredictive j) := by
  refine ⟨fun x => ?_⟩
  have := isProbabilityMeasure_gammaMeasure (M.posteriorShape_pos (extendHistory x) j)
    (M.posteriorScale_inv_pos (extendHistory x) j)
  change IsProbabilityMeasure (_ ∘ₘ gammaMeasure _ _)
  infer_instance

-- The posterior predictive is the next-day incidence law mixed over the posterior.
theorem posteriorPredictive_apply (j : ℕ) (x : Π _ : Iic j, ℕ) :
    M.posteriorPredictive j x = (gammaMeasure (M.posteriorShape (extendHistory x) j)
      (M.posteriorScale (extendHistory x) j)⁻¹).bind (fun R => M.incidenceKernel R j x) :=
  rfl

/-- **Elimination probability of the renewal model with gamma posterior.** For an incidence curve
`I` and a day `s`, `z_s` is the probability that the count of every day `j > s` is `0`, under the
law of the curve in which the counts of the days `0, …, s` are those of `I` and, for every
`j ≥ s`, the count of day `j + 1` given those of the days `0, …, j` follows their one-step
posterior predictive `posteriorPredictive j`: the Ionescu–Tulcea trajectory law
`ProbabilityTheory.Kernel.traj` of these kernels started from the counts of `I` up to day `s`.
The counts of `I` after day `s` and the count of day `0` are not read.

Source: Parag, Donnelly, Jha and Thompson (2020), Results, Eq. (5) (the probability that
`I_{s+1} = I_{s+2} = ⋯ = 0` given `I_1, …, I_s`) and Eq. (7) (the one-step predictive factors,
each conditioning on the observed curve followed by hypothesized zeros); the trajectory law is
original to this formalization. -/
noncomputable def eliminationProbability (I : ℕ → ℕ) (s : ℕ) : ℝ :=
  (Kernel.traj (X := fun _ => ℕ) M.posteriorPredictive s (fun i => I i)).real
    {ω | ∀ j, s < j → ω j = 0}

/-- **End-of-epidemic declaration time of the renewal model with gamma posterior.** For a
confidence level `μ`, in percent, and an incidence curve, the first day `s ≥ 1` at which the
elimination probability `z_s` of the curve is at least `μ / 100`, and `⊤` when there is no such
day: Mathlib's hitting time `hittingAfter` of the values `≥ μ / 100` from day `1` on.

Source: Parag, Donnelly, Jha and Thompson (2020), Results, Eq. (6); counting from day `1` and the
value `⊤` are original to this formalization. -/
noncomputable def declarationTime (μ : ℝ) : (ℕ → ℕ) → WithTop ℕ :=
  hittingAfter (fun s I => M.eliminationProbability I s) (Set.Ici (μ / 100)) 1

-- The likelihood `L(R)` of the counts of the window `τ(s)`: the probability, under the renewal
-- model with reproduction number `R` from day `s - k + 1` on (from day `1` on if `s < k`) and the
-- counts of the earlier days fixed at those of `I`, that the counts of the days of `τ(s)` are
-- those of `I`.
noncomputable def windowLikelihood (I : ℕ → ℕ) (s : ℕ) (R : ℝ) : ℝ :=
  (Kernel.traj (X := fun _ => ℕ) (M.incidenceKernel R) (s - M.k) (fun i => I i)).real
    {ω | ∀ u ∈ window M.k s, ω u = I u}

/-! ### The quantities of day `j` read only the counts of the days `1, …, j` -/

theorem posteriorShape_congr {I J : ℕ → ℕ} {j : ℕ} (h : ∀ u, 0 < u → u ≤ j → I u = J u) :
    M.posteriorShape I j = M.posteriorShape J j := by
  unfold posteriorShape
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_Ioc.1 hu
  rw [h u (by omega) hu.2]

theorem posteriorScale_congr {I J : ℕ → ℕ} {j : ℕ} (h : ∀ u, 0 < u → u ≤ j → I u = J u) :
    M.posteriorScale I j = M.posteriorScale J j := by
  unfold posteriorScale
  congr 2
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_Ioc.1 hu
  exact totalInfectiousness_congr M.w fun v hv hvu => h v hv (by omega)

theorem totalInfectiousness_succ_congr {I J : ℕ → ℕ} {j : ℕ}
    (h : ∀ u, 0 < u → u ≤ j → I u = J u) :
    totalInfectiousness M.w I (j + 1) = totalInfectiousness M.w J (j + 1) :=
  totalInfectiousness_congr M.w fun v hv _ => h v hv (by omega)

theorem eliminationFactor_congr {I J : ℕ → ℕ} {j : ℕ} (h : ∀ u, 0 < u → u ≤ j → I u = J u) :
    M.eliminationFactor I j = M.eliminationFactor J j := by
  unfold eliminationFactor
  rw [M.posteriorShape_congr h, M.posteriorScale_congr h, M.totalInfectiousness_succ_congr h]

-- The factor of day `s` along the zero-extended curve is that of the observed curve.
theorem eliminationFactor_zeroExtend_self (I : ℕ → ℕ) (s : ℕ) :
    M.eliminationFactor (zeroExtend I s) s = M.eliminationFactor I s :=
  M.eliminationFactor_congr fun u _ hu => by simp [zeroExtend, hu]

/-! ### The negative binomial predictive -/

-- The gamma–Poisson mixture is the negative binomial law of size `α_{τ(j)}` and mean
-- `Λ_{j+1} α_{τ(j)} β_{τ(j)}`.
theorem posteriorPredictive_eq_negBinomialMeasure (j : ℕ) (x : Π _ : Iic j, ℕ) :
    M.posteriorPredictive j x = negBinomialMeasure (M.posteriorShape (extendHistory x) j)
      (totalInfectiousness M.w (extendHistory x) (j + 1) *
        (M.posteriorShape (extendHistory x) j * M.posteriorScale (extendHistory x) j)) := by
  set A := M.posteriorShape (extendHistory x) j
  set B := M.posteriorScale (extendHistory x) j
  have hA : 0 < A := M.posteriorShape_pos _ _
  have hB : 0 < B := M.posteriorScale_pos _ _
  have h := Domains.Biology.Omics.PseudobulkGammaPoisson.negBinomialMeasure_eq_comp
    (α := A⁻¹) (q := A * B) (inv_pos.2 hA) (mul_pos hA hB)
    (totalInfectiousness_nonneg M.w_nonneg (extendHistory x) (j + 1))
  rw [inv_inv] at h
  rw [h, Domains.Biology.Omics.PseudobulkGammaPoisson.subjectLaw, inv_inv,
    show A * B * A⁻¹ = B by field_simp]
  rfl

-- The posterior predictive of the observed counts up to day `s`.
theorem posteriorPredictive_restrict (I : ℕ → ℕ) (s : ℕ) :
    M.posteriorPredictive s (fun i => I i) = negBinomialMeasure (M.posteriorShape I s)
      (totalInfectiousness M.w I (s + 1) * (M.posteriorShape I s * M.posteriorScale I s)) := by
  have hag : ∀ u, 0 < u → u ≤ s → extendHistory (fun l : Iic s => I l) u = I u :=
    fun u _ hu => extendHistory_restrict _ hu
  rw [posteriorPredictive_eq_negBinomialMeasure, M.posteriorShape_congr hag,
    M.posteriorScale_congr hag, M.totalInfectiousness_succ_congr hag]

-- The zero class of the posterior predictive is the factor of the day.
theorem posteriorPredictive_singleton_zero (j : ℕ) (x : Π _ : Iic j, ℕ) :
    M.posteriorPredictive j x {0} = ENNReal.ofReal (M.eliminationFactor (extendHistory x) j) := by
  rw [posteriorPredictive_eq_negBinomialMeasure, negBinomialMeasure_singleton,
    negBinomialReal_zero]
  congr 1
  set A := M.posteriorShape (extendHistory x) j
  set μ := totalInfectiousness M.w (extendHistory x) (j + 1) *
    (A * M.posteriorScale (extendHistory x) j)
  have hA : 0 < A := M.posteriorShape_pos _ _
  have hμ : 0 ≤ μ := mul_nonneg (totalInfectiousness_nonneg M.w_nonneg _ _)
    (mul_pos hA (M.posteriorScale_pos _ _)).le
  have h : A / (A + μ) = (1 + μ / A)⁻¹ := by field_simp
  rw [eliminationFactor, h, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

theorem eliminationFactor_pos (J : ℕ → ℕ) (j : ℕ) : 0 < M.eliminationFactor J j := by
  have hA := M.posteriorShape_pos J j
  have hμ := mul_nonneg (totalInfectiousness_nonneg M.w_nonneg J (j + 1))
    (mul_pos hA (M.posteriorScale_pos J j)).le
  unfold eliminationFactor
  positivity

theorem eliminationFactor_le_one (J : ℕ → ℕ) (j : ℕ) : M.eliminationFactor J j ≤ 1 := by
  have hA := M.posteriorShape_pos J j
  have hμ := mul_nonneg (totalInfectiousness_nonneg M.w_nonneg J (j + 1))
    (mul_pos hA (M.posteriorScale_pos J j)).le
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (div_nonneg hμ hA.le))
    (neg_nonpos.2 hA.le)

-- The predictive of the observed counts up to day `s` is `NB(α_{τ(s)}, p)`.
theorem posteriorPredictive_real_singleton (I : ℕ → ℕ) (s y : ℕ) :
    (M.posteriorPredictive s fun i => I i).real {y} =
      negBinomialPMF (M.posteriorShape I s) (1 - M.predictiveProb I s) y := by
  have hA := M.posteriorShape_pos I s
  have hB := M.posteriorScale_pos I s
  have hΛ := totalInfectiousness_nonneg M.w_nonneg I (s + 1)
  have hμ := mul_nonneg hΛ (mul_pos hA hB).le
  rw [posteriorPredictive_restrict, negBinomialMeasure_real_singleton hA hμ,
    negBinomialReal_eq_negBinomialPMF hA hμ]
  congr 1
  have h1 : 0 < 1 + totalInfectiousness M.w I (s + 1) * M.posteriorScale I s := by positivity
  unfold predictiveProb
  field_simp
  ring

-- The predictive of the observed counts up to day `s` has mean `Λ_{s+1} α_{τ(s)} β_{τ(s)}`.
theorem integral_posteriorPredictive (I : ℕ → ℕ) (s : ℕ) :
    ∫ y, (y : ℝ) ∂(M.posteriorPredictive s fun i => I i) =
      totalInfectiousness M.w I (s + 1) * (M.posteriorShape I s * M.posteriorScale I s) := by
  rw [posteriorPredictive_restrict, integral_negBinomialMeasure (M.posteriorShape_pos I s)
    (mul_nonneg (totalInfectiousness_nonneg M.w_nonneg I (s + 1))
      (mul_pos (M.posteriorShape_pos I s) (M.posteriorScale_pos I s)).le)]

/-! ### The elimination probability as an infinite product -/

-- The zero class of the predictive of the zero-extended curve on day `s + i`.
private lemma posteriorPredictive_zeroExtend (I : ℕ → ℕ) (s i : ℕ) :
    M.posteriorPredictive (s + i) (fun l => zeroExtend I s l) {zeroExtend I s (s + i + 1)} =
      ENNReal.ofReal (M.eliminationFactor (zeroExtend I s) (s + i)) := by
  have h0 : zeroExtend I s (s + i + 1) = 0 := by simp [zeroExtend]
  rw [h0, posteriorPredictive_singleton_zero]
  exact congrArg ENNReal.ofReal
    (M.eliminationFactor_congr fun u _ hu => extendHistory_restrict _ hu)

-- `z_s` is the product of the factors of the days `j ≥ s` along the zero-extended curve.
theorem hasProd_eliminationFactor (I : ℕ → ℕ) (s : ℕ) :
    HasProd (fun i => M.eliminationFactor (zeroExtend I s) (s + i))
      (M.eliminationProbability I s) := by
  set y := zeroExtend I s
  set P := Kernel.traj (X := fun _ => ℕ) M.posteriorPredictive s (fun i => I i)
  have hx : (fun i : Iic s => I i) = fun i : Iic s => y i := by
    funext i
    simp [y, zeroExtend, mem_Iic.1 i.2]
  set E : ℕ → Set (ℕ → ℕ) := fun n => {ω | ∀ j, s < j → j ≤ s + n → ω j = y j}
  have hE : {ω : ℕ → ℕ | ∀ j, s < j → ω j = 0} = ⋂ n, E n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, E, y, zeroExtend]
    constructor
    · intro h n j hj _
      rw [ite_eq_right (by omega)]
      exact h j hj
    · intro h j hj
      have := h (j - s) j hj (by omega)
      rwa [ite_eq_right (by omega)] at this
  have hPE : ∀ n, P (E n) = ∏ i ∈ range n, ENNReal.ofReal (M.eliminationFactor y (s + i)) := by
    intro n
    simp only [P, E, hx]
    rw [traj_path]
    exact prod_congr rfl fun i _ => M.posteriorPredictive_zeroExtend I s i
  have hanti : Antitone E := fun n m hnm ω hω j hj hjm => hω j hj (by omega)
  have hmeas : ∀ n, NullMeasurableSet (E n) P := fun n => by
    refine MeasurableSet.nullMeasurableSet ?_
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have ht := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top P _⟩
  rw [← hE] at ht
  have hreal : Tendsto (fun n => ∏ i ∈ range n, M.eliminationFactor y (s + i)) atTop
      (𝓝 (M.eliminationProbability I s)) := by
    refine ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht).congr fun n => ?_
    simp only [Function.comp_apply, hPE, ENNReal.toReal_prod]
    exact prod_congr rfl fun i _ => ENNReal.toReal_ofReal (M.eliminationFactor_pos y (s + i)).le
  exact hasProd_of_tendsto_of_le_one (fun i => (M.eliminationFactor_pos y (s + i)).le)
    (fun i => M.eliminationFactor_le_one y (s + i)) hreal

/-! ### The declaration time is a stopping time -/

theorem isStoppingTime_declarationTime (μ : ℝ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) (M.declarationTime μ) := by
  refine Adapted.isStoppingTime_hittingAfter (fun s => ?_) measurableSet_Ici
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hg : Measurable fun x : Π _ : Iic s, ℕ =>
      (Kernel.traj (X := fun _ => ℕ) M.posteriorPredictive s x).real {ω | ∀ j, s < j → ω j = 0} :=
    Measurable.of_discrete
  exact hg.comp (comap_measurable _)

/-! ### Conjugacy -/

open MathlibExt.Biology.Omics.HierarchicalCount MathlibExt.Biology.Omics.HierarchicalCountPooled

-- By the chain rule, the window likelihood is the product of the Poisson masses of the window
-- days.
theorem windowLikelihood_eq_prod_real (I : ℕ → ℕ) (s : ℕ) (R : ℝ) :
    M.windowLikelihood I s R = ∏ u ∈ window M.k s,
      (poissonMeasure (totalInfectiousness M.w I u * R).toNNReal).real {I u} := by
  set a := s - M.k
  have hset : {ω : ℕ → ℕ | ∀ u ∈ window M.k s, ω u = I u} =
      {ω | ∀ j, a < j → j ≤ a + (s - a) → ω j = I j} := by
    ext ω
    simp only [window, mem_Ioc, Set.mem_ofPred_eq]
    exact ⟨fun h j hj hjs => h j ⟨hj, by omega⟩, fun h u hu => h u hu.1 (by omega)⟩
  rw [windowLikelihood, measureReal_def, hset, traj_path, ENNReal.toReal_prod]
  have hwin : window M.k s = Ico (a + 1) (s + 1) := by
    ext u
    simp only [window, mem_Ioc, mem_Ico, a]
    omega
  rw [hwin, prod_Ico_eq_prod_range, show s + 1 - (a + 1) = s - a by omega]
  refine prod_congr rfl fun i _ => ?_
  rw [show a + 1 + i = a + i + 1 by ring]
  change (poissonMeasure _).real {I (a + i + 1)} = _
  rw [M.totalInfectiousness_succ_congr (I := extendHistory fun l : Iic (a + i) => I l) (J := I)
    fun u _ hu => extendHistory_restrict _ hu]

theorem windowLikelihood_eq_prod (I : ℕ → ℕ) (s : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    M.windowLikelihood I s R =
      ∏ u ∈ window M.k s, poissonExposureLik (totalInfectiousness M.w I u) (I u) R := by
  rw [windowLikelihood_eq_prod_real]
  refine prod_congr rfl fun u _ => ?_
  rw [poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (mul_nonneg (totalInfectiousness_nonneg M.w_nonneg _ _) hR)]
  rfl

-- A window day with no infectiousness and a positive count makes the likelihood vanish.
theorem windowLikelihood_eq_zero {I : ℕ → ℕ} {s : ℕ}
    (h : ∃ u ∈ window M.k s, totalInfectiousness M.w I u = 0 ∧ I u ≠ 0) (R : ℝ) :
    M.windowLikelihood I s R = 0 := by
  obtain ⟨u, hu, hΛ, hI⟩ := h
  rw [windowLikelihood_eq_prod_real]
  refine prod_eq_zero hu ?_
  rw [hΛ, zero_mul, Real.toNNReal_zero, poissonMeasure_real_singleton]
  simp [hI]

-- Conjugacy: the posterior density of `R` given the window counts is the `Gam(α, β)` density.
theorem posterior_windowLikelihood (I : ℕ → ℕ) (s : ℕ)
    (hpos : ∀ u ∈ window M.k s, totalInfectiousness M.w I u = 0 → I u = 0) (R : ℝ) :
    M.windowLikelihood I s R * gammaPDFReal M.a M.c R /
        ∫ r, M.windowLikelihood I s r ∂gammaMeasure M.a M.c =
      gammaPDFReal (M.posteriorShape I s) (M.posteriorScale I s)⁻¹ R := by
  classical
  -- The window days of positive infectiousness; the others have no cases, by `hpos`.
  obtain ⟨T, hTdef⟩ : ∃ T : Finset ℕ,
      T = (window M.k s).filter (fun u => 0 < totalInfectiousness M.w I u) := ⟨_, rfl⟩
  have hTsub : T ⊆ window M.k s := hTdef ▸ filter_subset _ _
  have hmem : ∀ v ∈ T, 0 < totalInfectiousness M.w I v := by
    rw [hTdef]
    exact fun v hv => (mem_filter.1 hv).2
  have hzero : ∀ u ∈ window M.k s, u ∉ T → totalInfectiousness M.w I u = 0 ∧ I u = 0 := by
    intro u hu hT
    have hΛ : totalInfectiousness M.w I u = 0 :=
      le_antisymm (not_lt.1 fun h => hT (by rw [hTdef]; exact mem_filter.2 ⟨hu, h⟩))
        (totalInfectiousness_nonneg M.w_nonneg I u)
    exact ⟨hΛ, hpos u hu hΛ⟩
  have hprod : ∀ r, 0 ≤ r → M.windowLikelihood I s r =
      pooledLik (fun u : T => totalInfectiousness M.w I u) (fun u : T => I u) r := by
    intro r hr
    rw [M.windowLikelihood_eq_prod I s hr, pooledLik,
      prod_coe_sort T (fun u => poissonExposureLik (totalInfectiousness M.w I u) (I u) r)]
    refine (prod_subset hTsub fun u hu hT => ?_).symm
    obtain ⟨hΛ, hI⟩ := hzero u hu hT
    simp [poissonExposureLik, hΛ, hI]
  have hint : ∫ r, M.windowLikelihood I s r ∂gammaMeasure M.a M.c =
      pooledMarginalLik M.a M.c (fun u : T => totalInfectiousness M.w I u) (fun u : T => I u) := by
    rw [pooledMarginalLik]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_gammaMeasure M.a M.c] with r hr
    exact hprod r hr
  rcases lt_or_ge R 0 with hR | hR
  · simp [gammaPDFReal, not_le.2 hR]
  rw [hprod R hR, hint,
    pooledPosterior_eq_gammaPDFReal M.a_pos M.c_pos fun u : T => hmem u u.2]
  congr 1
  · rw [posteriorShape, Nat.cast_sum, sum_coe_sort T (fun u => ((I u : ℕ) : ℝ))]
    congr 1
    exact sum_subset hTsub fun u hu hT => by simp [(hzero u hu hT).2]
  · rw [posteriorScale, inv_inv, sum_coe_sort T (totalInfectiousness M.w I)]
    congr 1
    exact sum_subset hTsub fun u hu hT => (hzero u hu hT).1

/-! ### The elimination probability theorem -/

/-- **Elimination probability under a renewal model with gamma posterior.** Let `M` be a renewal
model with weights `w_u ≥ 0`, prior `Gam(a, 1/c)` (shape `a > 0`, scale `1/c` with `c > 0`) and
window length `k`, let `I` be an incidence curve, `Λ_u` its total infectiousness, and `s` a day.
Write `τ(s) = {s - k + 1, …, s}` for the window cut at day `1`, `α = a + ∑_{u ∈ τ(s)} I_u`
(`posteriorShape`), `β = 1 / (c + ∑_{u ∈ τ(s)} Λ_u)` (`posteriorScale`), `R̂ = α β` and
`p = Λ_{s+1} β / (1 + Λ_{s+1} β)` (`predictiveProb`). Then:

1. **Conjugate posterior.** Let `L(R)` (`windowLikelihood`) be the probability, under the renewal
   model (`incidenceKernel`) with reproduction number `R` from day `s - k + 1` on (from day `1` on
   if `s < k`) and the counts of the earlier days fixed at those of `I`, that the counts of the
   days of `τ(s)` are those of `I`. If every day `u ∈ τ(s)` with `Λ_u = 0` has `I_u = 0`, then
   at every real `R` the posterior density `L(R) π(R) / ∫ L π` of `R`, for the density `π` of the
   prior `Gam(a, 1/c)`, is the density of `Gam(α, β)` (shape `α` and scale `β`, which is rate
   `1/β` in Mathlib's `gammaPDFReal`). A window day with `Λ_u = 0` and `I_u > 0`, which the
   condition excludes, makes `L` vanish at every `R` (a separate lemma,
   `windowLikelihood_eq_zero`).
2. **Posterior mean.** The law `Gam(α, β)` has mean `R̂ = α β`.
3. **Negative binomial predictive.** The posterior predictive of `I_{s+1}` given the counts of `I`
   up to day `s` (`posteriorPredictive`) is `NB(α, p)`: it puts mass
   `α⁽ʸ⁾ / y! · (1 - p) ^ α · p ^ y`, with `α⁽ʸ⁾ = α (α + 1) ⋯ (α + y - 1)`, on each count `y`,
   and its zero class is `(1 - p) ^ α`. This is MathlibExt's `negBinomialPMF α (1 - p) y`, whose
   second argument `q = 1 - p` is the success probability of its mass
   `α⁽ʸ⁾ / y! · q ^ α · (1 - q) ^ y`.
4. **Predictive mean.** That predictive has mean `Î_{s+1} = Λ_{s+1} R̂`.
5. **Elimination probability.** The probability `z_s` (`eliminationProbability`) that
   `I_{s+1} = I_{s+2} = ⋯ = 0`, when each count after day `s` is drawn from the posterior
   predictive of the counts before it, is the infinite product over the days `j ≥ s` of
   `(1 + Î_{j+1} / α_{τ(j)}) ^ (-α_{τ(j)})` (`eliminationFactor`), where `α_{τ(j)}`,
   `β_{τ(j)}`, `Λ_{j+1}` and `Î_{j+1} = Λ_{j+1} α_{τ(j)} β_{τ(j)}` are those of the curve
   `zeroExtend I s`, which is `I` up to day `s` and `0` after. The product is a `HasProd`: its
   partial products converge to `z_s`, a limit that may be `0`. The factor of day `s` is that of
   `I` itself (`eliminationFactor_zeroExtend_self`).
6. **Declaration time.** For every `μ`, the first day `t_μ ≥ 1` with `z_{t_μ} ≥ μ / 100`
   (`declarationTime`, `⊤` when there is none) is a stopping time for the filtration of the
   counts of the days up to each day.

Source: Parag, Donnelly, Jha and Thompson (2020), Methods, Eq. (1) and the text after it for items
1 and 2 and Eq. (2) and the text after it for items 3 and 4, and Results, Eqs. (5) and (7)–(9) and
Theorem 1 for item 5 and Eq. (6) for the day `t_μ` of item 6, which the source calls the solution
of an optimal stopping time problem; the condition of item 1, cutting the window at day `1`,
counting from day `1` in item 6 and the filtration of item 6 are original to this
formalization. -/
theorem hasProd_eliminationProbability (I : ℕ → ℕ) (s : ℕ) :
    ((∀ u ∈ window M.k s, totalInfectiousness M.w I u = 0 → I u = 0) →
      ∀ R : ℝ, M.windowLikelihood I s R * gammaPDFReal M.a M.c R /
          ∫ r, M.windowLikelihood I s r ∂gammaMeasure M.a M.c =
        gammaPDFReal (M.posteriorShape I s) (M.posteriorScale I s)⁻¹ R) ∧
    ∫ R, R ∂gammaMeasure (M.posteriorShape I s) (M.posteriorScale I s)⁻¹ =
      M.posteriorShape I s * M.posteriorScale I s ∧
    (∀ y : ℕ, (M.posteriorPredictive s fun i => I i).real {y} =
      negBinomialPMF (M.posteriorShape I s) (1 - M.predictiveProb I s) y) ∧
    ∫ y, (y : ℝ) ∂(M.posteriorPredictive s fun i => I i) =
      totalInfectiousness M.w I (s + 1) * (M.posteriorShape I s * M.posteriorScale I s) ∧
    HasProd (fun i => M.eliminationFactor (zeroExtend I s) (s + i))
      (M.eliminationProbability I s) ∧
    ∀ μ : ℝ, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) (M.declarationTime μ) := by
  refine ⟨M.posterior_windowLikelihood I s, ?_, M.posteriorPredictive_real_singleton I s,
    M.integral_posteriorPredictive I s, M.hasProd_eliminationFactor I s,
    M.isStoppingTime_declarationTime⟩
  rw [integral_id_gammaMeasure (M.posteriorShape_pos I s) (M.posteriorScale_inv_pos I s),
    div_inv_eq_mul]

end RenewalGammaModel

end Domains.Biology.Epidemiology.RenewalEliminationProbability
