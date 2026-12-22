/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics
import MathlibExt.Probability.MarkovChain.LyapunovReturn
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-!
# Logarithmic drift of genome size under duplications and deletions

Fischer, Bernard, Beslon and Knibbe model the size `s ∈ ℕ` of a genome, in bases, under four
kinds of mutations. From size `s`:

* a **small insertion** adds `1, …, l_ins` bases, with a law that does not depend on `s`;
* a **small deletion** removes `1, …, l_sdel` bases, with a law that does not depend on `s`, and
  a deletion that would go below `0` ends at `0`;
* a **duplication** gives a size uniform on `{s + 1, …, 2s}`;
* a **large deletion** gives a size uniform on `{0, …, s - 1}`;

and at size `0` the size stays `0`, except after a small insertion. Mutations of the four kinds
occur at per-base rates `μ_ins, μ_sdel, μ_dup, μ_ldel`, so that each mutation is of a given kind
with probability `μ_kind / μ`, `μ` the total rate. `GenomeSizeModel.oneMutationKernel` is the
Markov kernel `M_1` of the size after one mutation, and `(M.oneMutationKernel ^ n) s₀` the law of
the size `S_n` after `n` mutations from size `s₀`.

Write `Δ(s) = E[log S_{n+1} | S_n = s] - log s` (`expectedLogChange`), with `log 0 = 0`, which is
Mathlib's convention for `Real.log`.

## Main results

* Property 1: given the kind of the next mutation, as `s → ∞`, `Δ(s) → -1` for a large deletion
  (`tendsto_expectedLogChange_largeDeletionLaw`), `Δ(s) → 2 log 2 - 1` for a duplication
  (`tendsto_expectedLogChange_duplicationLaw`) and `Δ(s) → 0` for a small insertion or deletion
  (`tendsto_expectedLogChange_smallInsertionLaw`, `tendsto_expectedLogChange_smallDeletionLaw`).
  Unconditionally, `Δ(s) → ((2 log 2 - 1) μ_dup - μ_ldel) / μ`
  (`GenomeSizeModel.tendsto_expectedLogChange_oneMutationLaw`).
* Lemma 2 (`GenomeSizeModel.exists_logDrift_and_hitting_bound`): if
  `(2 log 2 - 1) μ_dup < μ_ldel`, there are `δ > 0`, `ε' > 0` and a threshold `s̃` with
  `E[log S_{n+1} | S_n = s] ≤ log s - δ` for `s ≥ s̃`, and, for every initial size `s₀` and every
  `n`, `P_{s₀}(S_n ≤ s̃) ≥ ε'` if `s₀ ≤ s̃` and
  `P_{s₀}(S_n ≤ s̃) ≥ ε' (1 - log s₀ / (log s̃ + n δ))` if `s₀ > s̃`.

## Implementation notes

The two limits for duplications and large deletions are averages of `log` over `{s + 1, …, 2s}`
and `{0, …, s - 1}`, that is `(log (2s)! - log s!) / s` and `(log s! - log s) / s`, and follow from
`MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics`. The bounds of Lemma 2 follow from
the drift by `MathlibExt.Probability.MarkovChain.LyapunovReturn` with `V = log` and the set
`{s ≤ s̃}`: a large deletion from `s ≤ s̃` stays at most `s̃`, and a mutation from `s ≤ s̃` ends at
most at `2 s̃ + l_ins`, which gives the uniform bound for `s₀ ≤ s̃`; the paper obtains it from the
return times of an aggregated chain instead.

## References

* S. Fischer, S. Bernard, G. Beslon and C. Knibbe, *A model for genome size evolution*, Bulletin
  of Mathematical Biology 76(9) (2014), 2249–2291, open access (CC BY 4.0), PMC4153982, the
  version read: Section 2, "Definition of the Model" (the four mutations, the rules at size `0`,
  the probabilities `μ_kind / μ` and Definition 1, the matrix `M_1`), "Fundamental Properties of
  the Gain and Loss Distributions" (Property 1), Section 3, "Sketch of the Proof" (Lemma 2), and
  Appendix 1 (Property 5, the detailed version of Property 1, and the proof of Lemma 2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.GenomeSizeLogDrift

/-- **Size after a small insertion.** Let $q = (q_0, \dots, q_{l-1})$ be a probability vector.
From size $s$, a small insertion adds $j + 1$ bases with probability $q_j$, for
$j = 0, \dots, l - 1$; so it adds between $1$ and $l$ bases, with a law that does not depend
on $s$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Section 2, "Definition of the Model" (small insertions) (not read; unverified). -/
noncomputable def smallInsertionLaw {l : ℕ} (q : PMF (Fin l)) (s : ℕ) : Measure ℕ :=
  ∑ j, q j • Measure.dirac (s + (j + 1))

/-- **Size after a small deletion.** Let $q = (q_0, \dots, q_{l-1})$ be a probability vector.
From size $s$, a small deletion removes $j + 1$ bases with probability $q_j$, for
$j = 0, \dots, l - 1$, ending at size $\max(s - j - 1, 0)$; so it removes between $1$ and $l$
bases, with a law that does not depend on $s$, a deletion that would go below $0$ ends at $0$,
and from size $0$ the size stays $0$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Section 2, "Definition of the Model" (small deletions) (not read; unverified). -/
noncomputable def smallDeletionLaw {l : ℕ} (q : PMF (Fin l)) (s : ℕ) : Measure ℕ :=
  ∑ j, q j • Measure.dirac (s - (j + 1))

/-- **Size after a duplication.** From size $s \ge 1$, the size after a duplication is uniform
on $\{s + 1, \dots, 2s\}$; from size $0$ it stays $0$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Section 2, "Definition of the Model" (duplications) (not read; unverified). -/
noncomputable def duplicationLaw (s : ℕ) : Measure ℕ :=
  if s = 0 then Measure.dirac 0
  else (s : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.Icc (s + 1) (2 * s), Measure.dirac k

/-- **Size after a large deletion.** From size $s \ge 1$, the size after a large deletion is
uniform on $\{0, \dots, s - 1\}$; from size $0$ it stays $0$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Section 2, "Definition of the Model" (large deletions) (not read; unverified). -/
noncomputable def largeDeletionLaw (s : ℕ) : Measure ℕ :=
  if s = 0 then Measure.dirac 0
  else (s : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range s, Measure.dirac k

/-- **Expected change of the log size.** For a measure $\nu$ on the sizes $\mathbb N$ and a size
$s$, `expectedLogChange ν s` is $\int \log x \, d\nu(x) - \log s$, with $\log 0$ read as $0$, as
in the source's Remark 1, and the integral read as $0$ when $\log$ is not integrable against
$\nu$. When $\nu$ is the law of $S_{n+1}$ given $S_n = s$, this is
$\Delta(s) = \mathbb E[\log S_{n+1} \mid S_n = s] - \log s$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Property 1 (the jump $\Delta(s)$ in logarithmic scale) and Appendix 1,
Remark 1 ($\log 0 = 0$) (not read; unverified). -/
noncomputable def expectedLogChange (ν : Measure ℕ) (s : ℕ) : ℝ :=
  ∫ x, Real.log x ∂ν - Real.log s

/-- **Parameters of the genome size model.** The largest numbers $l_{\mathrm{ins}}$ and
$l_{\mathrm{sdel}}$ of bases that a small insertion adds and a small deletion removes; the laws
of these numbers, on $\{1, \dots, l_{\mathrm{ins}}\}$ and $\{1, \dots, l_{\mathrm{sdel}}\}$;
and the per-base rates
$\mu_{\mathrm{ins}}, \mu_{\mathrm{sdel}}, \mu_{\mathrm{dup}}, \mu_{\mathrm{ldel}}$ of small
insertions, small deletions, duplications and large deletions, with a positive total.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Section 2, "Definition of the Model" (not read; unverified). -/
structure GenomeSizeModel where
  /-- The largest number of bases a small insertion adds. -/
  lIns : ℕ
  /-- The largest number of bases a small deletion removes. -/
  lSdel : ℕ
  /-- The law of the number of bases a small insertion adds: `j + 1` bases with probability
  `insSize j`. -/
  insSize : PMF (Fin lIns)
  /-- The law of the number of bases a small deletion removes: `j + 1` bases with probability
  `sdelSize j`. -/
  sdelSize : PMF (Fin lSdel)
  /-- The per-base rate of small insertions. -/
  insRate : ℝ≥0
  /-- The per-base rate of small deletions. -/
  sdelRate : ℝ≥0
  /-- The per-base rate of duplications. -/
  dupRate : ℝ≥0
  /-- The per-base rate of large deletions. -/
  ldelRate : ℝ≥0
  /-- The total rate is positive. -/
  totalRate_pos : 0 < insRate + sdelRate + dupRate + ldelRate

namespace GenomeSizeModel

variable (M : GenomeSizeModel)

/-- **Total per-base mutation rate**
$\mu = \mu_{\mathrm{ins}} + \mu_{\mathrm{sdel}} + \mu_{\mathrm{dup}} + \mu_{\mathrm{ldel}}$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Section 2, "Definition of the Model" (not read; unverified). -/
def totalRate : ℝ≥0 :=
  M.insRate + M.sdelRate + M.dupRate + M.ldelRate

/-- **Size after one mutation.** From size $s$, the next mutation is a small insertion, a small
deletion, a duplication or a large deletion with probabilities $\mu_{\mathrm{ins}} / \mu$,
$\mu_{\mathrm{sdel}} / \mu$, $\mu_{\mathrm{dup}} / \mu$ and $\mu_{\mathrm{ldel}} / \mu$, and
then changes the size by the corresponding law.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Section 2, "Definition of the Model" (the probability that a mutation is
of a given kind, and Definition 1, the matrix $M_1$) (not read; unverified). -/
noncomputable def oneMutationLaw (s : ℕ) : Measure ℕ :=
  ((M.insRate / M.totalRate : ℝ≥0) : ℝ≥0∞) • smallInsertionLaw M.insSize s +
    ((M.sdelRate / M.totalRate : ℝ≥0) : ℝ≥0∞) • smallDeletionLaw M.sdelSize s +
    ((M.dupRate / M.totalRate : ℝ≥0) : ℝ≥0∞) • duplicationLaw s +
    ((M.ldelRate / M.totalRate : ℝ≥0) : ℝ≥0∞) • largeDeletionLaw s

/-- **The single-mutation kernel** $M_1$: the Markov kernel on the sizes $\mathbb N$ that sends
a size $s$ to the law of the size after one mutation from $s$; its power $M_1^n$ sends a size
$s_0$ to the law of the size after $n$ mutations from $s_0$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Section 2, "Definition of the Model", Definition 1 (not read; unverified). -/
noncomputable def oneMutationKernel : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable M.oneMutationLaw

end GenomeSizeModel

/-! ### Total masses -/

private lemma pmf_sum {l : ℕ} (q : PMF (Fin l)) : ∑ j, q j = 1 := by
  have h := q.tsum_coe
  rwa [tsum_fintype] at h

private lemma pmf_sum_toReal {l : ℕ} (q : PMF (Fin l)) : ∑ j, (q j).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun j _ => PMF.apply_ne_top q j, pmf_sum, ENNReal.toReal_one]

private lemma card_Icc_succ_two_mul (s : ℕ) : (Finset.Icc (s + 1) (2 * s)).card = s := by
  rw [Nat.card_Icc]
  omega

instance (l : ℕ) (q : PMF (Fin l)) (s : ℕ) : IsProbabilityMeasure (smallInsertionLaw q s) := by
  constructor
  simp only [smallInsertionLaw, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, pmf_sum]

instance (l : ℕ) (q : PMF (Fin l)) (s : ℕ) : IsProbabilityMeasure (smallDeletionLaw q s) := by
  constructor
  simp only [smallDeletionLaw, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, pmf_sum]

/-- The law that is the Dirac mass at `0` when `s = 0`, and the uniform law on a finset `F` of
`s` elements when `s ≠ 0`, gives mass `1` to every set `A` that contains `0` and every element
of `F`. -/
private lemma ite_uniform_apply_eq_one {s : ℕ} {F : Finset ℕ} (hF : F.card = s) {A : Set ℕ}
    (h0 : 0 ∈ A) (hA : ∀ k ∈ F, k ∈ A) :
    (if s = 0 then Measure.dirac 0 else (s : ℝ≥0∞)⁻¹ • ∑ k ∈ F, Measure.dirac k) A = 1 := by
  split_ifs with hs
  · exact Measure.dirac_apply_of_mem h0
  · classical
    rw [← hF, Finset.smul_sum]
    change Measure.uniformOfFinset F A = 1
    rw [Measure.uniformOfFinset_apply, Finset.filter_true_of_mem hA, hF]
    exact ENNReal.div_self (by exact_mod_cast hs) (ENNReal.natCast_ne_top s)

instance (s : ℕ) : IsProbabilityMeasure (duplicationLaw s) :=
  ⟨ite_uniform_apply_eq_one (card_Icc_succ_two_mul s) (Set.mem_univ 0) fun k _ => Set.mem_univ k⟩

instance (s : ℕ) : IsProbabilityMeasure (largeDeletionLaw s) :=
  ⟨ite_uniform_apply_eq_one (Finset.card_range s) (Set.mem_univ 0) fun k _ => Set.mem_univ k⟩

namespace GenomeSizeModel

variable (M : GenomeSizeModel)

private lemma pos_totalRate : 0 < M.totalRate := M.totalRate_pos

private lemma weights_sum :
    ((M.insRate / M.totalRate : ℝ≥0) : ℝ≥0∞) + ((M.sdelRate / M.totalRate : ℝ≥0) : ℝ≥0∞) +
      ((M.dupRate / M.totalRate : ℝ≥0) : ℝ≥0∞) + ((M.ldelRate / M.totalRate : ℝ≥0) : ℝ≥0∞) =
      1 := by
  have h : M.insRate / M.totalRate + M.sdelRate / M.totalRate + M.dupRate / M.totalRate +
      M.ldelRate / M.totalRate = 1 := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_self M.pos_totalRate.ne'
  exact_mod_cast congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h

instance (s : ℕ) : IsProbabilityMeasure (M.oneMutationLaw s) := by
  constructor
  simp only [oneMutationLaw, add_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  exact M.weights_sum

instance : IsMarkovKernel M.oneMutationKernel :=
  ⟨fun s => inferInstanceAs (IsProbabilityMeasure (M.oneMutationLaw s))⟩

lemma oneMutationKernel_apply (s : ℕ) : M.oneMutationKernel s = M.oneMutationLaw s := rfl

end GenomeSizeModel

/-! ### Integrals of the logarithm -/

private lemma integrable_dirac_nat (f : ℕ → ℝ) (a : ℕ) : Integrable f (Measure.dirac a) :=
  integrable_dirac (by simp)

private lemma integrable_smallInsertionLaw {l : ℕ} (q : PMF (Fin l)) (s : ℕ) (f : ℕ → ℝ) :
    Integrable f (smallInsertionLaw q s) :=
  integrable_finsetSum_measure.2 fun j _ =>
    (integrable_dirac_nat f _).smul_measure (PMF.apply_ne_top q j)

private lemma integrable_smallDeletionLaw {l : ℕ} (q : PMF (Fin l)) (s : ℕ) (f : ℕ → ℝ) :
    Integrable f (smallDeletionLaw q s) :=
  integrable_finsetSum_measure.2 fun j _ =>
    (integrable_dirac_nat f _).smul_measure (PMF.apply_ne_top q j)

private lemma integrable_duplicationLaw (s : ℕ) (f : ℕ → ℝ) : Integrable f (duplicationLaw s) := by
  unfold duplicationLaw
  split_ifs with hs
  · exact integrable_dirac_nat f 0
  · refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by exact_mod_cast hs))
    exact integrable_finsetSum_measure.2 fun k _ => integrable_dirac_nat f k

private lemma integrable_largeDeletionLaw (s : ℕ) (f : ℕ → ℝ) :
    Integrable f (largeDeletionLaw s) := by
  unfold largeDeletionLaw
  split_ifs with hs
  · exact integrable_dirac_nat f 0
  · refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by exact_mod_cast hs))
    exact integrable_finsetSum_measure.2 fun k _ => integrable_dirac_nat f k

private lemma integrable_oneMutationLaw (M : GenomeSizeModel) (s : ℕ) (f : ℕ → ℝ) :
    Integrable f (M.oneMutationLaw s) := by
  unfold GenomeSizeModel.oneMutationLaw
  refine Integrable.add_measure (Integrable.add_measure (Integrable.add_measure ?_ ?_) ?_) ?_ <;>
    refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
  · exact integrable_smallInsertionLaw _ _ f
  · exact integrable_smallDeletionLaw _ _ f
  · exact integrable_duplicationLaw _ f
  · exact integrable_largeDeletionLaw _ f

private lemma integral_smallInsertionLaw {l : ℕ} (q : PMF (Fin l)) (s : ℕ) (f : ℕ → ℝ) :
    ∫ x, f x ∂(smallInsertionLaw q s) = ∑ j, (q j).toReal * f (s + (j + 1)) := by
  rw [smallInsertionLaw, integral_finsetSum_measure fun j _ =>
    (integrable_dirac_nat f _).smul_measure (PMF.apply_ne_top q j)]
  simp [integral_smul_measure, integral_dirac]

private lemma integral_smallDeletionLaw {l : ℕ} (q : PMF (Fin l)) (s : ℕ) (f : ℕ → ℝ) :
    ∫ x, f x ∂(smallDeletionLaw q s) = ∑ j, (q j).toReal * f (s - (j + 1)) := by
  rw [smallDeletionLaw, integral_finsetSum_measure fun j _ =>
    (integrable_dirac_nat f _).smul_measure (PMF.apply_ne_top q j)]
  simp [integral_smul_measure, integral_dirac]

private lemma integral_duplicationLaw {s : ℕ} (hs : s ≠ 0) (f : ℕ → ℝ) :
    ∫ x, f x ∂(duplicationLaw s) = (∑ k ∈ Finset.Icc (s + 1) (2 * s), f k) / s := by
  simp only [duplicationLaw, hs, ↓reduceIte]
  rw [integral_smul_measure, integral_finsetSum_measure fun k _ => integrable_dirac_nat f k]
  simp [integral_dirac, div_eq_inv_mul]

private lemma integral_largeDeletionLaw {s : ℕ} (hs : s ≠ 0) (f : ℕ → ℝ) :
    ∫ x, f x ∂(largeDeletionLaw s) = (∑ k ∈ Finset.range s, f k) / s := by
  simp only [largeDeletionLaw, hs, ↓reduceIte]
  rw [integral_smul_measure, integral_finsetSum_measure fun k _ => integrable_dirac_nat f k]
  simp [integral_dirac, div_eq_inv_mul]

/-- `∑_{k < s} log k = log s! - log s`. -/
private lemma sum_range_log (s : ℕ) :
    ∑ k ∈ Finset.range s, Real.log k = Real.log (s.factorial : ℝ) - Real.log s := by
  have h1 := Real.sum_log_add_one_eq_log_factorial s
  have h2 : ∑ k ∈ Finset.range (s + 1), Real.log k = ∑ k ∈ Finset.range s, Real.log (k + 1) := by
    rw [Finset.sum_range_succ']
    simp
  rw [Finset.sum_range_succ] at h2
  linarith

/-- `∑_{s < k ≤ 2s} log k = log (2s)! - log s!`. -/
private lemma sum_Icc_log (s : ℕ) :
    ∑ k ∈ Finset.Icc (s + 1) (2 * s), Real.log k =
      Real.log ((2 * s).factorial : ℝ) - Real.log (s.factorial : ℝ) := by
  have hset : Finset.Icc (s + 1) (2 * s) = Finset.Ioc s (2 * s) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset, ← Real.sum_log_eq_log_factorial, ← Real.sum_log_eq_log_factorial,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le s) (by omega : s ≤ 2 * s), add_sub_cancel_left]

/-- `log (s + c) - log s → 0` as `s → ∞`. -/
private lemma tendsto_log_add_sub_log (c : ℕ) :
    Tendsto (fun s : ℕ => Real.log ((s : ℝ) + c) - Real.log s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℕ => 1 + (c : ℝ) / s) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).const_add 1
  have h2 := ((Real.continuousAt_log one_ne_zero).tendsto).comp h1
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hpos : (0 : ℝ) < s := by exact_mod_cast hs
  simp only [Function.comp]
  rw [← Real.log_div (by positivity) hpos.ne']
  congr 1
  field_simp

/-! ### Property 1 -/

/-- **Property 1, large deletions.** Given that the next mutation is a large deletion, the
expected change of the log size from size $s$ tends to $-1$ as $s \to \infty$:
$\Delta(s) = \frac{1}{s} \sum_{k=0}^{s-1} \log k - \log s$, which tends to
$\int_0^1 \log x \, dx = -1$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Property 1 (first item), with the proof of Appendix 1, Property 5. -/
theorem tendsto_expectedLogChange_largeDeletionLaw :
    Tendsto (fun s : ℕ => expectedLogChange (largeDeletionLaw s) s) atTop (𝓝 (-1)) := by
  have hf := tendsto_log_factorial_div_sub_log
  have hlog : Tendsto (fun s : ℕ => Real.log s / s) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    refine h.congr fun n => ?_
    simp
  have := hf.sub hlog
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : s ≠ 0 := by omega
  rw [expectedLogChange, integral_largeDeletionLaw hs0, sum_range_log]
  ring

/-- **Property 1, duplications.** Given that the next mutation is a duplication, the expected
change of the log size from size $s$ tends to $2 \log 2 - 1$ as $s \to \infty$:
$\Delta(s) = \frac{1}{s} \sum_{k=s+1}^{2s} \log k - \log s$, which tends to
$\int_1^2 \log x \, dx = 2 \log 2 - 1$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Property 1 (second item), with the proof of Appendix 1, Property 5. -/
theorem tendsto_expectedLogChange_duplicationLaw :
    Tendsto (fun s : ℕ => expectedLogChange (duplicationLaw s) s) atTop
      (𝓝 (2 * Real.log 2 - 1)) := by
  refine tendsto_log_factorial_two_mul_sub_div_sub_log.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : s ≠ 0 := by omega
  rw [expectedLogChange, integral_duplicationLaw hs0, sum_Icc_log]

/-- Let `q` be a probability vector on `Fin l` and `g j s` sizes with
`log (g j s) - log s → 0` as `s → ∞` for every `j`. Then the average
`(∑ j, (q j).toReal * log (g j s)) - log s` also tends to `0`. -/
private lemma tendsto_pmf_sum_log_sub_log {l : ℕ} (q : PMF (Fin l)) (g : Fin l → ℕ → ℕ)
    (hg : ∀ j, Tendsto (fun s : ℕ => Real.log (g j s : ℝ) - Real.log s) atTop (𝓝 0)) :
    Tendsto (fun s : ℕ => ∑ j, (q j).toReal * Real.log (g j s : ℝ) - Real.log s) atTop
      (𝓝 0) := by
  have h : Tendsto (fun s : ℕ => ∑ j, (q j).toReal * (Real.log (g j s : ℝ) - Real.log s))
      atTop (𝓝 (∑ j : Fin l, (q j).toReal * 0)) :=
    tendsto_finsetSum _ fun j _ => (hg j).const_mul _
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine h.congr fun s => ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pmf_sum_toReal, one_mul]

/-- **Property 1, small insertions.** Given that the next mutation is a small insertion, with a
law $q$ of the number of inserted bases that does not depend on the size, the expected change of
the log size from size $s$ tends to $0$ as $s \to \infty$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Property 1 (third item), with the proof of Appendix 1, Property 5. -/
theorem tendsto_expectedLogChange_smallInsertionLaw {l : ℕ} (q : PMF (Fin l)) :
    Tendsto (fun s : ℕ => expectedLogChange (smallInsertionLaw q s) s) atTop (𝓝 0) := by
  refine (tendsto_pmf_sum_log_sub_log q (fun j s => s + (j + 1)) fun j => ?_).congr fun s => ?_
  · simpa only [Nat.cast_add] using tendsto_log_add_sub_log ((j : ℕ) + 1)
  · rw [expectedLogChange, integral_smallInsertionLaw]

/-- **Property 1, small deletions.** Given that the next mutation is a small deletion, with a
law $q$ of the number of deleted bases that does not depend on the size, the expected change of
the log size from size $s$ tends to $0$ as $s \to \infty$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Property 1 (third item), with the proof of Appendix 1, Property 5. -/
theorem tendsto_expectedLogChange_smallDeletionLaw {l : ℕ} (q : PMF (Fin l)) :
    Tendsto (fun s : ℕ => expectedLogChange (smallDeletionLaw q s) s) atTop (𝓝 0) := by
  have hj : ∀ c : ℕ, Tendsto (fun s : ℕ => Real.log ((s - c : ℕ) : ℝ) - Real.log s) atTop
      (𝓝 0) := by
    intro c
    have h := ((tendsto_log_add_sub_log c).comp (tendsto_sub_atTop_nat c)).neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop c] with s hs
    simp only [Function.comp, Nat.cast_sub hs]
    ring_nf
  refine (tendsto_pmf_sum_log_sub_log q (fun j s => s - (j + 1))
    fun j => hj ((j : ℕ) + 1)).congr fun s => ?_
  rw [expectedLogChange, integral_smallDeletionLaw]

namespace GenomeSizeModel

variable (M : GenomeSizeModel)

private lemma weight_toReal (r : ℝ≥0) :
    ((r / M.totalRate : ℝ≥0) : ℝ≥0∞).toReal = (r : ℝ) / M.totalRate := by
  simp

private lemma integral_oneMutationLaw (s : ℕ) (f : ℕ → ℝ) :
    ∫ x, f x ∂(M.oneMutationLaw s) =
      (M.insRate : ℝ) / M.totalRate * ∫ x, f x ∂(smallInsertionLaw M.insSize s) +
      (M.sdelRate : ℝ) / M.totalRate * ∫ x, f x ∂(smallDeletionLaw M.sdelSize s) +
      (M.dupRate : ℝ) / M.totalRate * ∫ x, f x ∂(duplicationLaw s) +
      (M.ldelRate : ℝ) / M.totalRate * ∫ x, f x ∂(largeDeletionLaw s) := by
  have hi := (integrable_smallInsertionLaw M.insSize s f).smul_measure
    (ENNReal.coe_ne_top (r := M.insRate / M.totalRate))
  have hsd := (integrable_smallDeletionLaw M.sdelSize s f).smul_measure
    (ENNReal.coe_ne_top (r := M.sdelRate / M.totalRate))
  have hd := (integrable_duplicationLaw s f).smul_measure
    (ENNReal.coe_ne_top (r := M.dupRate / M.totalRate))
  have hl := (integrable_largeDeletionLaw s f).smul_measure
    (ENNReal.coe_ne_top (r := M.ldelRate / M.totalRate))
  rw [oneMutationLaw, integral_add_measure ((hi.add_measure hsd).add_measure hd) hl,
    integral_add_measure (hi.add_measure hsd) hd, integral_add_measure hi hsd]
  simp only [integral_smul_measure, weight_toReal, smul_eq_mul]

private lemma weights_sum_real :
    (M.insRate : ℝ) / M.totalRate + (M.sdelRate : ℝ) / M.totalRate +
      (M.dupRate : ℝ) / M.totalRate + (M.ldelRate : ℝ) / M.totalRate = 1 := by
  have hpos : (0 : ℝ) < M.totalRate := by exact_mod_cast M.pos_totalRate
  rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hpos.ne']
  simp [totalRate]

/-- **The expected change of the log size after one mutation** is the average, weighted by the
probabilities $\mu_{\mathrm{kind}} / \mu$ of the four kinds of mutations, of the expected changes
given the kind.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Appendix 1, proof of Property 5 (the law of total expectation over the
kind of the mutation). -/
lemma expectedLogChange_oneMutationLaw (s : ℕ) :
    expectedLogChange (M.oneMutationLaw s) s =
      (M.insRate : ℝ) / M.totalRate * expectedLogChange (smallInsertionLaw M.insSize s) s +
      (M.sdelRate : ℝ) / M.totalRate * expectedLogChange (smallDeletionLaw M.sdelSize s) s +
      (M.dupRate : ℝ) / M.totalRate * expectedLogChange (duplicationLaw s) s +
      (M.ldelRate : ℝ) / M.totalRate * expectedLogChange (largeDeletionLaw s) s := by
  have hw := M.weights_sum_real
  simp only [expectedLogChange, M.integral_oneMutationLaw]
  linear_combination (Real.log s) * hw

/-- **Property 1, all mutations.** The expected change of the log size after one mutation from
size $s$ tends to $((2 \log 2 - 1) \mu_{\mathrm{dup}} - \mu_{\mathrm{ldel}}) / \mu$ as
$s \to \infty$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Appendix 1, Property 5, the general case (the detailed version of
Property 1). -/
theorem tendsto_expectedLogChange_oneMutationLaw :
    Tendsto (fun s : ℕ => expectedLogChange (M.oneMutationLaw s) s) atTop
      (𝓝 (((2 * Real.log 2 - 1) * M.dupRate - M.ldelRate) / M.totalRate)) := by
  have h := ((((tendsto_expectedLogChange_smallInsertionLaw M.insSize).const_mul
    ((M.insRate : ℝ) / M.totalRate)).add
    ((tendsto_expectedLogChange_smallDeletionLaw M.sdelSize).const_mul
      ((M.sdelRate : ℝ) / M.totalRate))).add
    (tendsto_expectedLogChange_duplicationLaw.const_mul ((M.dupRate : ℝ) / M.totalRate))).add
    (tendsto_expectedLogChange_largeDeletionLaw.const_mul ((M.ldelRate : ℝ) / M.totalRate))
  have heq : (M.insRate : ℝ) / M.totalRate * 0 + (M.sdelRate : ℝ) / M.totalRate * 0 +
      (M.dupRate : ℝ) / M.totalRate * (2 * Real.log 2 - 1) +
      (M.ldelRate : ℝ) / M.totalRate * (-1) =
      ((2 * Real.log 2 - 1) * M.dupRate - M.ldelRate) / M.totalRate := by
    ring
  rw [heq] at h
  exact h.congr fun s => (M.expectedLogChange_oneMutationLaw s).symm

/-! ### Lemma 2 -/

/-- A mutation from a size at most `t` ends at most at `2 t + l_ins`. -/
private lemma oneMutationLaw_Ioi_eq_zero {t u : ℕ} (hu : u ≤ t) :
    M.oneMutationLaw u (Set.Ioi (2 * t + M.lIns)) = 0 := by
  have hins : smallInsertionLaw M.insSize u (Set.Ioi (2 * t + M.lIns)) = 0 := by
    simp only [smallInsertionLaw, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Measure.dirac_apply, Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_Ioi, not_lt]
    have := j.2
    omega
  have hsdel : smallDeletionLaw M.sdelSize u (Set.Ioi (2 * t + M.lIns)) = 0 := by
    simp only [smallDeletionLaw, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Measure.dirac_apply, Set.indicator_of_notMem, mul_zero]
    simp only [Set.mem_Ioi, not_lt]
    omega
  have hdup : duplicationLaw u (Set.Ioi (2 * t + M.lIns)) = 0 := by
    rw [← prob_compl_eq_one_iff measurableSet_Ioi, Set.compl_Ioi]
    refine ite_uniform_apply_eq_one (card_Icc_succ_two_mul u) (by simp) fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    simp only [Set.mem_Iic]
    omega
  have hldel : largeDeletionLaw u (Set.Ioi (2 * t + M.lIns)) = 0 := by
    rw [← prob_compl_eq_one_iff measurableSet_Ioi, Set.compl_Ioi]
    refine ite_uniform_apply_eq_one (Finset.card_range u) (by simp) fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simp only [Set.mem_Iic]
    omega
  simp [oneMutationLaw, hins, hsdel, hdup, hldel]

/-- A large deletion from a size at most `t` ends at most at `t`. -/
private lemma largeDeletionLaw_Iic {t u : ℕ} (hu : u ≤ t) : largeDeletionLaw u (Set.Iic t) = 1 := by
  refine ite_uniform_apply_eq_one (Finset.card_range u) (by simp) fun k hk => ?_
  simp only [Finset.mem_range] at hk
  simp only [Set.mem_Iic]
  omega

/-- One mutation from a size at most `t` ends at most at `t` with probability at least
`μ_ldel / μ`. -/
private lemma ldel_weight_le {t u : ℕ} (hu : u ≤ t) :
    ENNReal.ofReal ((M.ldelRate : ℝ) / M.totalRate) ≤ M.oneMutationKernel u (Set.Iic t) := by
  rw [oneMutationKernel_apply, oneMutationLaw]
  simp only [add_apply, smul_apply, smul_eq_mul, largeDeletionLaw_Iic hu, mul_one]
  calc ENNReal.ofReal ((M.ldelRate : ℝ) / M.totalRate)
      = ((M.ldelRate / M.totalRate : ℝ≥0) : ℝ≥0∞) := by
        rw [← NNReal.coe_div, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := le_add_self

/-- **Lemma 2 (shrinking of large genomes).** Let $S_0, S_1, \dots$ be the sizes after
successive mutations, a Markov chain with transition kernel $M_1$, and suppose that
$(2 \log 2 - 1) \mu_{\mathrm{dup}} < \mu_{\mathrm{ldel}}$. Then there are $\delta > 0$,
$\varepsilon' > 0$ and a threshold size $\tilde s$ such that, with $\log 0$ read as $0$:

* $\mathbb E[\log S_{n+1} \mid S_n = s] \le \log s - \delta$ for every size $s \ge \tilde s$;
* for every initial size $s_0$ and every number of mutations $n$, writing
  $p_n(s_0) = \Pr(S_n \le \tilde s \mid S_0 = s_0)$: $p_n(s_0) \ge \varepsilon'$ if
  $s_0 \le \tilde s$, and $p_n(s_0) \ge \varepsilon' (1 - \log s_0 / (\log \tilde s + n \delta))$
  if $s_0 > \tilde s$.

Source: S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014)
2249–2291, PMC4153982, Section 3, "Sketch of the Proof", Lemma 2, stated there with the rules
at size $0$ and the probabilities $\mu_{\mathrm{kind}} / \mu$ of Section 2, "Definition of the
Model". Derived here: the proof of the bound for $s_0 \le \tilde s$, from a lower bound, uniform
in time, on the probability that a chain whose log size drifts down by $\delta$ above $\tilde s$
is at most $\tilde s$, in place of the paper's return-time argument. -/
theorem exists_logDrift_and_hitting_bound
    (h : (2 * Real.log 2 - 1) * M.dupRate < M.ldelRate) :
    ∃ δ > 0, ∃ ε' > 0, ∃ s₁ : ℕ,
      (∀ s ≥ s₁, ∫ x, Real.log x ∂(M.oneMutationKernel s) ≤ Real.log s - δ) ∧
      ∀ s₀ n : ℕ,
        (s₀ ≤ s₁ → ε' ≤ ((M.oneMutationKernel ^ n) s₀ (Set.Iic s₁)).toReal) ∧
        (s₁ < s₀ →
          ε' * (1 - Real.log s₀ / (Real.log s₁ + n * δ)) ≤
            ((M.oneMutationKernel ^ n) s₀ (Set.Iic s₁)).toReal) := by
  have hμ : (0 : ℝ) < M.totalRate := by exact_mod_cast M.pos_totalRate
  set L : ℝ := ((2 * Real.log 2 - 1) * M.dupRate - M.ldelRate) / M.totalRate with hL
  have hLneg : L < 0 := div_neg_of_neg_of_pos (by linarith) hμ
  set δ : ℝ := -L / 2 with hδ
  have hδpos : 0 < δ := by linarith
  -- The drift above a threshold.
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((M.tendsto_expectedLogChange_oneMutationLaw).eventually (gt_mem_nhds (by linarith : L < -δ)))
  set s₁ : ℕ := max N 2 with hs₁
  have hdrift_ge : ∀ s ≥ s₁, ∫ x, Real.log x ∂(M.oneMutationKernel s) ≤ Real.log s - δ := by
    intro s hs
    have := hN s (le_trans (le_max_left _ _) hs)
    rw [expectedLogChange] at this
    rw [oneMutationKernel_apply]
    linarith
  -- The data of the drift results.
  set A : Set ℕ := Set.Iic s₁ with hA
  have hAm : MeasurableSet A := measurableSet_Iic
  have hV0 : ∀ x : ℕ, 0 ≤ Real.log x := fun x => Real.log_natCast_nonneg x
  have hVm : Measurable fun x : ℕ => Real.log x := measurable_from_nat
  have hdrift : ∀ x ∉ A, Integrable (fun x : ℕ => Real.log x) (M.oneMutationKernel x) ∧
      ∫ y, Real.log y ∂(M.oneMutationKernel x) ≤ Real.log x - δ := by
    intro x hx
    refine ⟨integrable_oneMutationLaw M x _, hdrift_ge x ?_⟩
    simp only [hA, Set.mem_Iic, not_le] at hx
    exact hx.le
  set q : ℝ := (M.ldelRate : ℝ) / M.totalRate with hq
  have hldel_pos : (0 : ℝ) < M.ldelRate := by
    have : (0 : ℝ) ≤ (2 * Real.log 2 - 1) * M.dupRate :=
      mul_nonneg (by have := Real.log_two_gt_d9; linarith) (NNReal.coe_nonneg _)
    linarith
  have hq0 : 0 < q := div_pos hldel_pos hμ
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hμ]
    simp only [totalRate, NNReal.coe_add]
    have := NNReal.coe_nonneg M.insRate
    have := NNReal.coe_nonneg M.sdelRate
    have := NNReal.coe_nonneg M.dupRate
    linarith
  have hqA : ∀ u ∈ A, ENNReal.ofReal q ≤ M.oneMutationKernel u A := fun u hu => M.ldel_weight_le hu
  set B : Finset ℕ := Finset.Ioc s₁ (2 * s₁ + M.lIns) with hB
  have hBA : ∀ y ∈ B, y ∉ A := by
    intro y hy
    simp only [hB, Finset.mem_Ioc] at hy
    simp only [hA, Set.mem_Iic, not_le]
    exact hy.1
  have hjump : ∀ u ∈ A, ∀ᵐ y ∂(M.oneMutationKernel u), y ∉ A → y ∈ B := by
    intro u hu
    have h0 : M.oneMutationKernel u (Set.Ioi (2 * s₁ + M.lIns)) = 0 :=
      M.oneMutationLaw_Ioi_eq_zero hu
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) h0
    simp only [Set.mem_ofPred_eq, not_imp, hA, Set.mem_Iic, not_le, hB, Finset.mem_Ioc,
      not_and, not_le] at hy
    exact hy.2 hy.1
  set ε' : ℝ := Real.exp (-((1 - q) / q * ∑ y ∈ B, Real.log y / δ)) with hε'
  have hε'pos : 0 < ε' := Real.exp_pos _
  have hret : ∀ n, ∀ u ∈ A, ENNReal.ofReal ε' ≤ (M.oneMutationKernel ^ n) u A := fun n u hu =>
    MathlibExt.Probability.MarkovChain.LyapunovReturn.ofReal_exp_le_pow_apply hAm hV0 hVm hδpos
      hdrift hq0 hq1 hqA hBA hjump n hu
  refine ⟨δ, hδpos, ε', hε'pos, s₁, hdrift_ge, fun s₀ n => ⟨fun hs₀ => ?_, fun hs₀ => ?_⟩⟩
  · exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hret n s₀ hs₀)
  · have hs₁pos : (1 : ℝ) < s₁ := by
      have : 2 ≤ s₁ := le_max_right _ _
      exact_mod_cast (by omega : 1 < s₁)
    have hLpos : 0 < Real.log s₁ := Real.log_pos hs₁pos
    have hVL : ∀ x ∉ A, Real.log s₁ < Real.log x := by
      intro x hx
      simp only [hA, Set.mem_Iic, not_le] at hx
      exact Real.log_lt_log (by linarith) (by exact_mod_cast hx)
    have hx : s₀ ∉ A := by
      simp only [hA, Set.mem_Iic, not_le]
      exact hs₀
    exact MathlibExt.Probability.MarkovChain.LyapunovReturn.mul_one_sub_div_le_pow_apply hAm hV0
      hδpos hdrift hε'pos.le hret hLpos hVL n hx

end GenomeSizeModel

end Domains.Biology.PopulationGenetics.GenomeSizeLogDrift
