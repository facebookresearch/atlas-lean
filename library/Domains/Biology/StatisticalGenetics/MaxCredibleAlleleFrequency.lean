/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.BernsteinABOTwoLocusConstraint
public import Domains.Biology.StatisticalGenetics.RischRecurrenceRecurrenceRatioPi
public import MathlibExt.Probability.Distributions.PoissonGamma

/-!
# Maximum credible population allele frequency for a Mendelian variant

Whiffin et al. (2017) bound the population frequency of a variant that causes a Mendelian
disorder, and turn the bound into a filter on the allele counts of a reference sample.

The population's genotypes at the locus follow the Hardy–Weinberg law `offspring P` reached after
one generation of random mating from a parental genotype law `P` on ordered pairs of alleles of
a finite type (`Domains/Biology/PopulationGenetics/HardyWeinberg.lean`), with allele frequencies
`p = gamete P`. Write `H(g)` for the mass `(offspring P g).toReal` of a genotype `g`. An
individual of genotype `g` is affected with weight `f g`, its penetrance, a probability when
`0 ≤ f g ≤ 1`; the prevalence is `∑_g H(g) · f(g)` (`prevalence`), of which the individuals with a
genotype in a set `C` make up `∑_{g ∈ C} H(g) · f(g)`.

* **Dominant model.** Let `v` be an allele of frequency `q = p(v)`, with carriers
  `C_v = {(a, b) | a = v ∨ b = v}` of probability `carrierProb q = 1 - (1 - q)²` under
  Hardy–Weinberg proportions (`sum_offspring_toReal_carriers`). If the prevalence is at most `π`,
  the carriers make up at most a fraction `A ≥ 0` of the prevalence (the maximum allelic
  contribution), and their mean penetrance is at least `φ > 0`, then
  `φ · (1 - (1 - q)²) ≤ π · A`: the carrier frequency is at most `2 · q_max`, where
  `q_max = π · A / (2 · φ)` (`maxCredibleAFDominant`), and `q ≤ q_max + 2 · q_max²`
  (`dominant_bound`). To first order in `q` the carrier frequency is `2 · q` and the bound is the
  source's `q ≤ q_max`; under Hardy–Weinberg proportions `q` can exceed `q_max`, e.g.
  `q = 1/2 > 3/8 = q_max` for `φ = 1` and `π · A = 3/4`.
* **Recessive model.** Let `S` be the pathogenic alleles of a gene, of total frequency
  `q_S = ∑_{a ∈ S} p(a)`; the genotypes with both alleles in `S` have probability `q_S²`
  (`sum_offspring_toReal_product`). If the prevalence is at most `π`, these genotypes make up at
  most a fraction `G ≥ 0` of the prevalence (the maximum genetic contribution), their mean
  penetrance is at least `φ > 0`, and an allele `v` has `p(v) ≤ A · q_S` with `A ≥ 0` (the
  maximum allelic contribution), then `p(v) ≤ A · √(π · G / φ)` (`maxCredibleAFRecessive`,
  `recessive_bound`).
* **Allele counts.** In a reference sample of `n` chromosomes the maximum tolerated allele count
  `maxToleratedCount n q` at a frequency `q ≥ 0` is the smallest `c` with
  `P(Poisson(n · q) ≤ c) ≥ 0.95`. For `n > 0` and `k > 0`, the filtering allele frequency
  `filteringAF n k` of a variant seen `k` times is the largest frequency at which `k` exceeds the
  maximum tolerated count, `garwoodUpper (19 / 20) (k - 1) / n` (`filteringAF_succ`): the root `u`
  of `P(Poisson(u) ≥ k) = 0.05`, Garwood's exact lower one-sided `95%` confidence bound for a
  Poisson mean after observing `k`, divided by `n`.

## Main results

* `maxCredibleAF_spec`: the dominant and recessive bounds; the maximum tolerated count is the
  smallest `c` with `P(Poisson(n · q) ≤ c) ≥ 0.95`, and a count above it has probability at most
  `0.05` at every frequency `0 ≤ f ≤ q`; the filtering allele frequency is the largest frequency
  that the observed count rejects, satisfies `P(Poisson(n · filteringAF n k) ≥ k) = 0.05` and
  covers the true frequency with probability at least `0.95`, and a frequency `q > 0` is at most it
  exactly when the observed count exceeds `maxToleratedCount n q`; and the source's numbers for
  hypertrophic cardiomyopathy.

## Conventions

The penetrance `f` is any real function: the bounds need no range for it, and are meant for
`0 ≤ f g ≤ 1`, where `f g` is the probability that an individual of genotype `g` is affected. The
confidence level is fixed at `95%` (`19 / 20`), as in the source. Lean's
division is total (`x / 0 = 0`), `Real.sqrt` is `0` on negative numbers, and `sSup` of an empty or
unbounded set of reals is `0`; the definitions' docstrings give the resulting values.

## References

* N. Whiffin, E. Minikel, R. Walsh et al., *Using high-resolution variant frequencies to empower
  clinical genome interpretation*, Genetics in Medicine 19 (2017), 1151–1158, Materials and
  Methods, Results ("Defining maximum credible population AF", Table 1) and Supplementary
  Methods.
* F. Garwood, *Fiducial limits for the Poisson distribution*, Biometrika 28 (1936), 437–442.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open WantedExt.Biology.StatisticalGenetics.BernsteinABOWanted (carrierProb)
open WantedExt.Biology.StatisticalGenetics.RischRecurrenceWanted (prevalence)
open scoped NNReal

universe u

namespace Domains.Biology.StatisticalGenetics.MaxCredibleAlleleFrequency

/-! ### Maximum credible allele frequencies -/

/-- **Maximum credible population allele frequency, dominant model**:
`q_max = π · A / (2 · φ)` for a disorder of prevalence `π`, a maximum allelic contribution `A`
(the largest fraction of the cases attributable to one variant) and a penetrance `φ`: the largest
frequency `π · A` of the cases attributable to one variant, divided by the `2` chromosomes of an
individual and by the penetrance. This is the formula of Whiffin et al. (2017, Results, "Defining
maximum credible population AF": `1/500 × 1/2 × 0.02 × 1/0.5 = 4.0 × 10⁻⁵`, and the legend of
Table 1); the formula displayed in their Materials and Methods and Supplementary Methods omits the
factor `1/2`. Under the dominant model's assumptions and Hardy–Weinberg proportions, the frequency
`q` of the variant satisfies `q ≤ q_max` only to first order in `q`: `maxCredibleAF_spec` proves
that the carrier frequency `carrierProb q = 1 - (1 - q)²` is at most `2 · q_max` and that
`q ≤ q_max + 2 · q_max²`. The value is `0` when `φ = 0`, as Lean's division is total. -/
noncomputable def maxCredibleAFDominant (π A φ : ℝ) : ℝ := π * A / (2 * φ)

/-- **Maximum credible population allele frequency, recessive model** (Whiffin et al. 2017,
Materials and Methods and Supplementary Methods): `q_max = A · √(π · G / φ)` for a disorder of
prevalence `π`, a maximum genetic contribution `G` (the largest fraction of the cases attributable
to one gene), a maximum allelic contribution `A` (the largest fraction of a gene's pathogenic
alleles that are one variant) and a penetrance `φ` of the genotypes with two pathogenic alleles.
For `π ≥ 0` and `G ≥ 0` it is the source's `√π · A · √G · (1 / √φ)`
(`maxCredibleAFRecessive_eq`). `Real.sqrt` is `0` on negative numbers, and the value is `0` when
`φ = 0`, as Lean's division is total. -/
noncomputable def maxCredibleAFRecessive (π G A φ : ℝ) : ℝ := A * Real.sqrt (π * G / φ)

/-- **Maximum tolerated allele count** (Whiffin et al. 2017, Materials and Methods and
Supplementary Methods): for a reference sample of `n` chromosomes and a population allele
frequency `q ≥ 0`, the smallest count `c` with `P(Poisson(n · q) ≤ c) ≥ 0.95`, the upper
one-sided `95%` point of the Poisson law of mean `n · q` (R's `qpois(0.95, n * q)`; such a `c`
exists by `maxCredibleAF_spec`). It is defined for every real `q` as the infimum of the counts `c`
with `poissonCDF (n · q) c ≥ 0.95`, where `poissonCDF x c = ∑_{j ≤ c} e^{-x} · x^j / j!` is
`P(Poisson(x) ≤ c)` for `x ≥ 0`. -/
noncomputable def maxToleratedCount (n : ℕ) (q : ℝ) : ℕ :=
  sInf {c : ℕ | 19 / 20 ≤ poissonCDF (n * q) c}

/-- **Filtering allele frequency** of a variant observed `k` times among `n` chromosomes
(Whiffin et al. 2017, Supplementary Methods, "Description of the filtering allele frequency"):
the supremum of the population allele frequencies `f ≥ 0` with `maxToleratedCount n f < k`, the
frequencies at which the observed count exceeds the maximum tolerated count. It depends on `n`
and `k` only, not on a disorder. For `n > 0` and `k > 0` the supremum is attained, and the value
is the exact lower one-sided `95%` confidence bound for the true frequency
(`maxCredibleAF_spec`, `filteringAF_succ`). The value is `0` when `k = 0` (no frequency
qualifies) and when `n = 0` and `k > 0` (every `f ≥ 0` qualifies), as `sSup` of an empty or
unbounded set of reals is `0`. -/
noncomputable def filteringAF (n k : ℕ) : ℝ :=
  sSup {f : ℝ | 0 ≤ f ∧ maxToleratedCount n f < k}

theorem maxCredibleAFRecessive_eq {π G : ℝ} (hπ : 0 ≤ π) (hG : 0 ≤ G) (A φ : ℝ) :
    maxCredibleAFRecessive π G A φ =
      Real.sqrt π * A * Real.sqrt G * (1 / Real.sqrt φ) := by
  rw [maxCredibleAFRecessive, Real.sqrt_div (mul_nonneg hπ hG), Real.sqrt_mul hπ]
  ring

/-! ### Hardy–Weinberg frequencies -/

section HardyWeinberg

variable {α : Type u} [Fintype α]

private theorem sum_gamete_toReal (P : PMF (α × α)) : ∑ a, (gamete P a).toReal = 1 := by
  have h := (gamete P).tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ a), h, ENNReal.toReal_one]

omit [Fintype α] in
private theorem gamete_toReal_le_one (P : PMF (α × α)) (a : α) : (gamete P a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((gamete P).coe_le_one a)

omit [Fintype α] in
theorem sum_offspring_toReal_product (P : PMF (α × α)) (S T : Finset α) :
    ∑ g ∈ S ×ˢ T, (offspring P g).toReal =
      (∑ a ∈ S, (gamete P a).toReal) * ∑ b ∈ T, (gamete P b).toReal := by
  rw [Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [offspring_apply, ENNReal.toReal_mul]

theorem sum_offspring_toReal_carriers [DecidableEq α] (P : PMF (α × α)) (v : α) :
    ∑ g ∈ univ.filter (fun g : α × α => g.1 = v ∨ g.2 = v), (offspring P g).toReal =
      carrierProb (gamete P v).toReal := by
  have hall : ∑ g : α × α, (offspring P g).toReal = 1 := by
    have h := sum_offspring_toReal_product P univ univ
    rwa [Finset.univ_product_univ, sum_gamete_toReal, one_mul] at h
  have hnon : univ.filter (fun g : α × α => ¬(g.1 = v ∨ g.2 = v)) =
      univ.erase v ×ˢ univ.erase v := by
    ext g
    simp [not_or]
  have herase : ∑ a ∈ univ.erase v, (gamete P a).toReal = 1 - (gamete P v).toReal := by
    rw [← sum_gamete_toReal P, ← Finset.add_sum_erase univ _ (mem_univ v)]
    ring
  have h := Finset.sum_filter_add_sum_filter_not univ (fun g : α × α => g.1 = v ∨ g.2 = v)
    fun g => (offspring P g).toReal
  rw [hnon, sum_offspring_toReal_product, herase, hall] at h
  rw [carrierProb]
  linarith

end HardyWeinberg

/-! ### The two bounds -/

section Bounds

variable {α : Type u} [Fintype α]

theorem dominant_bound [DecidableEq α] (P : PMF (α × α)) (f : α × α → ℝ) (v : α)
    {π A φ : ℝ} (hA : 0 ≤ A) (hφ : 0 < φ)
    (hπ : prevalence (fun g => (offspring P g).toReal) f ≤ π)
    (hcontrib : ∑ g ∈ univ.filter (fun g : α × α => g.1 = v ∨ g.2 = v),
        (offspring P g).toReal * f g ≤ A * prevalence (fun g => (offspring P g).toReal) f)
    (hpen : φ * ∑ g ∈ univ.filter (fun g : α × α => g.1 = v ∨ g.2 = v),
        (offspring P g).toReal ≤
      ∑ g ∈ univ.filter (fun g : α × α => g.1 = v ∨ g.2 = v), (offspring P g).toReal * f g) :
    carrierProb (gamete P v).toReal ≤ 2 * maxCredibleAFDominant π A φ ∧
      (gamete P v).toReal ≤
        maxCredibleAFDominant π A φ + 2 * maxCredibleAFDominant π A φ ^ 2 := by
  rw [sum_offspring_toReal_carriers, carrierProb] at hpen
  rw [carrierProb]
  have hq0 : 0 ≤ (gamete P v).toReal := ENNReal.toReal_nonneg
  have hq1 := gamete_toReal_le_one P v
  set q := (gamete P v).toReal
  have hcar : φ * (1 - (1 - q) ^ 2) ≤ π * A := by
    nlinarith [mul_le_mul_of_nonneg_left hπ hA]
  have h1 : 1 - (1 - q) ^ 2 ≤ 2 * maxCredibleAFDominant π A φ := by
    rw [maxCredibleAFDominant, show 2 * (π * A / (2 * φ)) = π * A / φ by field_simp,
      le_div_iff₀ hφ]
    linarith
  refine ⟨h1, ?_⟩
  set m := maxCredibleAFDominant π A φ
  have hq2 : q ≤ 2 * m := by nlinarith
  nlinarith

theorem recessive_bound (P : PMF (α × α)) (f : α × α → ℝ) (S : Finset α) (v : α)
    {π G A φ : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) (hφ : 0 < φ)
    (hπ : prevalence (fun g => (offspring P g).toReal) f ≤ π)
    (hcontrib : ∑ g ∈ S ×ˢ S, (offspring P g).toReal * f g ≤
      G * prevalence (fun g => (offspring P g).toReal) f)
    (hpen : φ * ∑ g ∈ S ×ˢ S, (offspring P g).toReal ≤
      ∑ g ∈ S ×ˢ S, (offspring P g).toReal * f g)
    (hallele : (gamete P v).toReal ≤ A * ∑ a ∈ S, (gamete P a).toReal) :
    (gamete P v).toReal ≤ maxCredibleAFRecessive π G A φ := by
  rw [sum_offspring_toReal_product] at hpen
  have hs0 : 0 ≤ ∑ a ∈ S, (gamete P a).toReal :=
    Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg
  set s := ∑ a ∈ S, (gamete P a).toReal
  have h1 : φ * (s * s) ≤ π * G := by
    nlinarith [mul_le_mul_of_nonneg_left hπ hG]
  have h2 : s * s ≤ π * G / φ := by
    rw [le_div_iff₀ hφ]
    linarith
  have h3 : s ≤ Real.sqrt (π * G / φ) := by
    simpa [Real.sqrt_mul_self hs0] using Real.sqrt_le_sqrt h2
  calc (gamete P v).toReal ≤ A * s := hallele
    _ ≤ A * Real.sqrt (π * G / φ) := mul_le_mul_of_nonneg_left h3 hA

end Bounds

/-! ### The maximum tolerated allele count -/

section Counts

private theorem poissonCDF_eq_exp_mul (x : ℝ) (k : ℕ) :
    poissonCDF x k = Real.exp (-x) * ∑ j ∈ range (k + 1), x ^ j / (j.factorial : ℝ) := by
  rw [poissonCDF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem nonempty_setOf_le_poissonCDF {x : ℝ} (hx : 0 ≤ x) :
    {c : ℕ | 19 / 20 ≤ poissonCDF x c}.Nonempty :=
  ((tendsto_order.1 (tendsto_poissonCDF_nat hx)).1 (19 / 20) (by norm_num)).exists.imp
    fun _ h => h.le

theorem le_poissonCDF_maxToleratedCount {n : ℕ} {q : ℝ} (hq : 0 ≤ (n : ℝ) * q) :
    19 / 20 ≤ poissonCDF (n * q) (maxToleratedCount n q) :=
  Nat.sInf_mem (nonempty_setOf_le_poissonCDF hq)

theorem poissonCDF_lt_of_lt_maxToleratedCount {n : ℕ} {q : ℝ} {c : ℕ}
    (hc : c < maxToleratedCount n q) : poissonCDF (n * q) c < 19 / 20 :=
  lt_of_not_ge (Nat.notMem_of_lt_sInf hc)

theorem maxToleratedCount_lt_succ_iff {n : ℕ} {q : ℝ} (hq : 0 ≤ (n : ℝ) * q) (k : ℕ) :
    maxToleratedCount n q < k + 1 ↔ 19 / 20 ≤ poissonCDF (n * q) k :=
  ⟨fun h => (le_poissonCDF_maxToleratedCount hq).trans
      (poissonCDF_mono hq (Nat.lt_succ_iff.mp h)),
    fun h => Nat.lt_succ_of_le (Nat.sInf_le h)⟩

theorem maxToleratedCount_eq_succ {n : ℕ} {q : ℝ} (hq : 0 ≤ (n : ℝ) * q) {c : ℕ}
    (hc : 19 / 20 ≤ poissonCDF (n * q) (c + 1)) (hlt : poissonCDF (n * q) c < 19 / 20) :
    maxToleratedCount n q = c + 1 :=
  le_antisymm (Nat.sInf_le hc) (Nat.succ_le_of_lt (lt_of_not_ge fun h =>
    hlt.not_ge ((le_poissonCDF_maxToleratedCount hq).trans (poissonCDF_mono hq h))))

-- A lower bound `19 / 20 ≤ F_c(x)` from an upper bound `exp x ≤ U`.
theorem le_poissonCDF_of_exp_le {x U : ℝ} {c : ℕ} (hU : Real.exp x ≤ U)
    (h : 19 / 20 * U ≤ ∑ j ∈ range (c + 1), x ^ j / (j.factorial : ℝ)) :
    19 / 20 ≤ poissonCDF x c := by
  rw [poissonCDF_eq_exp_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos x)]
  linarith

-- An upper bound `F_c(x) < 19 / 20` from a lower bound `L ≤ exp x`.
theorem poissonCDF_lt_of_le_exp {x L : ℝ} {c : ℕ} (hL : L ≤ Real.exp x)
    (h : ∑ j ∈ range (c + 1), x ^ j / (j.factorial : ℝ) < 19 / 20 * L) :
    poissonCDF x c < 19 / 20 := by
  rw [poissonCDF_eq_exp_mul, Real.exp_neg, ← div_eq_inv_mul, div_lt_iff₀ (Real.exp_pos x)]
  linarith

-- An upper bound on `exp x` from Taylor's bound on `exp (x / k)`, for `0 ≤ x / k ≤ 1`.
theorem exp_le_of_exp_div_le {x B : ℝ} {k : ℕ} (hk : 0 < k) (h0 : 0 ≤ x / k) (h1 : x / k ≤ 1)
    (hB : ∑ m ∈ range 10, (x / k) ^ m / (m.factorial : ℝ) +
      (x / k) ^ 10 * (10 + 1) / ((Nat.factorial 10 : ℝ) * 10) ≤ B) :
    Real.exp x ≤ B ^ k := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have he : Real.exp x = Real.exp (x / k) ^ k := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ x hkR]
  rw [he]
  have := Real.exp_bound' h0 h1 (n := 10) (by norm_num)
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by push_cast at this ⊢; linarith) k

end Counts

/-! ### The filtering allele frequency -/

section Filtering

theorem maxToleratedCount_lt_succ_iff_le {n : ℕ} (hn : 0 < n) {f : ℝ} (hf : 0 ≤ f) (k : ℕ) :
    maxToleratedCount n f < k + 1 ↔ f ≤ garwoodUpper (19 / 20) k / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [maxToleratedCount_lt_succ_iff (by positivity), le_div_iff₀ hnR, mul_comm f,
    le_garwoodUpper_iff (by norm_num) (by norm_num) k (by positivity)]

private theorem garwoodUpper_div_nonneg (n k : ℕ) : 0 ≤ garwoodUpper (19 / 20) k / n :=
  div_nonneg (garwoodUpper_pos (by norm_num) (by norm_num) k).le (Nat.cast_nonneg n)

theorem setOf_maxToleratedCount_lt_succ {n : ℕ} (hn : 0 < n) (k : ℕ) :
    {f : ℝ | 0 ≤ f ∧ maxToleratedCount n f < k + 1} =
      Set.Icc 0 (garwoodUpper (19 / 20) k / n) := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun h => ⟨h.1, (maxToleratedCount_lt_succ_iff_le hn h.1 k).1 h.2⟩,
    fun h => ⟨h.1, (maxToleratedCount_lt_succ_iff_le hn h.1 k).2 h.2⟩⟩

theorem filteringAF_succ {n : ℕ} (hn : 0 < n) (k : ℕ) :
    filteringAF n (k + 1) = garwoodUpper (19 / 20) k / n := by
  rw [filteringAF, setOf_maxToleratedCount_lt_succ hn k,
    csSup_Icc (garwoodUpper_div_nonneg n k)]

theorem filteringAF_zero_right (n : ℕ) : filteringAF n 0 = 0 := by
  simp [filteringAF]

theorem filteringAF_nonneg (n k : ℕ) : 0 ≤ filteringAF n k :=
  Real.sSup_nonneg fun _ hf => hf.1

theorem le_filteringAF_iff {n : ℕ} (hn : 0 < n) (k : ℕ) {q : ℝ} (hq : 0 < q) :
    q ≤ filteringAF n k ↔ maxToleratedCount n q < k := by
  cases k with
  | zero => simp [filteringAF_zero_right, hq.not_ge]
  | succ k => rw [filteringAF_succ hn, maxToleratedCount_lt_succ_iff_le hn hq.le]

end Filtering

/-! ### Statements about the Poisson law -/

section Poisson

theorem le_poissonMeasure_Iic_maxToleratedCount (n : ℕ) (q : ℝ≥0) :
    19 / 20 ≤ (poissonMeasure (n * q)).real (Set.Iic (maxToleratedCount n q)) := by
  rw [poissonMeasure_real_Iic]
  push_cast
  exact le_poissonCDF_maxToleratedCount (by positivity)

theorem poissonMeasure_Iic_lt_of_lt_maxToleratedCount (n : ℕ) (q : ℝ≥0) {c : ℕ}
    (hc : c < maxToleratedCount n q) : (poissonMeasure (n * q)).real (Set.Iic c) < 19 / 20 := by
  rw [poissonMeasure_real_Iic]
  push_cast
  exact poissonCDF_lt_of_lt_maxToleratedCount hc

theorem poissonMeasure_Ioi_maxToleratedCount_le (n : ℕ) {q f : ℝ≥0} (hfq : f ≤ q) :
    (poissonMeasure (n * f)).real (Set.Ioi (maxToleratedCount n q)) ≤ 1 / 20 := by
  have hIoi : Set.Ioi (maxToleratedCount n q) = Set.Ici (maxToleratedCount n q + 1) := by
    ext j
    simp only [Set.mem_Ioi, Set.mem_Ici]
    omega
  have hmono : (poissonMeasure (n * f)).real (Set.Ici (maxToleratedCount n q + 1)) ≤
      (poissonMeasure (n * q)).real (Set.Ici (maxToleratedCount n q + 1)) :=
    poissonMeasure_real_Ici_mono (maxToleratedCount n q + 1)
      (show (n : ℝ≥0) * f ≤ n * q by gcongr)
  have hq := le_poissonMeasure_Iic_maxToleratedCount n q
  rw [poissonMeasure_real_Iic] at hq
  rw [hIoi]
  rw [poissonMeasure_real_Ici_succ ((n : ℝ≥0) * q)] at hmono
  linarith

theorem poissonMeasure_Ioi_maxToleratedCount_pos {n : ℕ} {q : ℝ≥0} (hn : 0 < n) (hq : 0 < q) :
    0 < (poissonMeasure (n * q)).real (Set.Ioi (maxToleratedCount n q)) := by
  have hr : 0 < (n : ℝ≥0) * q := mul_pos (by exact_mod_cast hn) hq
  calc 0 < (poissonMeasure (n * q)).real {maxToleratedCount n q + 1} :=
        poissonMeasure_real_singleton_pos _ hr
    _ ≤ _ := measureReal_mono (by simp)

theorem poissonMeasure_Ici_filteringAF {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (poissonMeasure (n * (filteringAF n (k + 1)).toNNReal)).real (Set.Ici (k + 1)) = 1 / 20 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmean : (((n : ℝ≥0) * (filteringAF n (k + 1)).toNNReal : ℝ≥0) : ℝ) =
      garwoodUpper (19 / 20) k := by
    rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ (filteringAF_nonneg n _),
      filteringAF_succ hn, mul_div_cancel₀ _ hnR]
  rw [poissonMeasure_real_Ici_succ, hmean, poissonCDF_garwoodUpper (by norm_num) (by norm_num)]
  norm_num

theorem filteringAF_coverage {n : ℕ} (hn : 0 < n) (f : ℝ≥0) :
    19 / 20 ≤ (poissonMeasure (n * f)).real {j | filteringAF n j ≤ f} := by
  have hsub : {j | filteringAF n j ≤ f}ᶜ ⊆ Set.Ioi (maxToleratedCount n f) := by
    intro j hj
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hj
    cases j with
    | zero =>
      rw [filteringAF_zero_right] at hj
      exact absurd hj (not_lt.mpr f.2)
    | succ j =>
      rw [filteringAF_succ hn] at hj
      exact (maxToleratedCount_lt_succ_iff_le hn f.2 j).2 hj.le
  have h1 := poissonMeasure_Ioi_maxToleratedCount_le n (le_refl f)
  have h2 := measureReal_mono hsub (μ := poissonMeasure (n * f))
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h2
  linarith

end Poisson

/-! ### The source's numbers for hypertrophic cardiomyopathy -/

section Example

theorem maxCredibleAFDominant_hcm :
    maxCredibleAFDominant (1 / 500) (1 / 50) (1 / 2) = 4 / 100000 := by
  norm_num [maxCredibleAFDominant]

theorem maxCredibleAFDominant_hcm_one :
    maxCredibleAFDominant (1 / 500) (1 / 50) 1 = 2 / 100000 := by
  norm_num [maxCredibleAFDominant]

/-- `maxToleratedCount n q = c + 1` at the mean `x = n · q`, for `0 < k` and `0 ≤ x / k ≤ 1`, if
`B` is at least the upper bound from `Real.exp_bound'` at `x / k` with `n := 10`
(so `exp x ≤ B ^ k`),
`19 / 20 · B ^ k ≤ ∑_{j < c + 2} x^j / j!` and
`∑_{j < c + 1} x^j / j! < 19 / 20 · ∑_{j < m} x^j / j!` (a lower bound on `19 / 20 · exp x`). -/
private theorem maxToleratedCount_eq_succ_of_taylor {n : ℕ} {q : ℝ} (x B : ℝ) (k m c : ℕ)
    (hx : (n : ℝ) * q = x) (hk : 0 < k) (h0 : 0 ≤ x / k) (h1 : x / k ≤ 1)
    (hB : ∑ i ∈ range 10, (x / k) ^ i / (i.factorial : ℝ) +
      (x / k) ^ 10 * (10 + 1) / ((Nat.factorial 10 : ℝ) * 10) ≤ B)
    (hc : 19 / 20 * B ^ k ≤ ∑ j ∈ range (c + 2), x ^ j / (j.factorial : ℝ))
    (hlt : ∑ j ∈ range (c + 1), x ^ j / (j.factorial : ℝ) <
      19 / 20 * ∑ j ∈ range m, x ^ j / (j.factorial : ℝ)) :
    maxToleratedCount n q = c + 1 := by
  have hx0 : 0 ≤ x := by simpa using (le_div_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp h0
  subst hx
  exact maxToleratedCount_eq_succ hx0
    (le_poissonCDF_of_exp_le (exp_le_of_exp_div_le hk h0 h1 hB) hc)
    (poissonCDF_lt_of_le_exp (Real.sum_le_exp_of_nonneg hx0 m) hlt)

theorem maxToleratedCount_hcm : maxToleratedCount 121412 (4 / 100000) = 9 := by
  refine maxToleratedCount_eq_succ_of_taylor (30353 / 6250) (26414 / 10000) 5 16 8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;>
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]

theorem maxToleratedCount_hcm_one : maxToleratedCount 121412 (2 / 100000) = 5 := by
  refine maxToleratedCount_eq_succ_of_taylor (30353 / 12500) (22467 / 10000) 3 10 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;>
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]

end Example

/-! ### The page's statement -/

/-- **Maximum credible population allele frequency for a Mendelian variant** (Whiffin et al.
2017). Let a parental genotype law `P` on ordered pairs of alleles of a finite type give the
population's genotypes the Hardy–Weinberg law `offspring P`, with allele frequencies
`p = gamete P`, and write `H(g)` for `(offspring P g).toReal`. Let an individual of genotype `g`
be affected with weight `f g` (a probability when `0 ≤ f g ≤ 1`), for any real function `f`: the
prevalence is `prevalence = ∑_g H(g) · f(g)`, of which the individuals with a genotype in a set
`C` make up `∑_{g ∈ C} H(g) · f(g)`.

1. **Dominant model.** Let `v` be an allele of frequency `q = p(v)`, with carriers
   `C_v = {(a, b) | a = v ∨ b = v}`. Assume `A ≥ 0`, `φ > 0` and `prevalence ≤ π`; that the
   carriers, whose cases are attributed to `v`, make up at most a fraction `A` of the prevalence,
   `∑_{g ∈ C_v} H(g) · f(g) ≤ A · prevalence`; and that their mean penetrance is at least `φ`,
   `φ · ∑_{g ∈ C_v} H(g) ≤ ∑_{g ∈ C_v} H(g) · f(g)`. Then the carrier frequency
   `carrierProb q = 1 - (1 - q)²` is at most `2 · q_max`, where `q_max = π · A / (2 · φ)`
   (`maxCredibleAFDominant`), and `q ≤ q_max + 2 · q_max²`. To first order in `q` the carrier
   frequency is `2 · q`, and the bound reads `q ≤ q_max`.
2. **Recessive model.** Let `S` be a finite set of alleles, a gene's pathogenic alleles, of total
   frequency `q_S = ∑_{a ∈ S} p(a)`, and `v` an allele with `p(v) ≤ A · q_S`. Assume `G ≥ 0`,
   `A ≥ 0`, `φ > 0` and `prevalence ≤ π`; that the genotypes with both alleles in `S`, whose
   cases are attributed to the gene, make up at most a fraction `G` of the prevalence,
   `∑_{g ∈ S × S} H(g) · f(g) ≤ G · prevalence`; and that their mean penetrance is at least `φ`,
   `φ · ∑_{g ∈ S × S} H(g) ≤ ∑_{g ∈ S × S} H(g) · f(g)`. Then `p(v) ≤ A · √(π · G / φ)`
   (`maxCredibleAFRecessive`).
3. **Maximum tolerated allele count.** For `n` chromosomes and a frequency `q ≥ 0`, the count
   `c = maxToleratedCount n q` is the smallest with `P(Poisson(n · q) ≤ c) ≥ 0.95`:
   `P(Poisson(n · q) ≤ c) ≥ 0.95`, and `P(Poisson(n · q) ≤ c') < 0.95` for every `c' < c`. For
   every frequency `0 ≤ f ≤ q`, `P(Poisson(n · f) > c) ≤ 0.05`, so the test that rejects the
   frequencies at most `q` when the count exceeds `c` has level `5%`. If `n > 0` and `q > 0`,
   then `P(Poisson(n · q) > c) > 0`.
4. **Filtering allele frequency.** Let `n > 0`. For every count `k` and frequency `q > 0`,
   `q ≤ filteringAF n k` if and only if `maxToleratedCount n q < k`: a variant is flagged for a
   disorder of maximum credible frequency `q` exactly when its count exceeds the disorder's
   maximum tolerated count. For `k > 0`, `filteringAF n k` is the largest `f ≥ 0` with
   `maxToleratedCount n f < k`, and `P(Poisson(n · filteringAF n k) ≥ k) = 0.05`, so that
   `n · filteringAF n k` is Garwood's exact lower `95%` limit for a Poisson mean after observing
   `k`. For every frequency `f ≥ 0`, if `K` has law `Poisson(n · f)`, then
   `P(filteringAF n K ≤ f) ≥ 0.95`: `filteringAF n K` is a lower one-sided `95%` confidence bound
   for `f`.
5. **Hypertrophic cardiomyopathy.** `maxCredibleAFDominant (1/500) (1/50) (1/2) = 4 · 10⁻⁵` and
   `maxToleratedCount 121412 (4 · 10⁻⁵) = 9`, at the Poisson mean `121412 · 4 · 10⁻⁵ = 4.85648`;
   for `φ = 1`, `maxCredibleAFDominant (1/500) (1/50) 1 = 2 · 10⁻⁵` and
   `maxToleratedCount 121412 (2 · 10⁻⁵) = 5`, at the mean `2.42824`. -/
theorem maxCredibleAF_spec :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] (P : PMF (α × α)) (f : α × α → ℝ) (v : α)
        (π A φ : ℝ), 0 ≤ A → 0 < φ → prevalence (fun g => (offspring P g).toReal) f ≤ π →
        ∑ g ∈ univ.filter (fun g : α × α => g.1 = v ∨ g.2 = v), (offspring P g).toReal * f g ≤
          A * prevalence (fun g => (offspring P g).toReal) f →
        φ * ∑ g ∈ univ.filter (fun g : α × α => g.1 = v ∨ g.2 = v), (offspring P g).toReal ≤
          ∑ g ∈ univ.filter (fun g : α × α => g.1 = v ∨ g.2 = v),
            (offspring P g).toReal * f g →
        carrierProb (gamete P v).toReal ≤ 2 * maxCredibleAFDominant π A φ ∧
          (gamete P v).toReal ≤
            maxCredibleAFDominant π A φ + 2 * maxCredibleAFDominant π A φ ^ 2) ∧
    (∀ {α : Type u} [Fintype α] (P : PMF (α × α)) (f : α × α → ℝ) (S : Finset α) (v : α)
        (π G A φ : ℝ), 0 ≤ G → 0 ≤ A → 0 < φ →
        prevalence (fun g => (offspring P g).toReal) f ≤ π →
        ∑ g ∈ S ×ˢ S, (offspring P g).toReal * f g ≤
          G * prevalence (fun g => (offspring P g).toReal) f →
        φ * ∑ g ∈ S ×ˢ S, (offspring P g).toReal ≤ ∑ g ∈ S ×ˢ S, (offspring P g).toReal * f g →
        (gamete P v).toReal ≤ A * ∑ a ∈ S, (gamete P a).toReal →
        (gamete P v).toReal ≤ maxCredibleAFRecessive π G A φ) ∧
    (∀ (n : ℕ) (q : ℝ≥0),
        19 / 20 ≤ (poissonMeasure (n * q)).real (Set.Iic (maxToleratedCount n q)) ∧
          ∀ c < maxToleratedCount n q, (poissonMeasure (n * q)).real (Set.Iic c) < 19 / 20) ∧
    (∀ (n : ℕ) (q f : ℝ≥0), f ≤ q →
        (poissonMeasure (n * f)).real (Set.Ioi (maxToleratedCount n q)) ≤ 1 / 20) ∧
    (∀ (n : ℕ) (q : ℝ≥0), 0 < n → 0 < q →
        0 < (poissonMeasure (n * q)).real (Set.Ioi (maxToleratedCount n q))) ∧
    (∀ n k : ℕ, 0 < n → ∀ q : ℝ, 0 < q → (q ≤ filteringAF n k ↔ maxToleratedCount n q < k)) ∧
    (∀ n k : ℕ, 0 < n → 0 < k →
        IsGreatest {f : ℝ | 0 ≤ f ∧ maxToleratedCount n f < k} (filteringAF n k) ∧
          (poissonMeasure (n * (filteringAF n k).toNNReal)).real (Set.Ici k) = 1 / 20) ∧
    (∀ (n : ℕ) (f : ℝ≥0), 0 < n →
        19 / 20 ≤ (poissonMeasure (n * f)).real {j | filteringAF n j ≤ f}) ∧
    maxCredibleAFDominant (1 / 500) (1 / 50) (1 / 2) = 4 / 100000 ∧
    maxToleratedCount 121412 (4 / 100000) = 9 ∧
    maxCredibleAFDominant (1 / 500) (1 / 50) 1 = 2 / 100000 ∧
    maxToleratedCount 121412 (2 / 100000) = 5 := by
  refine ⟨fun P f v π A φ hA hφ hπ hcontrib hpen =>
      dominant_bound P f v hA hφ hπ hcontrib hpen,
    fun P f S v π G A φ hG hA hφ hπ hcontrib hpen hallele =>
      recessive_bound P f S v hG hA hφ hπ hcontrib hpen hallele,
    fun n q => ⟨le_poissonMeasure_Iic_maxToleratedCount n q,
      fun c hc => poissonMeasure_Iic_lt_of_lt_maxToleratedCount n q hc⟩,
    fun n q f hfq => poissonMeasure_Ioi_maxToleratedCount_le n hfq,
    fun n q hn hq => poissonMeasure_Ioi_maxToleratedCount_pos hn hq,
    fun n k hn q hq => le_filteringAF_iff hn k hq,
    fun n k hn hk => ?_,
    fun n f hn => filteringAF_coverage hn f,
    maxCredibleAFDominant_hcm, maxToleratedCount_hcm, maxCredibleAFDominant_hcm_one,
    maxToleratedCount_hcm_one⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨?_, poissonMeasure_Ici_filteringAF hn k⟩
  rw [setOf_maxToleratedCount_lt_succ hn k, filteringAF_succ hn]
  exact isGreatest_Icc (garwoodUpper_div_nonneg n k)

end Domains.Biology.StatisticalGenetics.MaxCredibleAlleleFrequency
