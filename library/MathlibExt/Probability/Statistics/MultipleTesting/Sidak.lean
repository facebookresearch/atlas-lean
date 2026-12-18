/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Šidák's correction of the smallest of independent uniform p-values

For `n` tests with p-values `p₁, …, pₙ`, Šidák's correction of a p-value `p` is
`1 - (1 - p) ^ n`, applied to the smallest of the `n` p-values. It is the binomial upper tail
`binomTail n 1 p` (`sidakCorrection_eq_binomTail`), and the smallest of `n` values is their
first order statistic (`orderStatistic_zero_eq_inf'`), so Šidák's correction of the minimum is
the order-statistic p-value `orderStatisticPValue` at index `0`. When the `n` p-values are
independent and each uniform on `[0, 1]`, their minimum `M` satisfies
`P(M ≤ x) = 1 - (1 - x) ^ n` for `x ∈ [0, 1]`, so the corrected value `1 - (1 - M) ^ n` is again
uniform on `[0, 1]`.

## Main definitions

* `sidakCorrection n p = 1 - (1 - p) ^ n`.

## Main results

* `sidakCorrection_eq_binomTail`: `sidakCorrection n p = binomTail n 1 p`.
* `orderStatistic_zero_eq_inf'`: the first order statistic of a nonempty sample is its minimum.
* `measure_inf'_le_eq_of_iIndepFun`: for independent p-values `pᵢ` (`i ∈ s`, `s` a nonempty
  finite set with `n` elements), each uniform on `[0, 1]`, and `x ∈ [0, 1]`,
  `μ {min_{i ∈ s} pᵢ ≤ x} = 1 - (1 - x) ^ n`.
* `hasLaw_sidakCorrection_inf'_of_iIndepFun`: under the same hypotheses, Šidák's correction
  `1 - (1 - min_{i ∈ s} pᵢ) ^ n` of the minimum is uniform on `[0, 1]`.

## Implementation notes

The two results on independent uniform p-values are the case of index `0` of
`ProbabilityTheory.measureReal_orderStatistic_le` and
`ProbabilityTheory.hasLaw_orderStatisticPValue`, and are derived from them through the two
identities above. Those take mutually independent measurable random variables indexed by
`Fin n`. The versions here take p-values indexed by a nonempty finite set `s`, independence being
asked of the family `fun i : s => p i` indexed by the subtype of `s`, and ask no measurability
beyond what their uniform laws `HasLaw (p i) (volume.restrict (Set.Icc 0 1)) μ` give (as in
`MultipleTesting.Basic`): the proofs index `s` by `Fin s.card` through `Finset.equivFin` and
replace each p-value by a measurable function equal to it almost everywhere.

## References

* [Z. Šidák, *Rectangular Confidence Regions for the Means of Multivariate Normal Distributions*
  (J. Amer. Statist. Assoc. 62 (1967), no. 318, 626–633)][sidak1967rectangular]
  (not read; unverified).
* [A. V. Segrè, DIAGRAM Consortium, MAGIC investigators, L. Groop, V. K. Mootha, M. J. Daly and
  D. Altshuler, *Common Inherited Variation in Mitochondrial Genes Is Not Enriched for
  Associations with Type 2 Diabetes or Related Glycemic Traits* (Materials and Methods,
  Eq. (4))][segre2010mitochondrial].
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.Measurement

/-- **The first order statistic is the minimum.** Let $n \ge 1$ and let $x_0, \dots, x_{n - 1}$ be
elements of a linearly ordered set. Then their first order statistic $x_{(1)}$, the first value
of the sample sorted in nondecreasing order, is $\min_{0 \le j < n} x_j$.

Source: derived here. -/
theorem orderStatistic_zero_eq_inf' {α : Type*} [LinearOrder α] {n : ℕ} (x : Fin n → α)
    (hn : 0 < n) :
    orderStatistic x ⟨0, hn⟩ = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  refine le_antisymm (Finset.le_inf' _ _ fun j _ => ?_) (Finset.inf'_le _ (Finset.mem_univ _))
  calc orderStatistic x ⟨0, hn⟩ ≤ orderStatistic x ((Tuple.sort x).symm j) :=
        monotone_orderStatistic x (Fin.mk_le_mk.2 (Nat.zero_le _))
    _ = x j := by simp only [orderStatistic, Equiv.apply_symm_apply]

end MathlibExt.Probability.Statistics.Measurement

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.Measurement

/-- **Šidák's correction.** For a real number $p$ and a natural number $n$ of tests, Šidák's
correction of $p$ is $1 - (1 - p)^n$.

Source: [Z. Šidák, *Rectangular Confidence Regions for the Means of Multivariate Normal
Distributions* (J. Amer. Statist. Assoc. 62 (1967), no. 318, 626–633)][sidak1967rectangular]
(not read; unverified). The correction is applied in [A. V. Segrè et al., *Common Inherited
Variation in Mitochondrial Genes Is Not Enriched for Associations with Type 2 Diabetes or Related
Glycemic Traits* (Materials and Methods, Eq. (4), p. 11)][segre2010mitochondrial] to the most
significant of the $N$ SNP p-values of a gene, with $n = N$. -/
def sidakCorrection (n : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ n

@[simp]
theorem sidakCorrection_zero (p : ℝ) : sidakCorrection 0 p = 0 := by
  simp [sidakCorrection]

@[simp]
theorem sidakCorrection_one (p : ℝ) : sidakCorrection 1 p = p := by
  simp [sidakCorrection]

theorem sidakCorrection_mem_Icc (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    sidakCorrection n p ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  have h1 : 1 - p ≤ 1 := by linarith [hp.1]
  exact ⟨sub_nonneg.2 (pow_le_one₀ h0 h1), sub_le_self _ (pow_nonneg h0 _)⟩

/-- **Šidák's correction is a binomial upper tail.** For every natural number $n$ and every real
number $p$, Šidák's correction $1 - (1 - p)^n$ is the binomial upper tail at $1$:
$$1 - (1 - p)^n = \sum_{l = 1}^{n} \binom{n}{l} p^l (1 - p)^{n - l}.$$

Source: derived here. -/
theorem sidakCorrection_eq_binomTail (n : ℕ) (p : ℝ) : sidakCorrection n p = binomTail n 1 p := by
  have h := binomTail_eq_mass_add_of_le (Nat.zero_le n) p
  rw [binomTail_zero] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, zero_add] at h
  rw [sidakCorrection]
  linarith

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- Indexing `s` by `Fin s.card` and replacing each p-value by a measurable function equal to it
-- almost everywhere gives the hypotheses of the order-statistic results, with the minimum over
-- `s` equal almost everywhere to the first order statistic.
private theorem exists_fin_measurable_uniform {s : Finset ι} (hs : s.Nonempty)
    {p : ι → Ω → ℝ} (hind : iIndepFun (fun i : s => p i) μ)
    (hunif : ∀ i ∈ s, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    ∃ X : Fin s.card → Ω → ℝ, (∀ j, Measurable (X j)) ∧ iIndepFun X μ ∧
      (∀ j, HasLaw (X j) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) ∧
      ∀ᵐ ω ∂μ, s.inf' hs (fun i => p i ω) = orderStatistic (fun j => X j ω) ⟨0, hs.card_pos⟩ := by
  set e := s.equivFin
  have hae (j : Fin s.card) : AEMeasurable (p (e.symm j)) μ :=
    (hunif _ (e.symm j).2).aemeasurable
  have hX (j : Fin s.card) : p (e.symm j) =ᵐ[μ] (hae j).mk _ := (hae j).ae_eq_mk
  refine ⟨fun j => (hae j).mk _, fun j => (hae j).measurable_mk,
    (iIndepFun_congr hX).1 (hind.precomp e.symm.injective),
    fun j => (hunif _ (e.symm j).2).congr (hX j).symm, ?_⟩
  filter_upwards [ae_all_iff.2 hX] with ω hω
  rw [orderStatistic_zero_eq_inf']
  refine le_antisymm (Finset.le_inf' _ _ fun j _ => ?_) (Finset.le_inf' _ _ fun i hi => ?_)
  · rw [← hω j]
    exact Finset.inf'_le _ (e.symm j).2
  · have h := Finset.inf'_le (fun j => (hae j).mk _ ω) (Finset.mem_univ (e ⟨i, hi⟩))
    rwa [← hω, Equiv.symm_apply_apply] at h

/-- **The minimum of independent uniform p-values.** Let $\mu$ be a measure on a measurable space
$\Omega$, let $s$ be a nonempty finite set with $n$ elements, and let $p_i$ ($i \in s$) be real
random variables on $\Omega$ that are independent under $\mu$, each with the uniform law on
$[0, 1]$ under $\mu$. Then for every $x \in [0, 1]$,
$$\mu\{\omega : \min_{i \in s} p_i(\omega) \le x\} = 1 - (1 - x)^n.$$

Source: derived here. -/
theorem measure_inf'_le_eq_of_iIndepFun {s : Finset ι} (hs : s.Nonempty) {p : ι → Ω → ℝ}
    (hind : iIndepFun (fun i : s => p i) μ)
    (hunif : ∀ i ∈ s, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    μ {ω | s.inf' hs (fun i => p i ω) ≤ x} = ENNReal.ofReal (1 - (1 - x) ^ s.card) := by
  have := hind.isProbabilityMeasure
  obtain ⟨X, hXm, hXind, hXlaw, hmin⟩ := exists_fin_measurable_uniform hs hind hunif
  have hle (j : Fin s.card) : μ.real {ω | X j ω ≤ x} = x := by
    have hI : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h, h0, -⟩
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        exact ⟨h, h0, h.trans hx.2⟩
    rw [(hXlaw j).measureReal_eq (p := fun y => y ≤ x) measurableSet_Iic,
      show {y : ℝ | y ≤ x} = Set.Iic x from rfl, measureReal_restrict_apply measurableSet_Iic, hI,
      Real.volume_real_Icc, sub_zero, max_eq_left hx.1]
  have hset : {ω | s.inf' hs (fun i => p i ω) ≤ x} =ᵐ[μ]
      {ω | orderStatistic (fun j => X j ω) ⟨0, hs.card_pos⟩ ≤ x} := by
    filter_upwards [hmin] with ω hω
    rw [hω]
  rw [← ofReal_measureReal, measureReal_congr hset,
    measureReal_orderStatistic_le hXm hXind hle ⟨0, hs.card_pos⟩, ← sidakCorrection_eq_binomTail,
    sidakCorrection]

/-- **Šidák's correction of the minimum of independent uniform p-values is uniform.** Let $\mu$ be
a measure on a measurable space $\Omega$, let $s$ be a nonempty finite set with $n$ elements, and
let $p_i$ ($i \in s$) be real random variables on $\Omega$ that are independent under $\mu$, each
with the uniform law on $[0, 1]$ under $\mu$. Then Šidák's correction of their minimum,
$1 - (1 - \min_{i \in s} p_i)^n$, has the uniform law on $[0, 1]$ under $\mu$.

Source: derived here. -/
theorem hasLaw_sidakCorrection_inf'_of_iIndepFun {s : Finset ι} (hs : s.Nonempty)
    {p : ι → Ω → ℝ} (hind : iIndepFun (fun i : s => p i) μ)
    (hunif : ∀ i ∈ s, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    HasLaw (fun ω => sidakCorrection s.card (s.inf' hs (fun i => p i ω)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) μ := by
  obtain ⟨X, hXm, hXind, hXlaw, hmin⟩ := exists_fin_measurable_uniform hs hind hunif
  refine (hasLaw_orderStatisticPValue hXm hXind (fun j => (hXlaw j).map_eq)
    ⟨0, hs.card_pos⟩).congr ?_
  filter_upwards [hmin] with ω hω
  rw [hω, orderStatisticPValue, sidakCorrection_eq_binomTail]

end MathlibExt.Probability.Statistics.MultipleTesting
