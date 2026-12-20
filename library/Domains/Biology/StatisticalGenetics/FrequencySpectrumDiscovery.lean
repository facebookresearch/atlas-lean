/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Expected frequency spectrum and discovery curve of a variant-frequency histogram

A class of variant sites has population frequencies described by a frequency histogram: a
finite set `X ⊂ (0, 1]` and, for each `x ∈ X`, a number `h x` of sites whose non-reference
allele has population frequency `x`. Sampling `k` alleles, a site of frequency `x` is seen in
`i` of them with probability `binomPmf k x i = C(k,i) x^i (1-x)^(k-i)`, independently across
sites. The sample site frequency spectrum `Fᵢ` (`spectrumCount`) counts the sites seen in
exactly `i` of the alleles; `expectSpectrum` is the expectation over the
product-of-Binomials law `siteSampleProb` on per-site count outcomes.

Recorded here (`expectedSpectrum_discoveryCurve`): the expected spectrum
`E[Fᵢ] = Σ_{x ∈ X} h(x) binomPmf k x i`; the discovery curve `D(N)` (`discovery`), the
expected number of distinct variants (`distinctCount`) in `N` alleles, with its increments
(also the expected singleton count per allele, as in the Good–Turing identity
`expect_missingMass` of `Domains.Biology.StatisticalGenetics.GoodTuring`), monotonicity,
concavity and limit; and the limit of identifiability through the histogram moments `mⱼ`
(`histMoment`): each `E[Fᵢ]` for `1 ≤ i ≤ k` involves only `m₁, …, mₖ`, while `D(N)` involves
moments up to order `N`, so two histograms with the same first `k` moments share their
expected spectrum in a cohort of `k` alleles yet may have different discovery curves
beyond `k`.

Source: J. Zou, G. Valiant, P. Valiant, K. Karczewski, S. O. Chan, K. Samocha, M. Lek,
S. Sunyaev, M. Daly and D. G. MacArthur, "Quantifying unobserved protein-coding variants
in human populations provides a roadmap for large-scale sequencing projects", Nature
Communications 7 (2016), 13293, https://doi.org/10.1038/ncomms13293, Methods, "UnseenEst
algorithm". Zou et al. describe the expected spectrum and the expected number of distinct variants.
Their variant-frequency histogram uses fractions of variants; the formulas here use numbers of sites
at positive frequencies. The increment and singleton identities, monotonicity, concavity, limit and
moment results are not attributed to the paper.
-/

open Finset
open MathlibExt.Biology.CancerGenomics.DetectionPower

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.FrequencySpectrumDiscoveryWanted

/-- The variant sites of a frequency histogram: for each frequency `x ∈ X`, `h x` sites. -/
def VariantSite (X : Finset ℝ) (h : ℝ → ℕ) : Type := Σ x : {x // x ∈ X}, Fin (h x.1)

noncomputable instance (X : Finset ℝ) (h : ℝ → ℕ) : Fintype (VariantSite X h) :=
  inferInstanceAs (Fintype (Σ x : {x // x ∈ X}, Fin (h x.1)))

noncomputable instance (X : Finset ℝ) (h : ℝ → ℕ) : DecidableEq (VariantSite X h) :=
  inferInstanceAs (DecidableEq (Σ x : {x // x ∈ X}, Fin (h x.1)))

/-- Population frequency of a variant site. -/
def siteFreq (X : Finset ℝ) (h : ℝ → ℕ) (s : VariantSite X h) : ℝ := (s.1).1

/-- Probability weight of a per-site count outcome `c` in a sample of `k` alleles: the product
over sites of the Binomial laws, sites sampled independently. -/
noncomputable def siteSampleProb (X : Finset ℝ) (h : ℝ → ℕ) (k : ℕ)
    (c : VariantSite X h → Fin (k + 1)) : ℝ :=
  ∏ s, binomPmf k (siteFreq X h s) (c s)

/-- `Fᵢ`: the number of sites observed in exactly `i` of the `k` alleles. -/
noncomputable def spectrumCount (X : Finset ℝ) (h : ℝ → ℕ) {k : ℕ}
    (c : VariantSite X h → Fin (k + 1)) (i : ℕ) : ℕ :=
  #{s | (c s).val = i}

/-- The number of distinct variants observed: the sites seen in at least one allele. -/
noncomputable def distinctCount (X : Finset ℝ) (h : ℝ → ℕ) {k : ℕ}
    (c : VariantSite X h → Fin (k + 1)) : ℕ :=
  #{s | (c s).val ≠ 0}

/-- Expectation over per-site count outcomes in a sample of `k` alleles. -/
noncomputable def expectSpectrum (X : Finset ℝ) (h : ℝ → ℕ) (k : ℕ)
    (f : (VariantSite X h → Fin (k + 1)) → ℝ) : ℝ :=
  ∑ c, siteSampleProb X h k c * f c

/-- Discovery curve: the expected number of distinct variants in `N` alleles, in closed form. -/
noncomputable def discovery (X : Finset ℝ) (h : ℝ → ℕ) (N : ℕ) : ℝ :=
  ∑ x ∈ X, (h x : ℝ) * (1 - (1 - x) ^ N)

/-- `mⱼ`: the `j`-th moment of the frequency histogram. -/
noncomputable def histMoment (X : Finset ℝ) (h : ℝ → ℕ) (j : ℕ) : ℝ :=
  ∑ x ∈ X, (h x : ℝ) * x ^ j

private theorem product_expectation {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (p : ι → α → ℝ) (hp : ∀ t, ∑ a, p t a = 1)
    (s : ι) (f : α → ℝ) :
    (∑ c : ι → α, (∏ t, p t (c t)) * f (c s)) = ∑ a, p s a * f a := by
  classical
  calc
    _ = ∑ c : ι → α, ∏ t, p t (c t) * (if t = s then f (c t) else 1) := by
      apply sum_congr rfl
      intro c _
      rw [prod_mul_distrib]
      simp only [prod_ite_eq', mem_univ, ite_true]
    _ = ∏ t, ∑ a, p t a * (if t = s then f a else 1) :=
      (Fintype.prod_sum (fun t a => p t a * (if t = s then f a else 1))).symm
    _ = ∏ t, if t = s then ∑ a, p s a * f a else 1 := by
      apply prod_congr rfl
      intro t _
      by_cases ht : t = s
      · subst t
        simp
      · simp [ht, hp]
    _ = _ := by simp only [prod_ite_eq', mem_univ, ite_true]

private theorem site_sum (X : Finset ℝ) (h : ℝ → ℕ) (f : ℝ → ℝ) :
    (∑ s : VariantSite X h, f (siteFreq X h s)) = ∑ x ∈ X, (h x : ℝ) * f x := by
  classical
  change (∑ s : Σ x : {x // x ∈ X}, Fin (h x.1), f s.1.1) = _
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Finset.sum_coe_sort X (fun x => (h x : ℝ) * f x)

private theorem binomial_normalized (k : ℕ) (x : ℝ) :
    (∑ a : Fin (k + 1), binomPmf k x a) = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact sum_binomPmf k x

private theorem spectrum_formula (X : Finset ℝ) (h : ℝ → ℕ) (k i : ℕ)
    (hi : i ≤ k) :
    expectSpectrum X h k (fun c => (spectrumCount X h c i : ℝ)) =
      ∑ x ∈ X, (h x : ℝ) * binomPmf k x i := by
  classical
  have hc (c : VariantSite X h → Fin (k + 1)) :
      (spectrumCount X h c i : ℝ) = ∑ s, if (c s).val = i then (1 : ℝ) else 0 := by
    simp [spectrumCount]
  simp_rw [expectSpectrum, hc, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ s : VariantSite X h, binomPmf k (siteFreq X h s) i := by
      apply sum_congr rfl
      intro s _
      simp only [siteSampleProb]
      rw [product_expectation
        (fun t (a : Fin (k + 1)) => binomPmf k (siteFreq X h t) a)
        (fun t => binomial_normalized k (siteFreq X h t)) s (fun a => if a.val = i then 1 else 0)]
      rw [Fin.sum_univ_eq_sum_range
        (fun a : ℕ => binomPmf k (siteFreq X h s) a * (if a = i then 1 else 0)) (k + 1)]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range,
        Nat.lt_succ_of_le hi, ite_true]
    _ = _ := site_sum X h (fun x => binomPmf k x i)

private theorem distinct_formula (X : Finset ℝ) (h : ℝ → ℕ) (N : ℕ) :
    expectSpectrum X h N (fun c => (distinctCount X h c : ℝ)) = discovery X h N := by
  classical
  have hc (c : VariantSite X h → Fin (N + 1)) :
      (distinctCount X h c : ℝ) = ∑ s, if (c s).val ≠ 0 then (1 : ℝ) else 0 := by
    rw [distinctCount, ← sum_boole]
  simp_rw [expectSpectrum, hc, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ s : VariantSite X h, (1 - (1 - siteFreq X h s) ^ N) := by
      apply sum_congr rfl
      intro s _
      simp only [siteSampleProb]
      rw [product_expectation
        (fun t (a : Fin (N + 1)) => binomPmf N (siteFreq X h t) a)
        (fun t => binomial_normalized N (siteFreq X h t)) s (fun a => if a.val ≠ 0 then 1 else 0)]
      have he (a : Fin (N + 1)) :
          binomPmf N (siteFreq X h s) a * (if a.val ≠ 0 then 1 else 0) =
          binomPmf N (siteFreq X h s) a -
            (if a = 0 then binomPmf N (siteFreq X h s) a else 0) := by
        by_cases ha : a = 0 <;> simp [ha]
      simp_rw [he, sum_sub_distrib]
      simp only [sum_ite_eq', mem_univ, ite_true]
      rw [binomial_normalized]
      simp [binomPmf]
    _ = _ := site_sum X h (fun x => 1 - (1 - x) ^ N)

private theorem discovery_step (X : Finset ℝ) (h : ℝ → ℕ) (N : ℕ) :
    discovery X h (N + 1) - discovery X h N =
      ∑ x ∈ X, (h x : ℝ) * x * (1 - x) ^ N := by
  rw [discovery, discovery, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [pow_succ]
  ring

private theorem discovery_singleton (X : Finset ℝ) (h : ℝ → ℕ) (N : ℕ) :
    discovery X h (N + 1) - discovery X h N =
      expectSpectrum X h (N + 1) (fun c => (spectrumCount X h c 1 : ℝ)) / (N + 1) := by
  rw [discovery_step, spectrum_formula X h (N + 1) 1 (by omega), sum_div]
  apply sum_congr rfl
  intro x _
  simp only [binomPmf, Nat.choose_one_right, pow_one, Nat.add_sub_cancel]
  have hn : (N + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  simp only [Nat.cast_add, Nat.cast_one]

private theorem discovery_shape (X : Finset ℝ) (h : ℝ → ℕ)
    (hX : ∀ x ∈ X, 0 < x ∧ x ≤ 1) :
    Monotone (discovery X h) ∧
      Antitone (fun N => discovery X h (N + 1) - discovery X h N) := by
  constructor
  · apply monotone_nat_of_le_succ
    intro N
    have hn : 0 ≤ discovery X h (N + 1) - discovery X h N := by
      rw [discovery_step]
      apply sum_nonneg
      intro x hx
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hX x hx).1.le)
        (pow_nonneg (sub_nonneg.mpr (hX x hx).2) _)
    linarith
  · apply antitone_nat_of_succ_le
    intro N
    rw [discovery_step, discovery_step]
    apply sum_le_sum
    intro x hx
    rw [pow_succ]
    have hw : 0 ≤ (h x : ℝ) * x * (1 - x) ^ N := by
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hX x hx).1.le)
        (pow_nonneg (sub_nonneg.mpr (hX x hx).2) _)
    nlinarith [(hX x hx).1]

private theorem discovery_limit (X : Finset ℝ) (h : ℝ → ℕ)
    (hX : ∀ x ∈ X, 0 < x ∧ x ≤ 1) :
    Filter.Tendsto (discovery X h) Filter.atTop (nhds (∑ x ∈ X, (h x : ℝ))) := by
  unfold discovery
  have hx (x : ℝ) (hx : x ∈ X) :
      Filter.Tendsto (fun N : ℕ => (h x : ℝ) * (1 - (1 - x) ^ N))
        Filter.atTop (nhds ((h x : ℝ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr (hX x hx).2) (by linarith [(hX x hx).1])))
  simpa only [sub_zero, mul_one] using tendsto_finsetSum X hx

private theorem power_expansion (x : ℝ) (n : ℕ) :
    (1 - x) ^ n = ∑ t ∈ range (n + 1), (n.choose t : ℝ) * (-1) ^ t * x ^ t := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  apply sum_congr rfl
  intro t _
  simp only [one_pow, mul_one]
  rw [neg_pow]
  ring

private theorem spectrum_moments (X : Finset ℝ) (h : ℝ → ℕ) (k i : ℕ)
    (hi : i ≤ k) :
    expectSpectrum X h k (fun c => (spectrumCount X h c i : ℝ)) =
      (k.choose i : ℝ) * ∑ t ∈ range (k - i + 1),
        ((k - i).choose t : ℝ) * (-1) ^ t * histMoment X h (i + t) := by
  rw [spectrum_formula X h k i hi]
  simp_rw [histMoment, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [binomPmf, power_expansion]
  simp_rw [mul_sum, pow_add]
  apply sum_congr rfl
  intro t _
  ring

private theorem discovery_power (x : ℝ) (N : ℕ) :
    1 - (1 - x) ^ N =
      ∑ j ∈ Icc 1 N, (-1) ^ (j + 1) * (N.choose j : ℝ) * x ^ j := by
  rw [power_expansion, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  calc
    _ = -(∑ j ∈ range N, (N.choose (j + 1) : ℝ) * (-1) ^ (j + 1) * x ^ (j + 1)) := by ring
    _ = _ := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      rw [pow_succ]
      ring

private theorem discovery_moments (X : Finset ℝ) (h : ℝ → ℕ) (N : ℕ) :
    discovery X h N =
      ∑ j ∈ Icc 1 N, (-1) ^ (j + 1) * (N.choose j : ℝ) * histMoment X h j := by
  rw [discovery]
  simp_rw [discovery_power, histMoment, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  ring

private theorem spectra_of_moments (X₁ X₂ : Finset ℝ) (h₁ h₂ : ℝ → ℕ) (k : ℕ)
    (hm : ∀ j ∈ Icc 1 k, histMoment X₁ h₁ j = histMoment X₂ h₂ j)
    (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    expectSpectrum X₁ h₁ k (fun c => (spectrumCount X₁ h₁ c i : ℝ)) =
      expectSpectrum X₂ h₂ k (fun c => (spectrumCount X₂ h₂ c i : ℝ)) := by
  rw [spectrum_moments X₁ h₁ k i hik, spectrum_moments X₂ h₂ k i hik]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [hm (i + t) (mem_Icc.mpr ⟨by omega, by have := mem_range.mp ht; omega⟩)]

private noncomputable def collected (s : Finset ℕ) (x : ℕ → ℝ) (a : ℕ → ℕ) : ℝ → ℕ :=
  fun y => ∑ t ∈ s, if y = x t then a t else 0

private theorem collected_support (s : Finset ℕ) (x : ℕ → ℝ) (a : ℕ → ℕ)
    (y : ℝ) (hy : y ∉ s.image x) : collected s x a y = 0 := by
  classical
  apply sum_eq_zero
  intro t ht
  have he : y ≠ x t := by
    intro he
    exact hy (mem_image.mpr ⟨t, ht, he.symm⟩)
  simp [he]

private theorem collected_sum (s : Finset ℕ) (x : ℕ → ℝ) (a : ℕ → ℕ) (f : ℝ → ℝ) :
    (∑ y ∈ s.image x, (collected s x a y : ℝ) * f y) =
      ∑ t ∈ s, (a t : ℝ) * f (x t) := by
  classical
  simp_rw [collected, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_image.mpr ⟨t, ht, rfl⟩, ite_true]

private theorem collected_difference (s : Finset ℕ) (x : ℕ → ℝ) (c : ℕ → ℤ)
    (f : ℝ → ℝ) :
    (∑ y ∈ s.image x, (collected s x (fun t => (c t).toNat) y : ℝ) * f y) -
      (∑ y ∈ s.image x, (collected s x (fun t => (-c t).toNat) y : ℝ) * f y) =
      ∑ t ∈ s, (c t : ℝ) * f (x t) := by
  rw [collected_sum, collected_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  have hc : ((c t).toNat : ℝ) - ((-c t).toNat : ℝ) = (c t : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg (c t)
  rw [← sub_mul, hc]

private theorem difference_monomial (n j : ℕ) :
    (∑ t ∈ range (n + 1), (((-1) ^ (n - t) * (n.choose t : ℤ) : ℤ) : ℝ) *
      (1 + (t : ℝ)) ^ j) = ((fwdDiff 1)^[n] (fun r : ℝ => r ^ j)) 1 := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro t _
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]

private theorem scaled_difference (n j : ℕ) :
    (∑ t ∈ range (n + 1), (((-1) ^ (n - t) * (n.choose t : ℤ) : ℤ) : ℝ) *
      ((1 + (t : ℝ)) / (n + 1 : ℝ)) ^ j) =
      (((fwdDiff 1)^[n] (fun r : ℝ => r ^ j)) 1) / (n + 1 : ℝ) ^ j := by
  simp_rw [div_pow, ← mul_div_assoc]
  rw [← sum_div, difference_monomial]

private theorem nonidentifiability (k : ℕ) :
    ∃ (X₁ X₂ : Finset ℝ) (h₁ h₂ : ℝ → ℕ),
      (∀ x ∈ X₁, 0 < x ∧ x ≤ 1) ∧ (∀ x ∉ X₁, h₁ x = 0) ∧
      (∀ x ∈ X₂, 0 < x ∧ x ≤ 1) ∧ (∀ x ∉ X₂, h₂ x = 0) ∧
      (∀ j ∈ Icc 1 k, histMoment X₁ h₁ j = histMoment X₂ h₂ j) ∧
      ∃ N : ℕ, k < N ∧ discovery X₁ h₁ N ≠ discovery X₂ h₂ N := by
  classical
  let n := k + 1
  let s := range (n + 1)
  let x := fun t : ℕ => (1 + (t : ℝ)) / (n + 1 : ℝ)
  let c := fun t : ℕ => (-1) ^ (n - t) * (n.choose t : ℤ)
  let X := s.image x
  let h₁ := collected s x (fun t => (c t).toNat)
  let h₂ := collected s x (fun t => (-c t).toNat)
  have hX : ∀ y ∈ X, 0 < y ∧ y ≤ 1 := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    have ht' : t ≤ n := Nat.le_of_lt_succ (mem_range.mp ht)
    have hn : (0 : ℝ) < n + 1 := by positivity
    constructor
    · exact div_pos (by positivity) hn
    · apply (div_le_one hn).mpr
      exact_mod_cast (show 1 + t ≤ n + 1 by omega)
  have hm (j : ℕ) : histMoment X h₁ j - histMoment X h₂ j =
      (((fwdDiff 1)^[n] (fun r : ℝ => r ^ j)) 1) / (n + 1 : ℝ) ^ j := by
    change (∑ y ∈ s.image x, (h₁ y : ℝ) * y ^ j) -
      (∑ y ∈ s.image x, (h₂ y : ℝ) * y ^ j) = _
    rw [collected_difference]
    exact scaled_difference n j
  have hmatch : ∀ j ∈ Icc 1 k, histMoment X h₁ j = histMoment X h₂ j := by
    intro j hj
    have hdiff := hm j
    rw [fwdDiff_iter_pow_eq_zero_of_lt (by have := (mem_Icc.mp hj).2; omega),
      Pi.zero_apply, zero_div] at hdiff
    exact sub_eq_zero.mp hdiff
  refine ⟨X, X, h₁, h₂, hX, collected_support s x _, hX,
    collected_support s x _, hmatch, n, by omega, ?_⟩
  have htop : histMoment X h₁ n - histMoment X h₂ n =
      (n.factorial : ℝ) / (n + 1 : ℝ) ^ n := by
    rw [hm, fwdDiff_iter_eq_factorial]
    rfl
  have hnonzero : histMoment X h₁ n ≠ histMoment X h₂ n := by
    intro he
    rw [he, sub_self] at htop
    have hpos : (0 : ℝ) < (n.factorial : ℝ) / (n + 1 : ℝ) ^ n := by
      positivity
    linarith
  intro he
  rw [discovery_moments, discovery_moments] at he
  have hrange : ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ (j + 1) * (n.choose j : ℝ) *
      histMoment X h₁ j = ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ (j + 1) *
      (n.choose j : ℝ) * histMoment X h₂ j := by
    apply sum_congr rfl
    intro j hj
    rw [hmatch j hj]
  change (∑ j ∈ Icc 1 (k + 1), _) = (∑ j ∈ Icc 1 (k + 1), _) at he
  rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), hrange] at he
  simp only [n, Nat.choose_self, Nat.cast_one, mul_one] at he
  have hcancel := add_left_cancel he
  have hsign : (-1 : ℝ) ^ (k + 1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hnonzero (mul_left_cancel₀ hsign hcancel)

/-- **Expected frequency spectrum and discovery curve of a variant-frequency histogram**
(Zou et al. 2016, Methods, "UnseenEst algorithm"). Let `X ⊂ (0, 1]` be finite and `h x`
the number of variant sites of population frequency `x`, supported on `X`. Sample `k`
alleles, each site independently Binomial (`siteSampleProb`), and let `Fᵢ`
(`spectrumCount`) be the number of sites seen in exactly `i` alleles.

1. **Expected spectrum.** `E[Fᵢ] = Σ_{x ∈ X} h(x) binomPmf k x i` for `1 ≤ i ≤ k`.
2. **Discovery curve.** The expected number of distinct variants (`distinctCount`) in `N`
   alleles is `D(N) = Σ_{x ∈ X} h(x) (1 - (1-x)^N)` (`discovery`); `D` is nondecreasing
   and concave (antitone increments) in `N`, with increments
   `D(N+1) - D(N) = Σ_x h(x) x (1-x)^N = E[F₁⁽ᴺ⁺¹⁾] / (N+1)`, and `D(N) → Σ_x h(x)`.
3. **Limit of identifiability.** For `1 ≤ i ≤ k`,
   `E[Fᵢ] = C(k,i) Σ_{t=0}^{k-i} C(k-i,t) (-1)^t m_{i+t}`, so `E[Fᵢ]` depends on `h` only
   through the moments `mⱼ = Σ_x h(x) x^j` (`histMoment`) for `i ≤ j ≤ k`, whereas
   `D(N) = Σ_{j=1}^N (-1)^{j+1} C(N,j) mⱼ` involves moments up to order `N`. Two
   histograms with the same first `k` moments produce the same `E[Fᵢ]` for `1 ≤ i ≤ k` in
   a cohort of `k` alleles, and for every `k` there are two such histograms whose
   discovery curves differ at some `N > k`.

Values of `h` outside `X` do not enter any sum over `X`, so no separate `∀ x ∉ X, h x = 0`
hypothesis is needed.

Source: Zou et al. (2016), https://doi.org/10.1038/ncomms13293. Zou et al. describe the expected
spectrum and the expected number of distinct variants. Their variant-frequency histogram uses
fractions of variants; the formulas here use numbers of sites at positive frequencies. The increment
and singleton identities, monotonicity, concavity, limit and moment results are not attributed to
the paper. -/
public theorem expectedSpectrum_discoveryCurve (X : Finset ℝ) (h : ℝ → ℕ)
    (hX : ∀ x ∈ X, 0 < x ∧ x ≤ 1) :
    -- 1. Expected spectrum.
    (∀ (k i : ℕ), 1 ≤ i → i ≤ k →
      expectSpectrum X h k (fun c => (spectrumCount X h c i : ℝ)) =
        ∑ x ∈ X, (h x : ℝ) * binomPmf k x i) ∧
    -- 2. Discovery curve: expectation equals the closed form.
    (∀ N : ℕ, expectSpectrum X h N (fun c => (distinctCount X h c : ℝ)) =
        discovery X h N) ∧
    -- 2. Discovery increments: closed form and singleton identity.
    (∀ N : ℕ, discovery X h (N + 1) - discovery X h N =
        ∑ x ∈ X, (h x : ℝ) * x * (1 - x) ^ N ∧
      discovery X h (N + 1) - discovery X h N =
        expectSpectrum X h (N + 1) (fun c => (spectrumCount X h c 1 : ℝ)) / (N + 1)) ∧
    -- 2. The discovery curve is nondecreasing and concave.
    (Monotone (discovery X h) ∧
      Antitone (fun N => discovery X h (N + 1) - discovery X h N)) ∧
    -- 2. The discovery curve tends to the total number of sites.
    Filter.Tendsto (discovery X h) Filter.atTop (nhds (∑ x ∈ X, (h x : ℝ))) ∧
    -- 3. The expected spectrum depends on `h` only through the first `k` moments.
    (∀ (k i : ℕ), 1 ≤ i → i ≤ k →
      expectSpectrum X h k (fun c => (spectrumCount X h c i : ℝ)) =
        (k.choose i : ℝ) * ∑ t ∈ Finset.range (k - i + 1),
          ((k - i).choose t : ℝ) * (-1) ^ t * histMoment X h (i + t)) ∧
    -- 3. The discovery curve involves moments up to order `N`.
    (∀ N : ℕ, discovery X h N =
        ∑ j ∈ Finset.Icc 1 N, (-1) ^ (j + 1) * (N.choose j : ℝ) * histMoment X h j) ∧
    -- 3. Same first `k` moments give the same expected spectrum.
    (∀ (X₁ X₂ : Finset ℝ) (h₁ h₂ : ℝ → ℕ),
      (∀ x ∈ X₁, 0 < x ∧ x ≤ 1) → (∀ x ∉ X₁, h₁ x = 0) →
      (∀ x ∈ X₂, 0 < x ∧ x ≤ 1) → (∀ x ∉ X₂, h₂ x = 0) →
      ∀ k : ℕ, (∀ j ∈ Finset.Icc 1 k, histMoment X₁ h₁ j = histMoment X₂ h₂ j) →
        ∀ i : ℕ, 1 ≤ i → i ≤ k →
          expectSpectrum X₁ h₁ k (fun c => (spectrumCount X₁ h₁ c i : ℝ)) =
          expectSpectrum X₂ h₂ k (fun c => (spectrumCount X₂ h₂ c i : ℝ))) ∧
    -- 3. ... but discovery curves beyond `k` can differ.
    ∀ k : ℕ, ∃ (X₁ X₂ : Finset ℝ) (h₁ h₂ : ℝ → ℕ),
      (∀ x ∈ X₁, 0 < x ∧ x ≤ 1) ∧ (∀ x ∉ X₁, h₁ x = 0) ∧
      (∀ x ∈ X₂, 0 < x ∧ x ≤ 1) ∧ (∀ x ∉ X₂, h₂ x = 0) ∧
      (∀ j ∈ Finset.Icc 1 k, histMoment X₁ h₁ j = histMoment X₂ h₂ j) ∧
      ∃ N : ℕ, k < N ∧ discovery X₁ h₁ N ≠ discovery X₂ h₂ N
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i _ hi
    exact spectrum_formula X h k i hi
  · exact distinct_formula X h
  · intro N
    exact ⟨discovery_step X h N, discovery_singleton X h N⟩
  · exact discovery_shape X h hX
  · exact discovery_limit X h hX
  · intro k i _ hi
    exact spectrum_moments X h k i hi
  · exact discovery_moments X h
  · intro X₁ X₂ h₁ h₂ _ _ _ _ k hm i hi hik
    exact spectra_of_moments X₁ X₂ h₁ h₂ k hm i hi hik
  · exact nonidentifiability

end WantedExt.Biology.StatisticalGenetics.FrequencySpectrumDiscoveryWanted
