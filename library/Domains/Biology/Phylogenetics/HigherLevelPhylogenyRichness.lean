/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.HigherLevelPhylogenyRichness.Cut
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsBasis
import MathlibExt.Probability.Statistics.SplitConformalExactCoverage

/-! # Total richness and the density of cut phylogenies -/

@[expose] public section

namespace WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped unitInterval BigOperators ENNReal Topology

noncomputable section

variable {k : ℕ} {S : Skyline k} {x₀ h : ℝ}

open Skyline

variable {xcut : ℝ} {n : ℕ}

private lemma rectangle_ext {m : ℕ} {μ ν : Measure (Fin m → ℝ)} (hμ : μ univ ≠ ∞)
    (h : ∀ J : Fin m → Set ℝ, (∀ i, MeasurableSet (J i)) → μ (univ.pi J) = ν (univ.pi J)) :
    μ = ν := by
  refine Measure.ext_of_generateFrom_of_cover (generateFrom_pi (α := fun _ : Fin m => ℝ)).symm
    (countable_singleton univ) isPiSystem_pi (by simp) ?_ ?_ ?_
  · simpa using hμ
  · rintro _ (rfl : _ = univ) _ ⟨J, hJ, rfl⟩
    simpa only [inter_univ] using h J (mem_univ_pi.mp hJ)
  · rintro _ (rfl : _ = univ)
    simpa using h (fun _ => univ) (fun _ => MeasurableSet.univ)

-- Equality of two coordinates cuts out a proper linear subspace, hence a null set.
private lemma no_ties (m : ℕ) : ∀ᵐ t : Fin m → ℝ, Function.Injective t := by
  have hne (i j : Fin m) (hij : i ≠ j) : ∀ᵐ t : Fin m → ℝ, t i ≠ t j := by
    let ev : Fin m → (Fin m → ℝ) →ₗ[ℝ] ℝ := fun k => LinearMap.proj k
    let D := ev i - ev j
    have hD : D.ker ≠ ⊤ := by
      intro he
      have hz : (Pi.single i (1 : ℝ)) ∈ D.ker := by rw [he]; trivial
      simp [D, ev, LinearMap.mem_ker, hij.symm] at hz
    have he : {t : Fin m → ℝ | ¬ t i ≠ t j} = (D.ker : Set (Fin m → ℝ)) := by
      ext t
      simp [D, ev, LinearMap.mem_ker, sub_eq_zero]
    rw [ae_iff, he]
    exact Measure.addHaar_submodule volume D.ker hD
  have h : ∀ᵐ t : Fin m → ℝ, ∀ i j : Fin m, i ≠ j → t i ≠ t j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (hne i j)
  exact h.mono fun _ ht _ _ he => by_contra fun hn => ht _ _ hn he

private def upperWeight (S : Skyline k) (x₀ xcut : ℝ) := (Ioo xcut x₀).indicator S.weight

private lemma weight_integral (hcut : 0 < xcut) (ht : xcut < x₀) {A : Set ℝ}
    (hA : MeasurableSet A) (S : Skyline k) :
    (∫ s in A, upperWeight S x₀ xcut s) = S.mass (A ∩ Ioi xcut) x₀ := by
  rw [upperWeight, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, mass,
    intervalIntegral.integral_of_le (hcut.trans ht).le,
    integral_indicator (hA.inter measurableSet_Ioi), ← restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_restrict (hA.inter measurableSet_Ioi)]
  have e : Ioo xcut x₀ ∩ A = A ∩ Ioi xcut ∩ Ioo 0 x₀ := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, hcut.trans h.1.1, h.1.2⟩,
      fun h => ⟨⟨h.1.2, h.2.2⟩, h.1.1⟩⟩
  rw [e]

private def raw (S : Skyline k) (x₀ xcut : ℝ) (n : ℕ) (t : UpperTree n) :=
  S.tip x₀ / (1 - S.ratio xcut) ^ n * ∏ i, upperWeight S x₀ xcut (t i)

private lemma raw_nonneg (hS : ValidSkyline S x₀) (hc : 0 < xcut) (ht : xcut < x₀)
    (n : ℕ) (t : UpperTree n) : 0 ≤ raw S x₀ xcut n t := by
  obtain ⟨_, hp, _, hq⟩ := params hS (hc.trans ht).le
  have hq' := (params hS hc.le).2.2.2
  refine mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hq.le))
    (pow_nonneg (sub_nonneg.mpr hq'.le) _)) (Finset.prod_nonneg fun i _ => ?_)
  exact indicator_nonneg (s := Ioo xcut x₀) (f := S.weight)
    (fun s hs => weight_nonneg hS (hc.trans hs.1).le) _

private lemma raw_measure (hS : ValidSkyline S x₀) (hc : 0 < xcut) (ht : xcut < x₀)
    (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (J : Fin (n - 1) → Set ℝ) (hJ : ∀ i, MeasurableSet (J i)) :
    (volume.withDensity (fun t => ENNReal.ofReal (raw S x₀ xcut n t * a))) (univ.pi J) =
      ENNReal.ofReal (marginal S x₀ xcut n J * a) := by
  have hw : Integrable (upperWeight S x₀ xcut) := by
    rw [upperWeight, integrable_indicator_iff measurableSet_Ioo]
    exact (weight_int hS (hc.trans ht).le).1.mono_set fun _ hs => ⟨hc.trans hs.1, hs.2.le⟩
  have hi : Integrable (raw S x₀ xcut n) := by
    rw [volume_pi]
    exact (Integrable.fintype_prod (f := fun _ : Fin (n - 1) => upperWeight S x₀ xcut)
      (μ := fun _ => volume) (fun _ => hw)).const_mul _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hJ),
    ← ofReal_integral_eq_lintegral_ofReal (hi.integrableOn.mul_const a)
      (.of_forall fun t => mul_nonneg (raw_nonneg hS hc ht n t) ha), integral_mul_const,
    volume_pi, Measure.restrict_pi_pi]
  unfold raw
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (fun _ : Fin (n - 1) => upperWeight S x₀ xcut)]
  simp only [marginal, fun i => weight_integral hc ht (hJ i) S]

open MathlibExt.Probability.Statistics.SplitConformalExactCoverage in
private lemma density (hS : ValidSkyline S x₀) (hcut : 0 < xcut) (hstem : xcut < x₀)
    (hn : 1 ≤ n) : ∃ g : UpperTree n → ℝ,
    Measurable g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, ¬ ValidUpperTree x₀ xcut t → g t = 0) ∧
    upperLaw S x₀ xcut n = volume.withDensity (fun t => ENNReal.ofReal (g t)) ∧
    (∀ v, cladeLaw S x₀ xcut n v = volume.withDensity
      (fun t => ENNReal.ofReal (g t * ∏ i, factor (S.ratio xcut) (v i)))) := by
  let g := {t : UpperTree n | Function.Injective t}.indicator (raw S x₀ xcut n)
  have hag : g =ᵐ[volume] raw S x₀ xcut n := (no_ties _).mono fun _ ht => indicator_of_mem ht _
  have hrect := cut_rect hS hcut hstem hn
  have hfull := hrect (fun _ => univ) (fun _ => MeasurableSet.univ)
  rw [Set.pi_univ] at hfull
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : MeasurableSet {t : UpperTree n | Function.Injective t} := by
      unfold UpperTree
      cases n - 1 with
      | zero => simp [Function.Injective]
      | succ m => exact measurableSet_setOf_injective
    apply Measurable.indicator _ hm
    exact measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
      ((weight_meas S).indicator measurableSet_Ioo).comp (measurable_pi_apply i))
  · exact indicator_nonneg fun t _ => raw_nonneg hS hcut hstem n t
  · intro t ht
    by_cases hi : Function.Injective t
    · obtain ⟨r, hr⟩ := MetaMathlibExt.exists_perm_lt_iff_of_injective (fun i => -t i)
        (fun _ _ he => hi (neg_injective he))
      have hf : ¬ ∀ i, xcut < t i ∧ t i < x₀ := by
        intro h
        refine ht ⟨h, r.symm, fun i j hij => ?_⟩
        exact neg_lt_neg_iff.mp ((hr (r.symm i) (r.symm j)).mpr (by simpa using hij))
      obtain ⟨i, hi'⟩ := not_forall.mp hf
      have hz : upperWeight S x₀ xcut (t i) = 0 := indicator_of_notMem
        (show t i ∉ Ioo xcut x₀ from hi') _
      rw [show g t = raw S x₀ xcut n t from indicator_of_mem hi _, raw,
        Finset.prod_eq_zero (f := fun j => upperWeight S x₀ xcut (t j))
          (Finset.mem_univ i) hz, mul_zero]
    · exact indicator_of_notMem hi _
  · rw [withDensity_congr_ae (hag.mono fun t he => congrArg ENNReal.ofReal he)]
    refine rectangle_ext (by rw [hfull.1]; exact ENNReal.ofReal_ne_top) ?_
    intro J hJ
    rw [(hrect J hJ).1]
    simpa only [mul_one] using (raw_measure hS hcut hstem n zero_le_one J hJ).symm
  · intro v
    have hq := (params hS hcut.le).2.2
    have hpos : 0 ≤ ∏ i, factor (S.ratio xcut) (v i) :=
      Finset.prod_nonneg fun _ _ => factor_nonneg hq.1 hq.2 _
    refine rectangle_ext (by rw [hfull.2 v]; exact ENNReal.ofReal_ne_top) ?_
    intro J hJ
    rw [(hrect J hJ).2 v, ← raw_measure hS hcut hstem n hpos J hJ]
    exact congrArg (fun μ : Measure (UpperTree n) => μ (univ.pi J))
      (withDensity_congr_ae (hag.mono fun t he => by dsimp; rw [he]))

private lemma allocation (q : ℝ) (v : CladeSizes n) (hv : ∀ i, 1 ≤ v i) :
    n ≤ ∑ i, v i ∧ (∏ i, factor q (v i)) = (1 - q) ^ n * q ^ ((∑ i, v i) - n) := by
  have ht : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
  refine ⟨ht.ge.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i)), ?_⟩
  have hfac (i : Fin n) : factor q (v i) = (1 - q) * q ^ (v i - 1) := by
    simp [factor, Nat.one_le_iff_ne_zero.mp (hv i)]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    Finset.sum_tsub_distrib _ (fun i _ => hv i), ht, Finset.card_univ, Fintype.card_fin]

set_option linter.style.longLine false in
/--
**Clade sizes enter the higher-level phylogeny likelihood only through total richness, as a statement to prove.**
**Setting (birth–death–skyline process).** A single lineage starts at stem age $x_0$ before the
present. Time before the present is split as $0 = t_0 < t_1 < \dots < t_k < x_0$; on each interval
the speciation and extinction rates are constants $\lambda_i > 0$ and $\mu_i \ge 0$, and they may
differ arbitrarily between intervals. The process stops at the present, and extinct lineages are
pruned to give the reconstructed tree of extant species. A *higher-level phylogeny* with cut time
$x_{\mathrm{cut}} \in (0, x_0)$ keeps the reconstructed tree above $x_{\mathrm{cut}}$: the $n$
lineages alive at $x_{\mathrm{cut}}$ that have extant descendants, their resolved topology and
branching times $x_1 > \dots > x_{n-1} > x_{\mathrm{cut}}$, and, for each such lineage $i$, only the
number $n_i \ge 1$ of extant species descending from it, with $m = \sum_i n_i$ the total species
richness.

**Lemma (geometric clade sizes).** For a lineage alive at time $t \in [0, x_0]$ before the present,
let $K(t)$ be its number of extant descendants. Then there are $p_0(t), q(t) \in [0,1)$ such that
$\Pr\big(K(t) = 0\big) = p_0(t)$ and

$$\Pr\big(K(t) = k\big) = \big(1 - p_0(t)\big)\big(1 - q(t)\big)\,q(t)^{k-1}, \qquad k \ge 1,$$

that is, $K(t)$ conditioned on $K(t) \ge 1$ is geometric. For constant rates $\lambda \ne \mu$ on
$[0, t)$, with $r = \lambda - \mu$,

$$p_0(t) = \frac{\mu\,(1 - e^{-rt})}{\lambda - \mu e^{-rt}}, \qquad q(t) = \frac{\lambda\,(1 -
e^{-rt})}{\lambda - \mu e^{-rt}}.$$

**Proposition.** The probability density of a higher-level phylogeny factorizes as

$$f(\mathcal T \mid \lambda, \mu) = g\big(\text{tree above } x_{\mathrm{cut}} \mid \lambda,
\mu\big)\,\prod_{i=1}^{n} \big(1 - q(x_{\mathrm{cut}})\big)\,q(x_{\mathrm{cut}})^{n_i - 1} =
g(\cdot)\,\big(1 - q(x_{\mathrm{cut}})\big)^{n}\,q(x_{\mathrm{cut}})^{m - n},$$

where $g$, the density of the resolved part with each of the $n$ lineages surviving to the present,
vanishes unless the $n - 1$ branching times are distinct and lie in $(x_{\mathrm{cut}}, x_0)$, and
does not involve the $n_i$. Hence, for fixed tree above the cut, the likelihood depends on the clade
sizes $(n_1, \dots, n_n)$ only through $m$: it suffices to know the total number of species.

Source: T. Stadler and J. Smrckova, "Estimating shifts in diversification rates based on
higher-level phylogenies", *Biology Letters* (2016), Sections 2(a)–(b) and 3(a), Eq. (3.1) and its
total-richness form (proofs in the electronic supplementary material).
<https://doi.org/10.1098/rsbl.2016.0273> (PMC5095187)

Source: D. G. Kendall, "On some modes of population growth leading to R. A. Fisher's logarithmic
series distribution", *Biometrika* 35 (1948) 6–15. <https://doi.org/10.1093/biomet/35.1-2.6> -/
public theorem higherLevelPhylogeny_likelihood_richness {k : ℕ} (S : Skyline k)
    (x₀ xcut : ℝ) (hS : ValidSkyline S x₀) (hcut : 0 < xcut) (hstem : xcut < x₀) :
    ∃ p₀ q : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → t ≤ x₀ →
        0 ≤ p₀ t ∧ p₀ t < 1 ∧ 0 ≤ q t ∧ q t < 1 ∧
        noiseLaw {u | speciesCount (reconstructedTree S t u) = 0} =
          ENNReal.ofReal (p₀ t) ∧
        (∀ j : ℕ, 1 ≤ j →
          noiseLaw {u | speciesCount (reconstructedTree S t u) = j} =
            ENNReal.ofReal ((1 - p₀ t) * (1 - q t) * (q t) ^ (j - 1))) ∧
        (∀ j : ℕ, 1 ≤ j →
          (survivingLineageLaw S t)
              {u | speciesCount (reconstructedTree S t u) = j} =
            ENNReal.ofReal ((1 - q t) * (q t) ^ (j - 1))) ∧
        (∀ lam mu : ℝ,
          (∀ s ∈ Set.Ico 0 t, rateAt S S.birth s = lam ∧ rateAt S S.death s = mu) →
          lam ≠ mu →
          p₀ t = mu * (1 - Real.exp (-(lam - mu) * t)) /
            (lam - mu * Real.exp (-(lam - mu) * t)) ∧
          q t = lam * (1 - Real.exp (-(lam - mu) * t)) /
            (lam - mu * Real.exp (-(lam - mu) * t)))) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ (g : UpperTree n → ℝ) (f : UpperTree n → CladeSizes n → ℝ),
          Measurable g ∧ (∀ t, 0 ≤ g t) ∧
          (∀ t, ¬ ValidUpperTree x₀ xcut t → g t = 0) ∧
          upperLaw S x₀ xcut n = volume.withDensity (fun t => ENNReal.ofReal (g t)) ∧
          (∀ v, Measurable (fun t => f t v) ∧ (∀ t, 0 ≤ f t v) ∧
            cladeLaw S x₀ xcut n v =
              volume.withDensity (fun t => ENNReal.ofReal (f t v))) ∧
          (∀ (t : UpperTree n) (v : CladeSizes n), (∀ i, 1 ≤ v i) →
            n ≤ ∑ i, v i ∧
            f t v = g t * ∏ i, ((1 - q xcut) * (q xcut) ^ (v i - 1)) ∧
            f t v = g t * (1 - q xcut) ^ n * (q xcut) ^ ((∑ i, v i) - n)) ∧
          (∀ (t : UpperTree n) (v w : CladeSizes n),
            (∀ i, 1 ≤ v i) → (∀ i, 1 ≤ w i) →
            (∑ i, v i) = (∑ i, w i) → f t v = f t w)) := by
  refine ⟨S.pZero, S.ratio, ?_, ?_⟩
  · intro t ht _
    obtain ⟨hp, hp', hq, hq'⟩ := params hS ht
    obtain ⟨hz, hc, hs⟩ := count_law hS ht
    exact ⟨hp, hp', hq, hq', hz, hc, hs, constant_rates hS ht⟩
  intro n hn
  obtain ⟨g, hm, hg, he, hu, hf⟩ := density hS hcut hstem hn
  refine ⟨g, fun t v => g t * ∏ i, factor (S.ratio xcut) (v i), hm, hg, he, hu, ?_, ?_, ?_⟩
  · intro v
    refine ⟨hm.mul measurable_const, fun t => mul_nonneg (hg t) ?_, hf v⟩
    obtain ⟨_, _, hq, hq'⟩ := params hS hcut.le
    exact Finset.prod_nonneg fun i _ => factor_nonneg hq hq' (v i)
  · intro t v hv
    obtain ⟨hl, hp⟩ := allocation (S.ratio xcut) v hv
    dsimp only
    refine ⟨hl, ?_, by rw [hp, mul_assoc]⟩
    refine congrArg (g t * ·) (Finset.prod_congr rfl fun i _ => ?_)
    simp [factor, Nat.one_le_iff_ne_zero.mp (hv i)]
  · intro t v w hv hw hsum
    dsimp only
    rw [(allocation _ v hv).2, (allocation _ w hw).2, hsum]

end

end WantedExt.Biology.HigherLevelPhylogenyRichnessWanted
