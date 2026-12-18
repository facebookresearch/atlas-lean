/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.HoeffdingBounded

/-!
# The constant relative mutability test for recent gene acquisition

Two genes have constant relative mutability when their substitution rates keep a constant ratio
$\rho$ at all times. In the source's model, a distance correction $\mathrm{corr}$ turns an expected
Hamming distance (the expected fraction of differing sites) into the expected number of
substitutions per site. Under constant relative mutability, the distances of a gene $g$ and a
witness gene $w$ between two reference organisms predict the Hamming distance of $g$ between two
strains, and the observed Hamming distance of $g$ between the strains concentrates around this
prediction by Hoeffding's inequality. A gene acquired recently by horizontal transfer is less
diverged than predicted, so a large deviation is evidence against its vertical descent.

## Main results

* `hoeffding_crm_test`: the distance of a gene under constant relative mutability, the
  Hoeffding bound for an observed Hamming distance, the Hoeffding bound for the deviation of the
  strains' observed Hamming distance from its prediction, and the level of the test that rejects
  vertical descent when this deviation exceeds $\sqrt{\ln(2/\delta_r)/(2n)}$.

## Implementation notes

* Evolutionary time is a measurable space $T$; the path between two sequences is a measure on it,
  and the distance of a gene along the path is the integral of its rate (in the source's model,
  the expected number of substitutions per site). The correction $\mathrm{corr}$ and its inverse
  $\mathrm{corr}^{-1}$ are any real functions with
  $\mathrm{corr}^{-1}(\mathrm{corr}(h_g(S))) = h_g(S)$ at the strains' Hamming distance only: the
  Jukes–Cantor pair satisfies this whenever $h_g(S) < 3/4$, while no inverse undoes the
  Jukes–Cantor correction on all of $[0, 1]$.
* The sites are independent random variables with values in $[0, 1]$ almost surely, such as the
  indicators that two aligned sequences differ at a site. The Hoeffding bound is
  `MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le`.
* Not stated here: the plug-in test, which replaces the three Hamming distances
  $h_g(R), h_w(R), h_w(S)$ in the prediction by observed ones.

## References

* G. Sevillya, O. Adato and S. Snir, "Detecting horizontal gene transfer: a probabilistic
  approach", *BMC Genomics* 21 (Suppl 1) (2020), 106, https://doi.org/10.1186/s12864-019-6395-5.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ConstantRelativeMutability

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem hoeffding_mean {n : ℕ} {E : Fin n → Ω → ℝ} (hind : iIndepFun E μ)
    (hmeas : ∀ i, AEMeasurable (E i) μ) (hE : ∀ i, ∀ᵐ ω ∂μ, E i ω ∈ Set.Icc (0 : ℝ) 1)
    {h : ℝ} (hmean : ∀ i, μ[E i] = h) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε < |(1 / n : ℝ) * ∑ i, E i ω - h|} ≤ 2 * exp (-2 * n * ε ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, exp_zero]
    exact measureReal_le_one.trans (by norm_num)
  have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind hmeas hE hε
  have havg : (1 / n : ℝ) * ∑ i, μ[E i] = h := by
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [havg] at hH
  simp only [sub_zero, one_pow, div_one] at hH
  refine le_trans (measureReal_mono (fun ω hω => ?_)) hH
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.le

/-- **Hoeffding bounds behind the constant relative mutability test.** Let $\mathrm{corr}$ and
$\mathrm{corr}^{-1}$ be real functions; in the source's model, $\mathrm{corr}$ is a distance
correction, which maps the expected Hamming distance of two aligned sequences (the expected
fraction of differing sites) to the expected number of substitutions per site, for instance the
Jukes–Cantor correction $\mathrm{corr}(h) = -\frac34 \ln(1 - \frac43 h)$, and $\mathrm{corr}^{-1}$
is its inverse. Let $T$ be a measurable space (evolutionary time). Two genes $g$ and $w$ have
constant relative mutability with ratio $\rho$ when their rates $r_g, r_w : T \to \mathbb{R}$
satisfy $r_g(t) = \rho\, r_w(t)$ at every $t \in T$. A path between two sequences is a measure
$\nu$ on $T$, the distance of a gene $x$ along it is $\int r_x \, d\nu$, and a Hamming distance of
$x$ along $\nu$ is a real number $h_x$ with $\mathrm{corr}(h_x) = \int r_x \, d\nu$ (in the
source's model, the distance is the expected number of substitutions per site and $h_x$ the
expected Hamming distance).

Let $\nu_R$ be the path between two reference organisms $R_1, R_2$ and $\nu_S$ the path between
two strains $S_1, S_2$, and let $h_g(R), h_w(R), h_g(S), h_w(S)$ be Hamming distances of $g$ and
$w$ along them, with $\mathrm{corr}(h_w(R)) \ne 0$ and
$\mathrm{corr}^{-1}(\mathrm{corr}(h_g(S))) = h_g(S)$ (for the Jukes–Cantor correction and its
inverse $\mathrm{corr}^{-1}(d) = \frac34 (1 - e^{-4d/3})$, whenever $h_g(S) < 3/4$). Set

$$\delta_g(S) = \frac{\mathrm{corr}(h_g(R))}{\mathrm{corr}(h_w(R))}\, \mathrm{corr}(h_w(S)).$$

On a probability space, let $D_1, \dots, D_n$ be independent random variables with values in
$[0, 1]$ almost surely and mean $h_g(S)$ (for instance, under vertical descent of $g$, the
indicators that the strains' copies of $g$ differ at site $i$), and let
$\hat h_g(S) = \frac1n \sum_i D_i$ be the observed Hamming distance, with $\hat h_g(S) = 0$ when
$n = 0$. Then:

1. if $\rho \ne 0$, then for every measure $\nu$ on $T$ and every $h$ with
   $\mathrm{corr}(h) = \int r_g \, d\nu$, the distance of $w$ along $\nu$ is
   $\int r_w \, d\nu = \mathrm{corr}(h) / \rho$;
2. for independent random variables $E_1, \dots, E_n$ with values in $[0, 1]$ almost surely and
   common mean $h$, and $\hat h = \frac1n \sum_i E_i$ (with $\hat h = 0$ when $n = 0$),
   $\Pr(|h - \hat h| > \varepsilon) \le 2 e^{-2 n \varepsilon^2}$ for every $\varepsilon \ge 0$;
3. $\Pr(|\hat h_g(S) - \mathrm{corr}^{-1}(\delta_g(S))| > \varepsilon) \le 2 e^{-2 n \varepsilon^2}$
   for every $\varepsilon \ge 0$;
4. for every $\delta_r > 0$ and $n \ge 1$, the probability that
   $|\hat h_g(S) - \mathrm{corr}^{-1}(\delta_g(S))| > \sqrt{\ln(2/\delta_r)/(2n)}$ is at most
   $\delta_r$, where $\sqrt x = 0$ for $x \le 0$.

Source: G. Sevillya, O. Adato and S. Snir, "Detecting horizontal gene transfer: a probabilistic
approach", *BMC Genomics* 21 (Suppl 1) (2020), 106, Definition 1, Observation 3, Lemma 2, Theorem 1
and Corollary 3, stated there for genes evolving under a substitution model, with Theorem 1 and
Corollary 3 using the observed Hamming distances between the references and the witness's observed
distance between the strains in place of $h_g(R), h_w(R), h_w(S)$; here the rates, paths and
correction are abstract, the correction is inverted only at $h_g(S)$, the site variables are
independent with values in $[0, 1]$, $\rho \ne 0$ in item 1, $\varepsilon \ge 0$,
$\mathrm{corr}(h_w(R)) \ne 0$ and $n \ge 1$ in item 4 are explicit, and the proof is derived here.
-/
theorem hoeffding_crm_test {T : Type*} [MeasurableSpace T]
    (corr corrInv : ℝ → ℝ) (rg rw : T → ℝ) (ρ : ℝ) (hcrm : ∀ t, rg t = ρ * rw t) (νR νS : Measure T)
    (hgR hwR hgS hwS : ℝ) (hgR_eq : corr hgR = ∫ t, rg t ∂νR) (hwR_eq : corr hwR = ∫ t, rw t ∂νR)
    (hgS_eq : corr hgS = ∫ t, rg t ∂νS) (hwS_eq : corr hwS = ∫ t, rw t ∂νS)
    (hinv : corrInv (corr hgS) = hgS) (hwR_ne : corr hwR ≠ 0)
    {n : ℕ} (D : Fin n → Ω → ℝ) (hind : iIndepFun D μ) (hmeas : ∀ i, AEMeasurable (D i) μ)
    (hD : ∀ i, ∀ᵐ ω ∂μ, D i ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i, μ[D i] = hgS) :
    (ρ ≠ 0 → ∀ (ν : Measure T) (h : ℝ), corr h = ∫ t, rg t ∂ν →
      ∫ t, rw t ∂ν = corr h / ρ) ∧
    (∀ (E : Fin n → Ω → ℝ) (h ε : ℝ), iIndepFun E μ → (∀ i, AEMeasurable (E i) μ) →
      (∀ i, ∀ᵐ ω ∂μ, E i ω ∈ Set.Icc (0 : ℝ) 1) → (∀ i, μ[E i] = h) → 0 ≤ ε →
      μ.real {ω | ε < |h - (1 / n : ℝ) * ∑ i, E i ω|} ≤ 2 * exp (-2 * n * ε ^ 2)) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      μ.real {ω | ε < |(1 / n : ℝ) * ∑ i, D i ω - corrInv ((corr hgR / corr hwR * corr hwS))|} ≤
        2 * exp (-2 * n * ε ^ 2)) ∧
    (∀ δr : ℝ, 0 < δr → 0 < n →
      μ.real {ω | √(log (2 / δr) / (2 * n)) <
        |(1 / n : ℝ) * ∑ i, D i ω - corrInv ((corr hgR / corr hwR * corr hwS))|} ≤ δr) := by
  have hint : ∀ ν : Measure T, ∫ t, rg t ∂ν = ρ * ∫ t, rw t ∂ν := fun ν => by
    simp only [hcrm, integral_const_mul]
  have hpred : corrInv ((corr hgR / corr hwR * corr hwS)) = hgS := by
    have h1 : corr hgR / corr hwR * corr hwS = corr hgS := by
      rw [hgR_eq, hint, ← hwR_eq, hgS_eq, hint, ← hwS_eq]
      field_simp
    rw [h1, hinv]
  have item3 : ∀ ε : ℝ, 0 ≤ ε →
      μ.real {ω | ε < |(1 / n : ℝ) * ∑ i, D i ω - corrInv ((corr hgR / corr hwR * corr hwS))|} ≤
        2 * exp (-2 * n * ε ^ 2) := by
    intro ε hε
    rw [hpred]
    exact hoeffding_mean hind hmeas hD hmean hε
  refine ⟨fun hρ ν h hh => ?_, fun E h ε hindE hmeasE hE hmeanE hε => ?_, item3,
    fun δr hδr hn => ?_⟩
  · rw [hint] at hh
    rw [hh, mul_div_cancel_left₀ _ hρ]
  · have := hoeffding_mean hindE hmeasE hE hmeanE hε
    simpa only [abs_sub_comm] using this
  · refine (item3 (√(log (2 / δr) / (2 * n))) (Real.sqrt_nonneg _)).trans ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rcases le_or_gt δr 2 with h2 | h2
    · have hlog : 0 ≤ log (2 / δr) / (2 * n) :=
        div_nonneg (log_nonneg (by rw [le_div_iff₀ hδr]; linarith)) (by positivity)
      rw [sq_sqrt hlog]
      have : -2 * (n : ℝ) * (log (2 / δr) / (2 * n)) = -log (2 / δr) := by
        field_simp
      rw [this, exp_neg, exp_log (by positivity)]
      field_simp
      rfl
    · have hlog : log (2 / δr) / (2 * n) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (log_nonpos (by positivity)
          (by rw [div_le_one hδr]; linarith)) (by positivity)
      rw [Real.sqrt_eq_zero'.mpr hlog]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero,
        mul_one]
      linarith

end Domains.Biology.ComputationalBiology.ConstantRelativeMutability
