/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Dirichlet
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.Probability.Distributions.BetaMoments
import MathlibExt.Probability.Distributions.BetaVariance

/-!
# Sums of blocks of coordinates of a Dirichlet vector

Let `θ` have the Dirichlet distribution `Dir(α)` on `Fin (n + 1) → ℝ`, with positive parameters
`α`, and let `J` be a set of coordinates. Write `a = ∑ j ∈ J, α j`, `A = ∑ j, α j` and
`x⁽ᵐ⁾ = x (x + 1) ⋯ (x + m - 1)` for the rising factorial (`ascPochhammer`). The block sum
`∑ j ∈ J, θ j` has the moments `E[(∑ j ∈ J, θ j) ^ m] = a⁽ᵐ⁾ / A⁽ᵐ⁾`. When `J` is neither empty
nor everything, these are the moments of the beta law `Beta(a, A - a)`; both laws are carried by
`[0, 1]`, so the block sum has the law `Beta(∑ j ∈ J, α j, ∑ j ∉ J, α j)`. For the flat law
`Dir(1, …, 1)` this is `Beta(|J|, n + 1 - |J|)`. The empty block sums to `0` and the full block
to `1` almost surely.

## Main results

* `withDensity_ofReal_dirichletMeasure`: weighting `Dir(α)` by its coordinate `θᵢ` gives
  `αᵢ / ∑ α` times `Dir(α + eᵢ)`.
* `lintegral_ofReal_sum_pow_dirichletMeasure`, `integral_sum_pow_dirichletMeasure`: the moments of
  a block sum.
* `map_sum_dirichletMeasure`: the law of a nonempty proper block sum is a beta law.
* `map_sum_dirichletMeasure_one`: the flat case, `Beta(|J|, n + 1 - |J|)`.
* `ae_sum_dirichletMeasure_eq_zero`, `ae_sum_dirichletMeasure_eq_one` and their `map` forms
  `map_sum_dirichletMeasure_eq_dirac_zero`, `map_sum_dirichletMeasure_eq_dirac_one`: the empty
  and the full block.

## Implementation notes

The proof is the method of moments. Weighting `Dir(α)` by `θⱼ` gives a multiple of `Dir(α + eⱼ)`
(`withDensity_prod_pow_dirichletMeasure`), so expanding `(∑ j ∈ J, θ j) ^ (m + 1)` along one factor
gives a recursion in `m` for the moments, for all positive parameters at once. Two finite
measures carried by a compact interval with the same moments are equal
(`MeasureTheory.ext_of_forall_integral_pow_eq_of_compl_Icc`).

## References

* [A. Hart and S. Martínez, *An entropy-based technique for classifying bacterial chromosomes
  according to synonymous codon usage* (§3, (7) and (9), p. 6, and proof of Theorem 2,
  pp. 6–7)][hart2015entropy]
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Polynomial
open scoped ENNReal

namespace ProbabilityTheory

variable {n : ℕ}

/-- Adding a standard basis vector keeps the Dirichlet parameters positive. -/
private lemma add_pi_single_pos {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i) (i j : Fin (n + 1)) :
    0 < (α + Pi.single i 1 : Fin (n + 1) → ℝ) j := by
  have := hα j
  rcases eq_or_ne j i with rfl | h
  · simp only [Pi.add_apply, Pi.single_eq_same]
    linarith
  · simpa [h] using this

/-- **Weighting a Dirichlet law by one coordinate.** Let
$\alpha = (\alpha_0, \dots, \alpha_n)$ have positive real entries and let $0 \le i \le n$. The
measure with density $\theta \mapsto \max(\theta_i, 0)$ with respect to the Dirichlet distribution
$\mathrm{Dir}(\alpha)$ equals
$$\frac{\alpha_i}{\sum_{j=0}^{n} \alpha_j} \, \mathrm{Dir}(\alpha + e_i),$$
where $e_i$ is the $i$-th standard basis vector of $\mathbb{R}^{n+1}$.

Source: derived here, from Dirichlet–multinomial conjugacy with a single count in category $i$. -/
theorem withDensity_ofReal_dirichletMeasure {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    (i : Fin (n + 1)) :
    (dirichletMeasure α).withDensity (fun θ ↦ ENNReal.ofReal (θ i)) =
      ENNReal.ofReal (α i / ∑ j, α j) • dirichletMeasure (α + Pi.single i 1) := by
  classical
  set k : Fin (n + 1) → ℕ := Pi.single i 1 with hk
  have hprod : ∀ θ : Fin (n + 1) → ℝ, ∏ j, ENNReal.ofReal (θ j) ^ k j = ENNReal.ofReal (θ i) :=
    fun θ ↦ by
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hk, hj]) (by simp)]
      simp [hk]
  have hparam : (fun j ↦ α j + (k j : ℝ)) = α + Pi.single i 1 := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      simp [hk]
    · simp [hk, hj]
  have h := withDensity_prod_pow_dirichletMeasure hα k
  simp only [hprod] at h
  rw [hparam] at h
  have := isProbabilityMeasure_dirichletMeasure (add_pi_single_pos hα i)
  have hmass := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) ↦ μ Set.univ) h
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
    measure_univ, smul_eq_mul, mul_one, lintegral_dirichletMeasure_apply hα i] at hmass
  rw [h, ← hmass]

/-- **Size-biased integrals against a Dirichlet law.** Let
$\alpha = (\alpha_0, \dots, \alpha_n)$ have positive real entries, let $0 \le i \le n$ and let
$f \colon \mathbb{R}^{n+1} \to [0, \infty]$ be measurable. Then
$$\int \max(\theta_i, 0) \, f(\theta) \, d\mathrm{Dir}(\alpha)(\theta) =
\frac{\alpha_i}{\sum_{j=0}^{n} \alpha_j} \int f \, d\mathrm{Dir}(\alpha + e_i),$$
where $e_i$ is the $i$-th standard basis vector of $\mathbb{R}^{n+1}$.

Source: derived here. -/
theorem lintegral_ofReal_mul_dirichletMeasure {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    (i : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, ENNReal.ofReal (θ i) * f θ ∂dirichletMeasure α =
      ENNReal.ofReal (α i / ∑ j, α j) * ∫⁻ θ, f θ ∂dirichletMeasure (α + Pi.single i 1) := by
  calc ∫⁻ θ, ENNReal.ofReal (θ i) * f θ ∂dirichletMeasure α
      = ∫⁻ θ, f θ ∂(dirichletMeasure α).withDensity (fun θ ↦ ENNReal.ofReal (θ i)) :=
        (lintegral_withDensity_eq_lintegral_mul _
          (ENNReal.measurable_ofReal.comp (measurable_pi_apply i)) hf).symm
    _ = _ := by
        rw [withDensity_ofReal_dirichletMeasure hα i, lintegral_smul_measure, smul_eq_mul]

/-- **A block sum of a Dirichlet vector lies in `[0, 1]`.** For every parameter vector
$\alpha \in \mathbb{R}^{n+1}$ and every set $J$ of coordinates, almost every $\theta$ with respect
to the Dirichlet distribution $\mathrm{Dir}(\alpha)$ satisfies
$0 \le \sum_{j \in J} \theta_j \le 1$.

Source: derived here, from `ae_dirichletMeasure`. -/
theorem ae_sum_mem_Icc_dirichletMeasure (α : Fin (n + 1) → ℝ) (J : Finset (Fin (n + 1))) :
    ∀ᵐ θ ∂dirichletMeasure α, ∑ j ∈ J, θ j ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [ae_dirichletMeasure α] with θ hθ
  refine ⟨Finset.sum_nonneg fun j _ ↦ (hθ.1 j).le, ?_⟩
  rw [← hθ.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ ↦ (hθ.1 j).le

/-- **Moments of a block sum of a Dirichlet vector,** in $[0, \infty]$. Let
$\alpha = (\alpha_0, \dots, \alpha_n)$ have positive real entries, let $J$ be a set of
coordinates and let $m$ be a natural number. Then
$$\int \max\Bigl(\sum_{j \in J} \theta_j, 0\Bigr)^m \, d\mathrm{Dir}(\alpha)(\theta) =
\frac{a^{(m)}}{A^{(m)}}, \qquad a = \sum_{j \in J} \alpha_j, \quad A = \sum_{j=0}^{n} \alpha_j,$$
where $x^{(m)} = x (x + 1) \cdots (x + m - 1)$ is the rising factorial.

Source: derived here. -/
theorem lintegral_ofReal_sum_pow_dirichletMeasure {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    (J : Finset (Fin (n + 1))) (m : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (∑ j ∈ J, θ j) ^ m ∂dirichletMeasure α =
      ENNReal.ofReal ((ascPochhammer ℝ m).eval (∑ j ∈ J, α j) /
        (ascPochhammer ℝ m).eval (∑ j, α j)) := by
  classical
  induction m generalizing α with
  | zero =>
    have := isProbabilityMeasure_dirichletMeasure hα
    simp
  | succ m ih =>
    have hA : 0 < ∑ j, α j := Finset.sum_pos (fun j _ ↦ hα j) Finset.univ_nonempty
    have hmeas : Measurable fun θ : Fin (n + 1) → ℝ ↦ ENNReal.ofReal (∑ i ∈ J, θ i) ^ m :=
      (ENNReal.measurable_ofReal.comp
        (Finset.measurable_sum J fun i _ ↦ measurable_pi_apply i)).pow_const m
    have hae : ∀ᵐ θ ∂dirichletMeasure α, ENNReal.ofReal (∑ i ∈ J, θ i) ^ (m + 1) =
        ∑ j ∈ J, ENNReal.ofReal (θ j) * ENNReal.ofReal (∑ i ∈ J, θ i) ^ m := by
      filter_upwards [ae_dirichletMeasure α] with θ hθ
      rw [pow_succ', ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hθ.1 j).le]
    have hstep : ∀ j ∈ J,
        ∫⁻ θ, ENNReal.ofReal (θ j) * ENNReal.ofReal (∑ i ∈ J, θ i) ^ m ∂dirichletMeasure α =
          ENNReal.ofReal (α j / ∑ i, α i) *
            ENNReal.ofReal ((ascPochhammer ℝ m).eval (∑ i ∈ J, α i + 1) /
              (ascPochhammer ℝ m).eval (∑ i, α i + 1)) := by
      intro j hj
      rw [lintegral_ofReal_mul_dirichletMeasure hα j hmeas, ih (add_pi_single_pos hα j)]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', hj, Finset.mem_univ,
        ↓reduceIte]
    have hnn : ∀ j ∈ J, 0 ≤ α j / ∑ i, α i := fun j _ ↦ div_nonneg (hα j).le hA.le
    rw [lintegral_congr_ae hae, lintegral_finsetSum _
        (f := fun j (θ : Fin (n + 1) → ℝ) ↦
          ENNReal.ofReal (θ j) * ENNReal.ofReal (∑ i ∈ J, θ i) ^ m)
        fun j _ ↦ (ENNReal.measurable_ofReal.comp (measurable_pi_apply j)).mul hmeas,
      Finset.sum_congr rfl hstep, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hnn,
      ← ENNReal.ofReal_mul (Finset.sum_nonneg hnn)]
    congr 1
    rw [← Finset.sum_div, ascPochhammer_succ_left]
    simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one]
    have h1 : 0 < (ascPochhammer ℝ m).eval (∑ j, α j + 1) := ascPochhammer_pos _ _ (by linarith)
    field_simp

/-- Rising factorials are nonnegative at nonnegative points. -/
private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

/-- **Moments of a block sum of a Dirichlet vector.** Let
$\alpha = (\alpha_0, \dots, \alpha_n)$ have positive real entries, let $J$ be a set of
coordinates and let $m$ be a natural number. Then a random vector $\theta$ with the Dirichlet
distribution $\mathrm{Dir}(\alpha)$ satisfies
$$\mathbb{E}\Bigl[\Bigl(\sum_{j \in J} \theta_j\Bigr)^m\Bigr] = \frac{a^{(m)}}{A^{(m)}}, \qquad
a = \sum_{j \in J} \alpha_j, \quad A = \sum_{j=0}^{n} \alpha_j,$$
where $x^{(m)} = x (x + 1) \cdots (x + m - 1)$ is the rising factorial. This includes the empty
block ($a = 0$) and the full block ($a = A$).

Source: derived here. -/
theorem integral_sum_pow_dirichletMeasure {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    (J : Finset (Fin (n + 1))) (m : ℕ) :
    ∫ θ, (∑ j ∈ J, θ j) ^ m ∂dirichletMeasure α =
      (ascPochhammer ℝ m).eval (∑ j ∈ J, α j) / (ascPochhammer ℝ m).eval (∑ j, α j) := by
  have hS : ∀ᵐ θ ∂dirichletMeasure α, 0 ≤ ∑ j ∈ J, θ j :=
    (ae_sum_mem_Icc_dirichletMeasure α J).mono fun θ h ↦ h.1
  have hmeas : Measurable fun θ : Fin (n + 1) → ℝ ↦ (∑ j ∈ J, θ j) ^ m :=
    (Finset.measurable_sum J fun j _ ↦ measurable_pi_apply j).pow_const m
  rw [integral_eq_lintegral_of_nonneg_ae (hS.mono fun θ h ↦ pow_nonneg h m)
      hmeas.aestronglyMeasurable,
    lintegral_congr_ae (hS.mono fun θ h ↦ ENNReal.ofReal_pow h m),
    lintegral_ofReal_sum_pow_dirichletMeasure hα J m, ENNReal.toReal_ofReal]
  exact div_nonneg (ascPochhammer_eval_nonneg (Finset.sum_nonneg fun j _ ↦ (hα j).le) m)
    (ascPochhammer_eval_nonneg (Finset.sum_nonneg fun j _ ↦ (hα j).le) m)

/-- The moments of the beta law in rising-factorial form. -/
private lemma integral_pow_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∫ x, x ^ m ∂betaMeasure a b =
      (ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval (a + b) := by
  have h := integral_pow_mul_one_sub_pow_betaMeasure ha hb m 0
  have h' := beta_add_nat_div_beta ha hb m 0
  simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, ascPochhammer_zero, eval_one] at h h'
  rw [h, h']

/-- **Aggregation property of the Dirichlet distribution.** Let
$\alpha = (\alpha_0, \dots, \alpha_n)$ have positive real entries and let $J$ be a set of
coordinates that is neither empty nor all of $\{0, \dots, n\}$. If $\theta$ has the Dirichlet
distribution $\mathrm{Dir}(\alpha)$, then the block sum $\sum_{j \in J} \theta_j$ has the beta law
$$\mathrm{Beta}\Bigl(\sum_{j \in J} \alpha_j, \sum_{j \notin J} \alpha_j\Bigr).$$

Source: [A. Hart and S. Martínez, *An entropy-based technique for classifying bacterial
chromosomes according to synonymous codon usage* (§3, proof of Theorem 2, (9),
p. 6)][hart2015entropy]. -/
theorem map_sum_dirichletMeasure {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    {J : Finset (Fin (n + 1))} (hJ : J.Nonempty) (hJc : Jᶜ.Nonempty) :
    (dirichletMeasure α).map (fun θ ↦ ∑ j ∈ J, θ j) =
      betaMeasure (∑ j ∈ J, α j) (∑ j ∈ Jᶜ, α j) := by
  have := isProbabilityMeasure_dirichletMeasure hα
  have ha : 0 < ∑ j ∈ J, α j := Finset.sum_pos (fun j _ ↦ hα j) hJ
  have hb : 0 < ∑ j ∈ Jᶜ, α j := Finset.sum_pos (fun j _ ↦ hα j) hJc
  have := isProbabilityMeasureBeta ha hb
  have hS : Measurable fun θ : Fin (n + 1) → ℝ ↦ ∑ j ∈ J, θ j :=
    Finset.measurable_sum J fun j _ ↦ measurable_pi_apply j
  refine ext_of_forall_integral_pow_eq_of_compl_Icc (a := 0) (b := 1) ?_ ?_ fun m ↦ ?_
  · rw [Measure.map_apply hS measurableSet_Icc.compl]
    exact ae_iff.mp (ae_sum_mem_Icc_dirichletMeasure α J)
  · refine measure_mono_null ?_ (ae_iff.mp (ae_mem_Ioo_betaMeasure _ _))
    intro x hx h
    exact hx (Set.Ioo_subset_Icc_self h)
  · rw [integral_map hS.aemeasurable (continuous_pow m).aestronglyMeasurable,
      integral_sum_pow_dirichletMeasure hα, integral_pow_betaMeasure ha hb,
      Finset.sum_add_sum_compl]

/-- **The block sum of a flat Dirichlet vector.** Let $J \subseteq \{0, \dots, n\}$ satisfy
$0 < |J| < n + 1$. If $\theta$ has the flat Dirichlet distribution
$\mathrm{Dir}(1, \dots, 1)$ on $\mathbb{R}^{n+1}$, with all $n + 1$ parameters equal to $1$, then
the block sum $\sum_{j \in J} \theta_j$ has the beta law $\mathrm{Beta}(|J|, n + 1 - |J|)$.

Source: [A. Hart and S. Martínez, *An entropy-based technique for classifying bacterial
chromosomes according to synonymous codon usage* (§3, (7) and (9), p. 6, and proof of
Theorem 2, p. 7)][hart2015entropy]. -/
theorem map_sum_dirichletMeasure_one {J : Finset (Fin (n + 1))} (hJ₀ : 0 < J.card)
    (hJ₁ : J.card < n + 1) :
    (dirichletMeasure fun _ : Fin (n + 1) ↦ (1 : ℝ)).map (fun θ ↦ ∑ j ∈ J, θ j) =
      betaMeasure (J.card : ℝ) (n + 1 - J.card : ℝ) := by
  have hJc : Jᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    omega
  rw [map_sum_dirichletMeasure (fun _ ↦ one_pos) (Finset.card_pos.mp hJ₀) hJc]
  congr 1
  · simp
  · rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub hJ₁.le]
    push_cast
    ring

/-- **The empty block of a Dirichlet vector sums to `0`.** For every parameter vector
$\alpha \in \mathbb{R}^{n+1}$ and every set $J$ of coordinates with $|J| = 0$, almost every
$\theta$ with respect to the Dirichlet distribution $\mathrm{Dir}(\alpha)$ satisfies
$\sum_{j \in J} \theta_j = 0$.

Source: derived here. -/
theorem ae_sum_dirichletMeasure_eq_zero (α : Fin (n + 1) → ℝ) {J : Finset (Fin (n + 1))}
    (hJ : J.card = 0) : ∀ᵐ θ ∂dirichletMeasure α, ∑ j ∈ J, θ j = 0 :=
  Filter.Eventually.of_forall fun θ ↦ by simp [Finset.card_eq_zero.mp hJ]

/-- **The full block of a Dirichlet vector sums to `1`.** For every parameter vector
$\alpha \in \mathbb{R}^{n+1}$ and every set $J$ of coordinates with $|J| = n + 1$, that is,
containing every coordinate, almost every $\theta$ with respect to the Dirichlet distribution
$\mathrm{Dir}(\alpha)$ satisfies $\sum_{j \in J} \theta_j = 1$.

Source: derived here, from `ae_dirichletMeasure`. -/
theorem ae_sum_dirichletMeasure_eq_one (α : Fin (n + 1) → ℝ) {J : Finset (Fin (n + 1))}
    (hJ : J.card = n + 1) : ∀ᵐ θ ∂dirichletMeasure α, ∑ j ∈ J, θ j = 1 := by
  have hJu : J = Finset.univ := Finset.eq_univ_of_card J (by rw [hJ, Fintype.card_fin])
  filter_upwards [ae_dirichletMeasure α] with θ hθ
  rw [hJu, hθ.2]

/-- **The law of the empty block sum.** Let $\alpha = (\alpha_0, \dots, \alpha_n)$ have positive
real entries and let $J$ be a set of coordinates with $|J| = 0$. If $\theta$ has the Dirichlet
distribution $\mathrm{Dir}(\alpha)$, then $\sum_{j \in J} \theta_j$ has the point mass at $0$ as
its law.

Source: derived here. -/
theorem map_sum_dirichletMeasure_eq_dirac_zero {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    {J : Finset (Fin (n + 1))} (hJ : J.card = 0) :
    (dirichletMeasure α).map (fun θ ↦ ∑ j ∈ J, θ j) = Measure.dirac 0 := by
  have := isProbabilityMeasure_dirichletMeasure hα
  rw [Measure.map_congr (ae_sum_dirichletMeasure_eq_zero α hJ), Measure.map_const, measure_univ,
    one_smul]

/-- **The law of the full block sum.** Let $\alpha = (\alpha_0, \dots, \alpha_n)$ have positive
real entries and let $J$ be a set of coordinates with $|J| = n + 1$, that is, containing
every coordinate. If $\theta$ has the Dirichlet distribution $\mathrm{Dir}(\alpha)$, then
$\sum_{j \in J} \theta_j$ has the point mass at $1$ as its law.

Source: derived here. -/
theorem map_sum_dirichletMeasure_eq_dirac_one {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    {J : Finset (Fin (n + 1))} (hJ : J.card = n + 1) :
    (dirichletMeasure α).map (fun θ ↦ ∑ j ∈ J, θ j) = Measure.dirac 1 := by
  have := isProbabilityMeasure_dirichletMeasure hα
  rw [Measure.map_congr (ae_sum_dirichletMeasure_eq_one α hJ), Measure.map_const, measure_univ,
    one_smul]

end ProbabilityTheory
