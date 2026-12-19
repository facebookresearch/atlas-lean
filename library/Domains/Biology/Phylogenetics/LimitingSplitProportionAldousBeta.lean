/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Limiting split proportion under Aldous's beta-splitting model

This module proves `tendsto_splitProportion_aldousBeta`: if `Lₙ - 1` follows the beta-binomial
law `BetaBinomial(n - 2, β + 1, β + 1)` for every `n ≥ 2`, where `β > -1`, then `Lₙ / n`
converges in distribution to the beta law `Beta(β + 1, β + 1)`, whose density on `(0, 1)` is
`Γ(2β + 2) / Γ(β + 1)² · x^β (1 - x)^β`.

The proof writes the beta-binomial law as a beta mixture of binomial laws: the mass at `k` is
the `Beta(a, a)`-integral of the Bernstein basis polynomial `C(m, k) xᵏ (1 - x)^(m - k)`. The
expectation of a bounded continuous `f` at `Lₙ / n` is then the integral of a shifted Bernstein
approximation of `f`, which converges uniformly to `f` on `[0, 1]` by the uniform convergence of
Bernstein polynomials together with the uniform continuity of `f` on `[0, 1]`.
-/

@[expose] public section

namespace WantedExt.Biology.LimitingSplitProportionAldousBetaWanted

open MeasureTheory ProbabilityTheory Filter

section Helpers

open Finset

/-- `Γ(a + k) = a^{(k)} Γ(a)` for `a > 0`. -/
private lemma gamma_add_nat {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) = (ascPochhammer ℝ k).eval a * Real.Gamma a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : a + (k : ℝ) ≠ 0 := by
      have := Nat.cast_nonneg (α := ℝ) k
      exact (by linarith : (0 : ℝ) < a + k).ne'
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hk, ih, ascPochhammer_succ_eval]
    ring

/-- Ratio of beta normalizing constants as a ratio of rising factorials. -/
private lemma beta_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k j : ℕ) :
    beta (a + k) (b + j) / beta a b =
      (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ j).eval b /
        (ascPochhammer ℝ (k + j)).eval (a + b) := by
  have e : a + k + (b + j) = a + b + ((k + j : ℕ) : ℝ) := by push_cast; ring
  have ga := Real.Gamma_pos_of_pos ha
  have gb := Real.Gamma_pos_of_pos hb
  have gab := Real.Gamma_pos_of_pos (add_pos ha hb)
  have p1 := ascPochhammer_pos k a ha
  have p2 := ascPochhammer_pos j b hb
  have p3 := ascPochhammer_pos (k + j) (a + b) (add_pos ha hb)
  unfold beta
  rw [e, gamma_add_nat ha k, gamma_add_nat hb j, gamma_add_nat (add_pos ha hb) (k + j)]
  field_simp

private lemma betaBinomialPMF_eq_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m k : ℕ}
    (hk : k ≤ m) :
    betaBinomialPMF m a b k =
      (m.choose k : ℝ) * (beta (a + k) (b + (m - k : ℕ)) / beta a b) := by
  rw [beta_ratio ha hb, Nat.add_sub_cancel' hk, betaBinomialPMF]
  ring

private lemma betaPDFReal_nonneg_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ betaPDFReal a b x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal, h]

private lemma integral_betaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, betaPDFReal a b x = 1 := by
  have h := lintegral_betaPDF_eq_one ha hb
  simp only [betaPDF] at h
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (betaPDFReal_nonneg_aux ha hb))
    (measurable_betaPDFReal a b).aestronglyMeasurable, h, ENNReal.toReal_one]

private lemma integral_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂(betaMeasure a b) = ∫ x, betaPDFReal a b x * g x := by
  have hμ : betaMeasure a b =
      volume.withDensity (fun x => ((betaPDFReal a b x).toNNReal : ENNReal)) := rfl
  rw [hμ, integral_withDensity_eq_integral_smul (measurable_betaPDFReal a b).real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (betaPDFReal_nonneg_aux ha hb x)]

/-- The mixed moments of the beta law. -/
private lemma integral_pow_mul_pow_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k j : ℕ) :
    ∫ x, x ^ k * (1 - x) ^ j ∂(betaMeasure a b) = beta (a + k) (b + j) / beta a b := by
  have hak : 0 < a + k := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hbj : 0 < b + j := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg j)
  have hB := beta_pos ha hb
  have hB' := beta_pos hak hbj
  have hpt : ∀ x, betaPDFReal a b x * (x ^ k * (1 - x) ^ j) =
      beta (a + k) (b + j) / beta a b * betaPDFReal (a + k) (b + j) x := by
    intro x
    unfold betaPDFReal
    split_ifs with h
    · have hx1 : 0 < 1 - x := by linarith [h.2]
      rw [show a + k - 1 = (a - 1) + k by ring, show b + j - 1 = (b - 1) + j by ring,
        Real.rpow_add h.1, Real.rpow_add hx1, Real.rpow_natCast, Real.rpow_natCast]
      field_simp
    · simp
  rw [integral_betaMeasure ha hb]
  simp_rw [hpt]
  rw [integral_const_mul, integral_betaPDFReal hak hbj, mul_one]

private lemma ae_mem_Icc_betaMeasure (a b : ℝ) :
    ∀ᵐ x ∂(betaMeasure a b), x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  change betaMeasure a b (Set.Icc 0 1)ᶜ = 0
  rw [betaMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx => ?_
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact betaPDF_eq_zero_of_nonpos hx.le
  · exact betaPDF_eq_zero_of_one_le hx.le

private lemma integrable_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable g (betaMeasure a b) := by
  have := isProbabilityMeasureBeta ha hb
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C
    ((ae_mem_Icc_betaMeasure a b).mono fun x hx => hC x hx)

/-- The beta-binomial law is the beta mixture of binomial laws. -/
private lemma betaBinomialPMF_eq_integral {a : ℝ} (ha : 0 < a) {m k : ℕ} (hk : k ≤ m) :
    betaBinomialPMF m a a k =
      ∫ x, (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) ∂(betaMeasure a a) := by
  rw [betaBinomialPMF_eq_beta ha ha hk, ← integral_pow_mul_pow_betaMeasure ha ha,
    ← integral_const_mul]
  simp_rw [mul_assoc]

/-- The expectation of `h (L)` for a law supported on `1, …, m + 1`. -/
private lemma integral_comp_eq_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Ω → ℕ) (hL : Measurable L) (q : ℕ → ℝ) (m : ℕ)
    (hq : ∀ i, P.real (L ⁻¹' {i}) = if 1 ≤ i ∧ i ≤ m + 2 - 1 then q (i - 1) else 0)
    (h : ℕ → ℝ) (C : ℝ) (hC : ∀ i, ‖h i‖ ≤ C) :
    ∫ ω, h (L ω) ∂P = ∑ k ∈ range (m + 1), q k * h (k + 1) := by
  have hmeas : AEStronglyMeasurable h (P.map L) := measurable_from_nat.aestronglyMeasurable
  rw [← integral_map hL.aemeasurable hmeas,
    integral_countable (Integrable.of_bound hmeas C (Eventually.of_forall hC))]
  have hval : ∀ i, (P.map L).real {i} • h i =
      (if 1 ≤ i ∧ i ≤ m + 2 - 1 then q (i - 1) else 0) * h i := by
    intro i
    rw [map_measureReal_apply hL (measurableSet_singleton i), hq, smul_eq_mul]
  simp_rw [hval]
  rw [tsum_eq_sum (s := range (m + 2)), sum_range_succ']
  · have h0 : ¬ (1 ≤ 0 ∧ 0 ≤ m + 2 - 1) := by omega
    rw [ite_eq_right h0, zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    have hk' : 1 ≤ k + 1 ∧ k + 1 ≤ m + 2 - 1 := by
      have := mem_range.1 hk
      omega
    rw [ite_eq_left hk', Nat.add_sub_cancel]
  · intro i hi
    have hi' : ¬ (1 ≤ i ∧ i ≤ m + 2 - 1) := by
      simp only [mem_range, not_lt] at hi
      omega
    rw [ite_eq_right hi', zero_mul]

/-- A shifted Bernstein approximation converges uniformly on `[0, 1]`. -/
private lemma shifted_bernstein_approx (f : ℝ → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |∑ k ∈ range (m + 1), f (((k : ℝ) + 1) / ((m : ℝ) + 2)) *
          ((m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k)) - f x| ≤ ε := by
  set F : C(unitInterval, ℝ) := ⟨fun t => f t, hf.comp continuous_subtype_val⟩ with hF
  have h1 : ∀ᶠ m : ℕ in atTop, ‖bernsteinApproximation m F - F‖ < ε / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 (bernsteinApproximation_uniform F)).eventually
      (gt_mem_nhds (half_pos hε))
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 2) < δ := by
    have ht : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
        fun m => by simp only [Function.comp_apply]; push_cast; ring
    exact ht.eventually (gt_mem_nhds hδ)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with m hm1 hm2 hm x hx
  set b : ℕ → ℝ := fun k => (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) with hbdef
  have hb : ∀ k, 0 ≤ b k := fun k =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
      (pow_nonneg (sub_nonneg.2 hx.2) _)
  have hsum : ∑ k ∈ range (m + 1), b k = 1 := by
    have h := (add_pow x (1 - x) m).symm
    rw [add_sub_cancel, one_pow] at h
    rw [← h]
    exact sum_congr rfl fun k _ => by simp only [hbdef]; ring
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ k : ℕ, k ≤ m →
      dist (((k : ℝ) + 1) / ((m : ℝ) + 2)) ((k : ℝ) / m) < δ := by
    intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : ((k : ℝ) + 1) / ((m : ℝ) + 2) - (k : ℝ) / m =
        ((m : ℝ) - 2 * k) / m * (1 / ((m : ℝ) + 2)) := by
      field_simp
      ring
    rw [Real.dist_eq, e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) ?_) hm2
    rw [abs_div, abs_of_pos hm0, div_le_one hm0, abs_le]
    constructor <;> linarith
  have mem1 : ∀ k : ℕ, k ≤ m → ((k : ℝ) + 1) / ((m : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    refine ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have mem2 : ∀ k : ℕ, k ≤ m → (k : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    exact ⟨by positivity, (div_le_one hm0).2 hk'⟩
  have h3 : |∑ k ∈ range (m + 1), f ((k : ℝ) / m) * b k - f x| < ε / 2 := by
    have h := (ContinuousMap.norm_coe_le_norm (bernsteinApproximation m F - F) ⟨x, hx⟩).trans_lt
      hm1
    rw [ContinuousMap.sub_apply, bernsteinApproximation.apply, Real.norm_eq_abs] at h
    convert h using 3
    rw [sum_range]
    refine sum_congr rfl fun k _ => ?_
    simp [bernstein_apply, bernstein.z, hF, hbdef]
    ring
  have h4 : |∑ k ∈ range (m + 1),
      (f (((k : ℝ) + 1) / ((m : ℝ) + 2)) - f ((k : ℝ) / m)) * b k| ≤ ε / 2 := by
    calc _ ≤ ∑ k ∈ range (m + 1),
          |(f (((k : ℝ) + 1) / ((m : ℝ) + 2)) - f ((k : ℝ) / m)) * b k| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range (m + 1), ε / 2 * b k := by
          refine sum_le_sum fun k hk => ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
          rw [abs_mul, abs_of_nonneg (hb k)]
          refine mul_le_mul_of_nonneg_right ?_ (hb k)
          have := hfδ _ (mem1 k hkm) _ (mem2 k hkm) (key k hkm)
          rw [Real.dist_eq] at this
          exact this.le
      _ = ε / 2 := by rw [← mul_sum, hsum, mul_one]
  have e : ∑ k ∈ range (m + 1), f (((k : ℝ) + 1) / ((m : ℝ) + 2)) * b k - f x =
      ∑ k ∈ range (m + 1), (f (((k : ℝ) + 1) / ((m : ℝ) + 2)) - f ((k : ℝ) / m)) * b k +
        (∑ k ∈ range (m + 1), f ((k : ℝ) / m) * b k - f x) := by
    simp only [sub_mul, sum_sub_distrib]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

end Helpers

/-- **Limiting root-split proportion in Aldous's beta-splitting model.**
For every real `β > -1`, the root of an `n`-leaf tree, `n ≥ 2`, splits into
subtrees of sizes `Lₙ` and `n - Lₙ`, with `Lₙ - 1` distributed as
`BetaBinomial(n - 2, β + 1, β + 1)` (`hsplit`). Equivalently, on
`1 ≤ i ≤ n - 1`, its mass is
`Γ(β + i) Γ(β + n - i) / (aₙ(β) Γ(i) Γ(n - i))`, where `aₙ(β)` normalizes
the masses; outside this support the mass is zero.

Then `Lₙ / n` converges in distribution to the identity random variable under
`Beta(β + 1, β + 1)`. Its density on `0 < x < 1` is
`Γ(2β + 2) / Γ(β + 1)² * x^β * (1 - x)^β`.
The probability spaces and measurability of the leaf counts explicitly supply
the usual random-variable conditions; no coupling between tree sizes is required.
The split-law hypothesis applies only to `n ≥ 2`.

Sources: K. Bartoszek, "Limit distribution of the quartet balance index for
Aldous's (β ≥ 0)-model", Applicationes Mathematicae 47 (2020), 29–44,
https://doi.org/10.4064/am2385-6-2019; arXiv:1803.02136v3 (2019),
https://doi.org/10.48550/arXiv.1803.02136, Eqs. (1)–(3) and Lemma 2.1,
restating Lemma 3 of D. Aldous, "Probability distributions on cladograms" (1996).
The split-proportion limit holds for the full range `β > -1`. -/
public theorem tendsto_splitProportion_aldousBeta
    (β : ℝ) (hβ : -1 < β)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (L : (n : ℕ) → Ω n → ℕ)
    (hLmeas : ∀ n : ℕ, Measurable (L n))
    (hsplit : ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ,
      (P n).real ((L n) ⁻¹' {i}) =
        if 1 ≤ i ∧ i ≤ n - 1 then
          betaBinomialPMF (n - 2) (β + 1) (β + 1) (i - 1)
        else 0) :
    letI : IsProbabilityMeasure (betaMeasure (β + 1) (β + 1)) :=
      isProbabilityMeasureBeta (by linarith) (by linarith)
    TendstoInDistribution (fun n ω => (L n ω : ℝ) / (n : ℝ)) atTop
        (fun x : ℝ => x) P (betaMeasure (β + 1) (β + 1))
      ∧ ∀ x : ℝ, 0 < x → x < 1 →
        betaPDFReal (β + 1) (β + 1) x =
          Real.Gamma (2 * β + 2) / Real.Gamma (β + 1) ^ 2 *
            x ^ β * (1 - x) ^ β
    := by
  have ha : 0 < β + 1 := by linarith
  have : IsProbabilityMeasure (betaMeasure (β + 1) (β + 1)) := isProbabilityMeasureBeta ha ha
  refine ⟨?_, ?_⟩
  · refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n => ?_) aemeasurable_id').2 fun f => ?_
    · exact ((measurable_from_nat (f := fun i : ℕ => (i : ℝ) / n)).comp (hLmeas n)).aemeasurable
    rw [← tendsto_add_atTop_iff_nat 2]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [shifted_bernstein_approx f f.continuous (half_pos hε)] with m hm
    set g : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (m + 1),
      f (((k : ℝ) + 1) / ((m : ℝ) + 2)) * ((m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k))
      with hg
    have hgc : Continuous g := by fun_prop
    have hs := hsplit (m + 2) (by omega)
    simp only [Nat.add_sub_cancel] at hs
    have hE : ∫ ω, f ((L (m + 2) ω : ℝ) / ((m + 2 : ℕ) : ℝ)) ∂P (m + 2) =
        ∫ x, g x ∂(betaMeasure (β + 1) (β + 1)) := by
      rw [integral_comp_eq_sum (P (m + 2)) (L (m + 2)) (hLmeas _)
        (betaBinomialPMF m (β + 1) (β + 1)) m hs (fun i => f ((i : ℝ) / ((m + 2 : ℕ) : ℝ)))
        ‖f‖ (fun i => f.norm_coe_le_norm _), hg,
        integral_finsetSum _ (fun k _ => integrable_betaMeasure ha ha (by fun_prop))]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_const_mul,
        ← betaBinomialPMF_eq_integral ha (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
      push_cast
      ring
    rw [hE, Real.dist_eq, ← integral_sub (integrable_betaMeasure ha ha hgc)
      (integrable_betaMeasure ha ha f.continuous), ← Real.norm_eq_abs]
    calc _ ≤ ε / 2 * (betaMeasure (β + 1) (β + 1)).real Set.univ :=
          norm_integral_le_of_norm_le_const
            ((ae_mem_Icc_betaMeasure _ _).mono fun x hx => by
              rw [Real.norm_eq_abs]
              exact hm x hx)
      _ < ε := by rw [probReal_univ, mul_one]; linarith
  · intro x hx0 hx1
    rw [betaPDFReal, ite_eq_left ⟨hx0, hx1⟩, beta, show β + 1 - 1 = β by ring,
      show β + 1 + (β + 1) = 2 * β + 2 by ring, one_div_div]
    ring

end WantedExt.Biology.LimitingSplitProportionAldousBetaWanted
