/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.MonteCarloRate
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# When the sequence ratio of a long answer with independent tokens is below the clip window

Let $Y_0, Y_1, \dots$ be independent tokens of one law on a finite alphabet. For fixed positive
token laws $\pi$ and $\pi'$ and $H \ge 1$, the sequence ratio is the geometric mean
$s_H = \exp\bigl(\frac1H \sum_{t < H} \log(\pi'(Y_t)/\pi(Y_t))\bigr)$. It is the ratio that group
sequence policy optimization clips to a window $[1 - \varepsilon, 1 + \varepsilon']$, here for token
laws that do not depend on the prefix. When the tokens are independent and identically distributed
with law $\mu$, $\varepsilon < 1$ and the mean $c = \sum_v \mu(v) \log(\pi'(v)/\pi(v))$ is below
$\log(1 - \varepsilon)$, the probability that $s_H$ reaches or exceeds the lower edge
$1 - \varepsilon$ tends to $0$ as $H$ grows.

* `measureReal_le_seqRatio_le`, `tendsto_measureReal_le_seqRatio`: for tokens independent and
  identically distributed with law $\mu$, $\varepsilon < 1$ and $c < \log(1 - \varepsilon)$,
  $P(s_H \ge 1 - \varepsilon) \le \sigma^2 / (H (\log(1 - \varepsilon) - c)^2)$ for $H \ge 1$, where
  $\sigma^2 = \sum_v \mu(v) (\log(\pi'(v)/\pi(v)) - c)^2$, so that the probability tends to $0$.
* `integral_seqRatio`: for tokens independent and identically distributed with law $\mu$ and
  positive $\pi$, $\pi'$, the mean of $s_H$ is $\bigl(\sum_v \mu(v) (\pi'(v)/\pi(v))^{1/H}\bigr)^H$.
* `integral_seqRatio_le_one`: for tokens independent and identically distributed with law $\pi$,
  positive, and a positive law $\pi'$, the mean of $s_H$ is at most $1$, and for $H \ge 2$ it equals
  $1$ if and only if $\pi' = \pi$.
* `seqRatio`: the sequence ratio $s_H$, with $s_0 = 1$ by Lean's convention $x/0 = 0$.

**Reading.** Under the same assumptions, for two tokens equally likely under $\pi$ and $\mu = \pi$,
and $\pi'$ giving them $3/4$ and $1/4$, the mean of $s_2$ is $(2 + \sqrt 3)/4$, and
$P(s_H \ge 9/10) \to 0$ (tests).

## References

* C. Zheng et al., *Group Sequence Policy Optimization*, preprint, 2025.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.GeometricSequenceRatio

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The sequence ratio of the first $H$ tokens.** For real functions $\pi$ and $\pi'$ on the
tokens, $H \in \mathbb{N}$ and a sequence of tokens $y$, the sequence ratio is
$s_H = \exp\bigl(\frac1H \sum_{t < H} \log(\pi'(y_t)/\pi(y_t))\bigr)$, the geometric mean of the
ratios $\pi'(y_t)/\pi(y_t)$ when $H \ge 1$ and $\pi$ and $\pi'$ are positive. For $H = 0$ it is $1$,
by Lean's convention $x/0 = 0$; Lean's logarithm also takes $\log 0 = 0$ and $\log x = \log |x|$.

Source: the length-normalized ratio of whole sequences of C. Zheng et al., *Group Sequence Policy
Optimization*, preprint, 2025, written here for token laws that do not depend on the prefix, and
extended to all real functions and all lengths. -/
noncomputable def seqRatio (π π' : V → ℝ) (H : ℕ) (y : ℕ → V) : ℝ :=
  Real.exp ((∑ t ∈ range H, Real.log (π' (y t) / π (y t))) / H)

-- the mean of a function of one token is its weighted sum under the common law
private theorem integral_comp_token {Y : ℕ → Ω → V} (hY : ∀ t, Measurable (Y t)) {μ : V → ℝ}
    (hμ : ∀ t v, P.real (Y t ⁻¹' {v}) = μ v) (t : ℕ) (g : V → ℝ) :
    ∫ ω, g (Y t ω) ∂P = ∑ v, μ v * g v := by
  rw [← integral_map (hY t).aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun v _ => ?_
  rw [map_measureReal_apply (hY t) (measurableSet_singleton v), hμ, smul_eq_mul]

-- the laws of the tokens are equal
omit [Fintype V] in
private theorem map_eq_map_zero [Countable V] {Y : ℕ → Ω → V} (hY : ∀ t, Measurable (Y t))
    {μ : V → ℝ} (hμ : ∀ t v, P.real (Y t ⁻¹' {v}) = μ v) (t : ℕ) : P.map (Y t) = P.map (Y 0) := by
  rw [Measure.ext_iff_singleton]
  intro v
  rw [Measure.map_apply (hY t) (measurableSet_singleton v),
    Measure.map_apply (hY 0) (measurableSet_singleton v), ← ofReal_measureReal,
    ← ofReal_measureReal, hμ, hμ]

-- the weights of the common law sum to one
private theorem sum_law_eq_one {Y : ℕ → Ω → V} (hY : ∀ t, Measurable (Y t)) {μ : V → ℝ}
    (hμ : ∀ t v, P.real (Y t ⁻¹' {v}) = μ v) : ∑ v, μ v = 1 := by
  simp only [← hμ 0]
  rw [sum_measureReal_preimage_singleton univ fun v _ => hY 0 (measurableSet_singleton v)]
  simp

-- the sequence ratio as a product of powers of the token ratios
omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private theorem seqRatio_eq_prod {π π' : V → ℝ} (hπ : ∀ v, 0 < π v) (hπ' : ∀ v, 0 < π' v)
    (H : ℕ) (y : ℕ → V) :
    seqRatio π π' H y = ∏ t : Fin H, (π' (y t) / π (y t)) ^ (1 / H : ℝ) := by
  rw [seqRatio, ← Finset.prod_range (fun t => (π' (y t) / π (y t)) ^ (1 / H : ℝ)), div_eq_mul_inv,
    sum_mul, Real.exp_sum]
  refine prod_congr rfl fun t _ => ?_
  rw [Real.rpow_def_of_pos (div_pos (hπ' _) (hπ _)), one_div]

/-- **For $H\ge1$ and i.i.d. tokens on a finite alphabet of law $\mu$ and positive $\pi$, $\pi'$,
the mean of the sequence ratio is $\bigl(\sum_v \mu(v) (\pi'(v)/\pi(v))^{1/H}\bigr)^H$. For $H=0$
the mean is $1$.** On a probability space, let the tokens $Y_0, Y_1, \dots$ be measurable,
independent and identically distributed on a finite set, with common law $\mu$:
$P(Y_t = v) = \mu(v)$ for every $t$ and $v$; and let $\pi$ and $\pi'$ be positive. For every
$H \in \mathbb{N}$, the mean of $s_H$ is $\bigl(\sum_v \mu(v) (\pi'(v)/\pi(v))^{1/H}\bigr)^H$; for
$H = 0$ both sides are $1$.

Source: derived here. -/
theorem integral_seqRatio {Y : ℕ → Ω → V} (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    {μ π π' : V → ℝ} (hμ : ∀ t v, P.real (Y t ⁻¹' {v}) = μ v) (hπ : ∀ v, 0 < π v)
    (hπ' : ∀ v, 0 < π' v) (H : ℕ) :
    ∫ ω, seqRatio π π' H (fun t => Y t ω) ∂P = (∑ v, μ v * (π' v / π v) ^ (1 / H : ℝ)) ^ H := by
  have hprod : (fun ω => seqRatio π π' H (fun t => Y t ω)) =
      fun ω => ∏ t : Fin H, (π' (Y t ω) / π (Y t ω)) ^ (1 / H : ℝ) :=
    funext fun ω => seqRatio_eq_prod hπ hπ' H _
  rw [hprod]
  have hind' : iIndepFun (fun t : Fin H => Y t) P := hind.precomp Fin.val_injective
  rw [hind'.integral_fun_prod_comp (f := fun _ v => (π' v / π v) ^ (1 / H : ℝ))
    (fun t => (hY t).aemeasurable) (fun t => (measurable_of_finite _).aestronglyMeasurable)]
  have hc : ∀ t : Fin H, ∫ ω, (π' (Y t ω) / π (Y t ω)) ^ (1 / H : ℝ) ∂P =
      ∑ v, μ v * (π' v / π v) ^ (1 / H : ℝ) :=
    fun t => integral_comp_token hY hμ t (fun v => (π' v / π v) ^ (1 / H : ℝ))
  simp only [hc]
  rw [prod_const, card_univ, Fintype.card_fin]

/-- **For i.i.d. tokens on a finite alphabet of law $\pi > 0$ and a positive law $\pi'$, the mean of
the sequence ratio is at most $1$, and for $H \ge 2$ it equals $1$ if and only if $\pi' = \pi$.** On
a probability space, let the tokens be measurable, independent and identically distributed on a
finite set with common law $\pi$, positive, and let $\pi'$ be a positive law. For every
$H \in \mathbb{N}$ the mean of $s_H$ is at most $1$, and for $H \ge 2$ it equals $1$ if and only if
$\pi' = \pi$.

Source: derived here, from Jensen's inequality for the power $x^H$. -/
theorem integral_seqRatio_le_one {Y : ℕ → Ω → V} (hY : ∀ t, Measurable (Y t))
    (hind : iIndepFun Y P) {π π' : V → ℝ} (hμ : ∀ t v, P.real (Y t ⁻¹' {v}) = π v)
    (hπ : ∀ v, 0 < π v) (hπ' : ∀ v, 0 < π' v) (hπ'1 : ∑ v, π' v = 1) (H : ℕ) :
    ∫ ω, seqRatio π π' H (fun t => Y t ω) ∂P ≤ 1 ∧
      (2 ≤ H → (∫ ω, seqRatio π π' H (fun t => Y t ω) ∂P = 1 ↔ π' = π)) := by
  rw [integral_seqRatio hY hind hμ hπ hπ' H]
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  have hH : 1 ≤ H := hH
  have hπ1 := sum_law_eq_one hY hμ
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  set z : V → ℝ := fun v => (π' v / π v) ^ (1 / H : ℝ) with hz
  have hz0 : ∀ v, 0 ≤ z v := fun v => Real.rpow_nonneg (div_pos (hπ' v) (hπ v)).le _
  -- the `H`-th power of `z v` is the ratio of the two laws
  have hzH : ∀ v, z v ^ (H : ℝ) = π' v / π v := fun v => by
    rw [hz, ← Real.rpow_mul (div_pos (hπ' v) (hπ v)).le, one_div, inv_mul_cancel₀ hHpos.ne',
      Real.rpow_one]
  have hsumH : ∑ v, π v * z v ^ (H : ℝ) = 1 := by
    simp only [hzH, mul_div_cancel₀ _ (hπ _).ne', hπ'1]
  have hle : (∑ v, π v * z v) ^ (H : ℝ) ≤ ∑ v, π v * z v ^ (H : ℝ) :=
    Real.rpow_arith_mean_le_arith_mean_rpow univ π z (fun v _ => (hπ v).le) hπ1
      (fun v _ => hz0 v) (by exact_mod_cast hH)
  rw [Real.rpow_natCast, hsumH] at hle
  refine ⟨hle, fun hH2 => ⟨fun heq => ?_, fun heq => ?_⟩⟩
  · -- equality in Jensen's inequality for the strictly convex power `x ^ H`
    have hstrict := strictConvexOn_rpow (p := (H : ℝ)) (by exact_mod_cast hH2)
    have hiff := hstrict.map_sum_eq_iff (t := univ) (w := π) (p := z) (fun v _ => hπ v) hπ1
      (fun v _ => Set.mem_Ici.2 (hz0 v))
    simp only [smul_eq_mul] at hiff
    have hall := hiff.1 (by rw [Real.rpow_natCast, heq, hsumH])
    have hm : ∑ v, π v * z v = 1 := by
      have h0 : 0 ≤ ∑ v, π v * z v := sum_nonneg fun v _ => mul_nonneg (hπ v).le (hz0 v)
      exact (pow_eq_one_iff_of_nonneg h0 (by omega)).1 heq
    funext v
    have h1 : z v = 1 := by rw [hall v (mem_univ v), hm]
    have h2 := hzH v
    rw [h1, Real.one_rpow] at h2
    have := (div_eq_one_iff_eq (hπ v).ne').1 h2.symm
    exact this
  · have : ∀ v, z v = 1 := fun v => by
      rw [hz]
      dsimp only
      rw [heq, div_self (hπ v).ne', Real.one_rpow]
    change (∑ v, π v * z v) ^ H = 1
    simp only [this, mul_one, hπ1, one_pow]

/-- **For i.i.d. tokens on a finite alphabet of law $\mu$, $\varepsilon < 1$ and
$c < \log(1 - \varepsilon)$,
$P(s_H \ge 1 - \varepsilon) \le \sigma^2 / (H (\log(1 - \varepsilon) - c)^2)$ for $H \ge 1$.** On a
probability space, let the tokens be measurable, independent and identically distributed on a finite
set with common law $\mu$, and let $\pi$ and $\pi'$ be real functions on the tokens. Let
$c = \sum_v \mu(v) \log(\pi'(v)/\pi(v))$ and
$\sigma^2 = \sum_v \mu(v) (\log(\pi'(v)/\pi(v)) - c)^2$. If $\varepsilon < 1$ and
$c < \log(1 - \varepsilon)$, then for every $H \ge 1$ the probability that $s_H \ge 1 - \varepsilon$
is at most $\sigma^2 / (H (\log(1 - \varepsilon) - c)^2)$.

Source: derived here, with its proof, from Chebyshev's bound for the mean of the first $H$ of
independent and identically distributed samples, applied to the samples $\log(\pi'(Y_t)/\pi(Y_t))$.
-/
theorem measureReal_le_seqRatio_le {Y : ℕ → Ω → V} (hY : ∀ t, Measurable (Y t))
    (hind : iIndepFun Y P) {μ π π' : V → ℝ} (hμ : ∀ t v, P.real (Y t ⁻¹' {v}) = μ v)
    {c : ℝ} (hc : c = ∑ v, μ v * Real.log (π' v / π v)) {ε : ℝ} (hε1 : ε < 1)
    (hcε : c < Real.log (1 - ε)) {H : ℕ} (hH : 1 ≤ H) :
    P.real {ω | 1 - ε ≤ seqRatio π π' H (fun t => Y t ω)} ≤
      (∑ v, μ v * (Real.log (π' v / π v) - c) ^ 2) / (H * (Real.log (1 - ε) - c) ^ 2) := by
  set f : V → ℝ := fun v => Real.log (π' v / π v) with hfdef
  set X : ℕ → Ω → ℝ := fun t ω => f (Y t ω) with hXdef
  set S : Ω → ℝ := fun ω => (∑ t ∈ range H, X t ω) / H with hSdef
  have hXm : ∀ t, Measurable (X t) := fun t => (measurable_of_finite f).comp (hY t)
  have hXind : iIndepFun X P := hind.comp (fun _ => f) (fun _ => measurable_of_finite f)
  have hXid : ∀ t, IdentDistrib (X t) (X 0) P P := fun t =>
    (IdentDistrib.mk (hY t).aemeasurable (hY 0).aemeasurable
      (map_eq_map_zero hY hμ t)).comp (measurable_of_finite f)
  have hX0 : MemLp (X 0) 2 P := MemLp.of_bound (hXm 0).aestronglyMeasurable (∑ v, |f v|)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact single_le_sum (f := fun v => |f v|) (fun _ _ => abs_nonneg _) (mem_univ (Y 0 ω)))
  have hXLp : ∀ t, MemLp (X t) 2 P := fun t => (hXid t).memLp_iff.mpr hX0
  have hSLp : MemLp S 2 P := by
    simpa only [hSdef, div_eq_inv_mul] using
      (memLp_finsetSum (range H) fun t _ => hXLp t).const_mul (H : ℝ)⁻¹
  -- the mean of the sample mean is `c`
  have hmean : ∫ ω, S ω ∂P = c := by
    rw [hSdef, integral_div, integral_finsetSum _ fun t _ => (hXLp t).integrable one_le_two]
    simp only [hXdef, integral_comp_token hY hμ, sum_const, card_range, nsmul_eq_mul]
    rw [hc]
    have : (H : ℝ) ≠ 0 := by positivity
    field_simp
    rfl
  -- the variance of the sample mean is `σ² / H`, by `MonteCarloRate`
  have hvar : variance S P = (∑ v, μ v * (Real.log (π' v / π v) - c) ^ 2) / H := by
    rw [hSdef, MathlibExt.Probability.variance_sample_mean_of_iid X hXind hXid hX0 H (by omega),
      variance_eq_integral (hXm 0).aemeasurable]
    have h0 : ∫ ω, X 0 ω ∂P = c := by rw [hXdef, integral_comp_token hY hμ, hc]
    rw [h0, hXdef, integral_comp_token hY hμ 0 (fun v => (f v - c) ^ 2)]
  have hδ : 0 < Real.log (1 - ε) - c := by linarith
  have hb := meas_ge_le_variance_div_sq hSLp hδ
  rw [hmean, hvar] at hb
  have hsub : {ω | 1 - ε ≤ seqRatio π π' H (fun t => Y t ω)} ⊆
      {ω | Real.log (1 - ε) - c ≤ |S ω - c|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have he : seqRatio π π' H (fun t => Y t ω) = Real.exp (S ω) := rfl
    rw [he, ← Real.log_le_iff_le_exp (by linarith)] at hω
    exact (sub_le_sub_right hω c).trans (le_abs_self _)
  have hnn : 0 ≤ (∑ v, μ v * (Real.log (π' v / π v) - c) ^ 2) /
      (H * (Real.log (1 - ε) - c) ^ 2) := by
    refine div_nonneg (sum_nonneg fun v _ => mul_nonneg ?_ (sq_nonneg _)) (by positivity)
    rw [← hμ 0 v]
    exact measureReal_nonneg
  refine (measureReal_mono hsub).trans (ENNReal.toReal_le_of_le_ofReal hnn (hb.trans_eq ?_))
  congr 1
  rw [div_div]

/-- **For i.i.d. tokens on a finite alphabet of law $\mu$, $\varepsilon < 1$ and
$c < \log(1 - \varepsilon)$, $P(s_H \ge 1 - \varepsilon) \to 0$ as $H \to \infty$.** On a
probability space, let the tokens be measurable, independent and identically distributed on a finite
set with common law $\mu$, and let $\pi$ and $\pi'$ be real functions on the tokens. If
$\varepsilon < 1$ and $c = \sum_v \mu(v) \log(\pi'(v)/\pi(v)) < \log(1 - \varepsilon)$, the
probability that $s_H \ge 1 - \varepsilon$ tends to $0$ as $H \to \infty$.

Source: derived here. -/
theorem tendsto_measureReal_le_seqRatio {Y : ℕ → Ω → V} (hY : ∀ t, Measurable (Y t))
    (hind : iIndepFun Y P) {μ π π' : V → ℝ} (hμ : ∀ t v, P.real (Y t ⁻¹' {v}) = μ v)
    {c : ℝ} (hc : c = ∑ v, μ v * Real.log (π' v / π v)) {ε : ℝ} (hε1 : ε < 1)
    (hcε : c < Real.log (1 - ε)) :
    Tendsto (fun H : ℕ => P.real {ω | 1 - ε ≤ seqRatio π π' H (fun t => Y t ω)}) atTop
      (𝓝 0) := by
  set C := (∑ v, μ v * (Real.log (π' v / π v) - c) ^ 2) / (Real.log (1 - ε) - c) ^ 2 with hC
  have hδ : 0 < Real.log (1 - ε) - c := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat C) (Eventually.of_forall fun H => measureReal_nonneg)
    ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  refine (measureReal_le_seqRatio_le hY hind hμ hc hε1 hcε hH).trans (le_of_eq ?_)
  have : (H : ℝ) ≠ 0 := by positivity
  rw [hC]
  field_simp

end Cslib.MachineLearning.LanguageModels.GeometricSequenceRatio
