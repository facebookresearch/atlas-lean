/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import MathlibExt.Probability.RegularVariation
public import MathlibExt.Probability.Statistics.Measurement.Scales
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Density.DistributionFunction
import MathlibExt.Probability.PairwiseIndepSLLN
import MathlibExt.Probability.RegularVariationKaramata
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative localization of an intermediate upper order statistic

Take independent observations from a law on `ℝ` that has a density and whose
upper tail is regularly varying with index `-α`, `α > 0`, and satisfies the von Mises condition.
Along an intermediate sequence `k_n` (`k_n → ∞`, `k_n / n → 0`), the `(n - k_n)`-th smallest of
the first `n` observations, divided by the quantile `U(n / k_n)`, tends to `1` in probability.

The observations are the first `n` terms of one independent sequence `Y 0, Y 1, …`, so the sample
of size `n` is indexed by `Fin n`. The density hypothesis `f = F'` is read as: the law is
absolutely continuous, and the distribution function has derivative `f` at every sufficiently
large point, which is where the von Mises condition reads `f`.

## References

* [N. Gnecco, N. Meinshausen, J. Peters and S. Engelke, *Causal discovery in heavy-tailed models*
  (arXiv:1908.05097v3, Appendix B.3, (17)–(19))][gnecco2020causal]
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open MathlibExt.Probability.Statistics.Measurement

namespace MathlibExt.Probability.RegularVariation

-- The level is eventually in (0,1). Inverting the continuous cdf gives an exact mean count.
private lemma intermediate_quantile_spec {μ : Measure ℝ} (hc : Continuous (cdf μ))
    (htail : ∀ x, cdf μ x < 1) {k : ℕ → ℕ} (hk : ∀ n ≥ 2, 1 ≤ k n ∧ k n < n)
    (hk_zero : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    let q := fun n : ℕ ↦ cdfQuantile μ (1 - 1 / ((n : ℝ) / k n))
    Tendsto q atTop atTop ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) * (1 - cdf μ (q n)) = k n := by
  let u := fun n : ℕ ↦ 1 - 1 / ((n : ℝ) / k n)
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa only [u, one_div_div, sub_zero] using hk_zero.const_sub 1
  have hmem : ∀ᶠ n in atTop, u n ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨hk₁, hk₂⟩ := hk n hn
    have hk' : (0 : ℝ) < k n := Nat.cast_pos.mpr hk₁
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlt : (k n : ℝ) / n < 1 := (div_lt_one hn').mpr (by exact_mod_cast hk₂)
    simp only [u, one_div_div]
    exact ⟨sub_pos.mpr hlt, sub_lt_self _ (div_pos hk' hn')⟩
  constructor
  · refine tendsto_atTop.2 fun x ↦ ?_
    filter_upwards [hmem, hu.eventually_const_lt (htail x)] with n hn hx
    exact (lt_of_not_ge fun h ↦ hx.not_ge ((cdfQuantile_le_iff μ hn).mp h)).le
  · filter_upwards [hmem, eventually_ge_atTop 2] with n hn hn₂
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    change (n : ℝ) * (1 - cdf μ (cdfQuantile μ (u n))) = k n
    rw [cdf_cdfQuantile_eq_of_continuous μ hc hn]
    simp only [u, one_div_div, sub_sub_cancel, mul_div_cancel₀ _ hn'.ne']

-- On [a,b] ⊆ (-∞,r], the mean-value derivative is bounded below in terms of the tail at r.
private lemma cdf_increment_of_tail_slope {μ : Measure ℝ} (hc : Continuous (cdf μ))
    {f : ℝ → ℝ} {α a b r γ : ℝ} (hα : 0 < α) (hab : a < b) (hbr : b ≤ r)
    (hγ : 0 < γ) (hlen : b - a = γ * r)
    (hs : ∀ x ≥ a, HasDerivAt (cdf μ) (f x) x ∧ α / 2 * (1 - cdf μ x) ≤ x * f x) :
    α / 2 * γ * (1 - cdf μ r) ≤ cdf μ b - cdf μ a := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (cdf μ) f hab hc.continuousOn
    (fun y hy ↦ (hs y hy.1.le).1)
  obtain ⟨hd, hbound⟩ := hs x hx.1.le
  have hfx : 0 ≤ f x := by
    rw [← hd.deriv]
    exact (monotone_cdf μ).deriv_nonneg
  have hxr := hx.2.le.trans hbr
  calc
    α / 2 * γ * (1 - cdf μ r) = γ * (α / 2 * (1 - cdf μ r)) := by ring
    _ ≤ γ * (α / 2 * (1 - cdf μ x)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (monotone_cdf μ hxr) _) (by positivity)) hγ.le
    _ ≤ γ * (x * f x) := mul_le_mul_of_nonneg_left hbound hγ.le
    _ ≤ γ * (r * f x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxr hfx) hγ.le
    _ = f x * (b - a) := by rw [hlen]; ring
    _ = cdf μ b - cdf μ a := (eq_div_iff (sub_pos.mpr hab).ne').mp he

-- The lower interval ends at q. For the upper interval, regular variation at scale two
-- keeps the tail at the common comparison point 2q large enough relative to the tail at q.
private lemma eventually_cdf_tail_brackets {μ : Measure ℝ} (hc : Continuous (cdf μ))
    {f : ℝ → ℝ} (hf : ∀ᶠ x in atTop, HasDerivAt (cdf μ) (f x) x) (htail : ∀ x, cdf μ x < 1)
    {α : ℝ} (hα : 0 < α) (hRV : IsRegularlyVarying (fun x ↦ 1 - cdf μ x) (-α))
    (hvonMises : Tendsto (fun x ↦ x * f x / (1 - cdf μ x)) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    ∃ δ > (0 : ℝ), ∀ᶠ q in atTop,
      (1 + δ) * (1 - cdf μ q) ≤ 1 - cdf μ ((1 - η) * q) ∧
      1 - cdf μ ((1 + η) * q) ≤ (1 - δ) * (1 - cdf μ q) := by
  have hs : ∀ᶠ x in atTop, HasDerivAt (cdf μ) (f x) x ∧ α / 2 * (1 - cdf μ x) ≤ x * f x := by
    filter_upwards [hf, hvonMises.eventually_const_lt (half_lt_self hα)] with x hd hx
    exact ⟨hd, (le_div_iff₀ (sub_pos.mpr (htail x))).mp hx.le⟩
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hs
  have hlarge : Tendsto (fun q : ℝ ↦ (1 - η) * q) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hη₁) tendsto_id
  let c := (2 : ℝ) ^ (-α) / 2
  have hp : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hc' : 0 < c := half_pos hp
  have hratio := (hRV.ratio_tendsto (c := 2) (by norm_num)).eventually_const_lt (half_lt_self hp)
  let δ := min (α / 2 * η) (α / 2 * (η / 2) * c)
  refine ⟨δ, lt_min (by positivity) (by positivity), ?_⟩
  filter_upwards [hlarge.eventually (eventually_ge_atTop x₀), hratio,
    eventually_gt_atTop 0] with q hq₀ hr hq
  have hleft : (1 - η) * q < q := by linarith only [mul_pos hη hq]
  have hright : q < (1 + η) * q := by linarith only [mul_pos hη hq]
  have htwo : (1 + η) * q ≤ 2 * q := mul_le_mul_of_nonneg_right (by linarith) hq.le
  have ht := sub_pos.mpr (htail q)
  have hscale : c * (1 - cdf μ q) ≤ 1 - cdf μ (2 * q) := (le_div_iff₀ ht).mp hr.le
  constructor
  · have h := cdf_increment_of_tail_slope hc hα hleft le_rfl hη (by ring)
      (fun x hx ↦ hx₀ x (hq₀.trans hx))
    have hδ : δ ≤ α / 2 * η := min_le_left _ _
    linarith only [(mul_le_mul_of_nonneg_right hδ ht.le).trans h]
  · have h := cdf_increment_of_tail_slope hc hα hright htwo (half_pos hη) (by ring)
      (fun x hx ↦ hx₀ x (hq₀.trans (hleft.le.trans hx)))
    have hδ : δ ≤ α / 2 * (η / 2) * c := min_le_right _ _
    have hgap : δ * (1 - cdf μ q) ≤ cdf μ ((1 + η) * q) - cdf μ q := by
      refine (mul_le_mul_of_nonneg_right hδ ht.le).trans (le_trans ?_ h)
      rw [mul_assoc (α / 2 * (η / 2))]
      exact mul_le_mul_of_nonneg_left hscale (by positivity)
    linarith only [hgap]

-- The index is reversed and zero-based. Counting *strict* exceedances handles ties.
private lemma orderStatistic_rev_le_iff_sum {n k : ℕ} (hkn : k < n) (x : Fin n → ℝ) (t : ℝ) :
    orderStatistic x (Fin.rev ⟨k, hkn⟩) ≤ t ↔
      (∑ i, (Set.Ioi t).indicator (1 : ℝ → ℝ) (x i)) ≤ (k : ℝ) := by
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ x i ≤ t)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hs
  simp only [orderStatistic_le_iff, Fin.val_rev, Set.indicator, Set.mem_Ioi, Pi.one_apply,
    Finset.sum_boole, Nat.cast_le]
  omega

-- Work with indicators on the space of the common law: `HasLaw` only guarantees
-- a.e. measurability of each observation on the sample space.
private lemma exceedance_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {n k : ℕ} (hkn : k < n) (t : ℝ) :
    ∃ S : Ω → ℝ, (∀ ω, orderStatistic (fun i : Fin n ↦ Y i ω) (Fin.rev ⟨k, hkn⟩) ≤ t ↔
        S ω ≤ (k : ℝ)) ∧ MemLp S 2 P ∧
      (∫ ω, S ω ∂P) = n * (1 - cdf μ t) ∧ variance S P ≤ n * (1 - cdf μ t) := by
  let g := (Set.Ioi t).indicator (1 : ℝ → ℝ)
  let X := fun i : Fin n ↦ g ∘ Y i
  have hg : Measurable g := measurable_one.indicator measurableSet_Ioi
  have hX : ∀ i ∈ Finset.univ, MemLp (X i) 2 P :=
    fun i _ ↦ (hlaw i).memLp_comp (memLp_indicator_one measurableSet_Ioi)
  have hp : μ.real (Set.Ioi t) = 1 - cdf μ t := by
    rw [cdf_eq_real, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have he (i : Fin n) : (∫ ω, X i ω ∂P) = 1 - cdf μ t := by
    change integral P (g ∘ Y i) = _
    rw [(hlaw i).integral_comp hg.aestronglyMeasurable]
    exact (integral_indicator_one measurableSet_Ioi).trans hp
  have hv (i : Fin n) : variance (X i) P ≤ 1 - cdf μ t := by
    change variance (g ∘ Y i) P ≤ _
    rw [← variance_map hg.aemeasurable (hlaw i).aemeasurable, (hlaw i).map_eq]
    exact (variance_indicator_le (μ := μ) measurableSet_Ioi).trans_eq hp
  have hi : Set.Pairwise ↑(Finset.univ : Finset (Fin n)) fun i j ↦ IndepFun (X i) (X j) P := by
    intro i _ j _ hij
    have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    exact (hindep.indepFun hij').comp hg hg
  refine ⟨∑ i, X i, ?_, memLp_finsetSum' _ hX, ?_, ?_⟩
  · intro ω
    rw [Finset.sum_apply]
    exact orderStatistic_rev_le_iff_sum hkn (fun i ↦ Y i ω) t
  · have hs : (∑ i, X i) = fun ω ↦ ∑ i, X i ω := by ext ω; rw [Finset.sum_apply]
    rw [hs, integral_finsetSum _ (fun i hi ↦ (hX i hi).integrable one_le_two)]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [IndepFun.variance_sum hX hi]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hv i)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

-- Chebyshev at distance |m-k| gives the same bound on either side of k, even for m ≫ k.
private lemma chebyshev_gap_bound {m k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hgap : δ * k ≤ |m - k|) : m / |m - k| ^ 2 ≤ (1 + δ) / (δ ^ 2 * k) := by
  have hd := (mul_pos hδ hk).trans_le hgap
  have hm : δ * m ≤ (1 + δ) * |m - k| := by
    linarith only [hgap, mul_le_mul_of_nonneg_left (le_abs_self (m - k)) hδ.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    m * (δ ^ 2 * k) = δ * m * (δ * k) := by ring
    _ ≤ (1 + δ) * |m - k| * |m - k| := mul_le_mul hm hgap (by positivity) (by positivity)
    _ = (1 + δ) * |m - k| ^ 2 := by ring

private lemma measure_orderStatistic_mismatch_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {n k : ℕ} (hkn : k < n)
    (hk : 0 < (k : ℝ)) {δ : ℝ} (hδ : 0 < δ) (t : ℝ)
    (hgap : δ * k ≤ |(n : ℝ) * (1 - cdf μ t) - k|) :
    P {ω | ¬ (orderStatistic (fun i : Fin n ↦ Y i ω) (Fin.rev ⟨k, hkn⟩) ≤ t ↔
      (n : ℝ) * (1 - cdf μ t) ≤ k)} ≤ ENNReal.ofReal ((1 + δ) / (δ ^ 2 * k)) := by
  let m := (n : ℝ) * (1 - cdf μ t)
  obtain ⟨S, hS, hmem, he, hv⟩ := exceedance_moments hindep hlaw hkn t
  have hdev := meas_ge_le_variance_div_sq hmem ((mul_pos hδ hk).trans_le hgap)
  rw [he] at hdev
  refine (measure_mono ?_).trans (hdev.trans (ENNReal.ofReal_le_ofReal
    ((div_le_div_of_nonneg_right hv (sq_nonneg _)).trans (chebyshev_gap_bound hk hδ hgap))))
  intro ω hω
  simp only [Set.mem_ofPred_eq, hS] at hω
  change |m - k| ≤ |S ω - m|
  by_cases hm : m ≤ k
  · have hs : (k : ℝ) < S ω := lt_of_not_ge fun h ↦ hω (iff_of_true h hm)
    rw [abs_of_nonpos (sub_nonpos.mpr hm)]
    exact le_trans (by linarith only [hs]) (le_abs_self (S ω - m))
  · have hs : S ω ≤ k := le_of_not_gt fun h ↦ hω (iff_of_false h.not_ge hm)
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hm))]
    exact le_trans (by linarith only [hs]) (neg_le_abs (S ω - m))

-- Outside the two mismatch events the order statistic lies between the cutoffs.
-- Subadditivity suffices, so no measurability of the target event is required.
private lemma measure_localization_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {n k : ℕ} (hkn : k < n)
    (hk : 0 < (k : ℝ)) {δ q η ε : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hηε : η < ε)
    (hm : (n : ℝ) * (1 - cdf μ q) = k)
    (hlo : (1 + δ) * (1 - cdf μ q) ≤ 1 - cdf μ ((1 - η) * q))
    (hhi : 1 - cdf μ ((1 + η) * q) ≤ (1 - δ) * (1 - cdf μ q)) :
    1 - P {ω | ∃ h : k < n,
      |orderStatistic (fun i : Fin n ↦ Y i ω) (Fin.rev ⟨k, h⟩) / q - 1| < ε} ≤
      ENNReal.ofReal ((1 + δ) / (δ ^ 2 * k)) + ENNReal.ofReal ((1 + δ) / (δ ^ 2 * k)) := by
  let lo := (1 - η) * q
  let hi := (1 + η) * q
  let m := fun t ↦ (n : ℝ) * (1 - cdf μ t)
  let Z := fun ω ↦ orderStatistic (fun i : Fin n ↦ Y i ω) (Fin.rev ⟨k, hkn⟩)
  let bad := fun t ↦ {ω | ¬ (Z ω ≤ t ↔ m t ≤ k)}
  have hl : δ * k ≤ m lo - k := by
    dsimp only [m, lo]
    rw [← hm]
    linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) n)]
  have hu : δ * k ≤ (k : ℝ) - m hi := by
    dsimp only [m, hi]
    rw [← hm]
    linarith only [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) n)]
  have hbad (t : ℝ) (h : δ * k ≤ |m t - k|) :
      P (bad t) ≤ ENNReal.ofReal ((1 + δ) / (δ ^ 2 * k)) :=
    measure_orderStatistic_mismatch_le hindep hlaw hkn hk hδ t h
  have hb := (measure_union_le (μ := P) (bad lo) (bad hi)).trans
    (add_le_add (hbad lo (hl.trans (le_abs_self _)))
      (hbad hi (hu.trans (by rw [abs_sub_comm]; exact le_abs_self _))))
  apply tsub_le_iff_right.mpr
  have hcover : (1 : ℝ≥0∞) ≤ P (bad lo ∪ bad hi) + P (bad lo ∪ bad hi)ᶜ := by
    simpa only [Set.union_compl_self, measure_univ] using
      measure_union_le (μ := P) (bad lo ∪ bad hi) (bad lo ∪ bad hi)ᶜ
  refine hcover.trans (add_le_add hb (measure_mono ?_))
  intro ω hω
  have hcut (t : ℝ) (ht : t = lo ∨ t = hi) : Z ω ≤ t ↔ m t ≤ k := by
    by_contra h
    rcases ht with rfl | rfl
    · exact hω (Or.inl h)
    · exact hω (Or.inr h)
  have hpos := mul_pos hδ hk
  have hL : lo < Z ω := lt_of_not_ge fun h ↦
    (sub_pos.mp (hpos.trans_le hl)).not_ge ((hcut lo (Or.inl rfl)).mp h)
  have hU : Z ω ≤ hi := (hcut hi (Or.inr rfl)).mpr (sub_pos.mp (hpos.trans_le hu)).le
  have hL' : 1 - η < Z ω / q := (lt_div_iff₀ hq).mpr hL
  have hU' : Z ω / q ≤ 1 + η := (div_le_iff₀ hq).mpr hU
  refine ⟨hkn, ?_⟩
  change |Z ω / q - 1| < ε
  exact abs_lt.mpr ⟨by linarith only [hL', hηε], by linarith only [hU', hηε]⟩

/-- **Relative localization of an intermediate upper order statistic.** Let $(\Omega, P)$ be a
probability space, let $\mu$ be a probability measure on $\mathbb{R}$ with cumulative distribution
function $F(x) = \mu((-\infty, x])$, and let $Y_0, Y_1, Y_2, \ldots$ be independent real random
variables on $\Omega$, each with law $\mu$. Assume that $\mu$ has a density, that is, $\mu$ is
absolutely continuous with respect to Lebesgue measure, and let $f : \mathbb{R} \to \mathbb{R}$ be a
function such that $F$ is differentiable at every sufficiently large $x$ with $F'(x) = f(x)$. Assume
that $F(x) < 1$ for every real $x$; that for a real number $\alpha > 0$ the function
$x \mapsto 1 - F(x)$ is regularly varying at infinity with index $-\alpha$, that is,
$1 - F(x) = x^{-\alpha} L(x)$ for all sufficiently large $x$, where $L : \mathbb{R} \to \mathbb{R}$
satisfies $L(x) > 0$ for all sufficiently large $x$ and $L(cx) / L(x) \to 1$ as $x \to \infty$ for
every real $c > 0$; and that the von Mises condition

$$\lim_{x \to \infty} \frac{x f(x)}{1 - F(x)} = \alpha$$

holds. For $0 < u < 1$ let $F^{\leftarrow}(u) = \inf \{y \in \mathbb{R} : F(y) \ge u\}$, and for
$t > 1$ let $U(t) = F^{\leftarrow}(1 - 1/t)$. Let $k_0, k_1, k_2, \ldots$ be natural numbers with
$1 \le k_n < n$ for every $n \ge 2$, $k_n \to \infty$ and $k_n / n \to 0$ as $n \to \infty$. For
$n \ge 2$ let $Y_{(n - k_n)}$ be the $(n - k_n)$-th smallest of $Y_0, \ldots, Y_{n - 1}$, counted
with multiplicity. Then, for every real $\varepsilon > 0$,

$$P\left(\left|\frac{Y_{(n - k_n)}}{U(n / k_n)} - 1\right| < \varepsilon\right) \to 1
\quad \text{as } n \to \infty.$$

Source: [N. Gnecco, N. Meinshausen, J. Peters and S. Engelke, *Causal discovery in heavy-tailed
models* (arXiv:1908.05097v3, Appendix B.3, (17)–(19), p. 25, with the assumptions (A1) and (9) of
Theorem 2 and the generalised inverse and the order statistics of §2.3, p. 7)][gnecco2020causal].
In Appendix B.3 (p. 25), the source states the asymptotic normality (18) of the intermediate order
statistic under the von Mises condition (9), citing de Haan and Ferreira, Theorem 2.2.1, for it,
and deduces from (18) the convergence in probability stated here. Its Theorem 2 (p. 7) assumes in
(A1) that the density $f = F'$ exists. -/
public theorem tendsto_measure_abs_orderStatistic_div_cdfQuantile_sub_one_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) (hac : μ ≪ volume)
    {f : ℝ → ℝ} (hf : ∀ᶠ x in atTop, HasDerivAt (cdf μ) (f x) x) (htail : ∀ x, cdf μ x < 1)
    {α : ℝ} (hα : 0 < α) (hRV : IsRegularlyVarying (fun x ↦ 1 - cdf μ x) (-α))
    (hvonMises : Tendsto (fun x ↦ x * f x / (1 - cdf μ x)) atTop (𝓝 α))
    {k : ℕ → ℕ} (hk : ∀ n ≥ 2, 1 ≤ k n ∧ k n < n) (hk_top : Tendsto k atTop atTop)
    (hk_zero : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P {ω | ∃ h : k n < n,
      |orderStatistic (fun i : Fin n ↦ Y i ω) (Fin.rev ⟨k n, h⟩) /
        cdfQuantile μ (1 - 1 / ((n : ℝ) / k n)) - 1| < ε}) atTop (𝓝 1) := by
  intro ε hε
  let η := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη₁ : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hc := (CDIS.measure_singleton_and_continuous_cdf hac).2
  obtain ⟨hq, hm⟩ := intermediate_quantile_spec hc htail hk hk_zero
  obtain ⟨δ, hδ, hb⟩ := eventually_cdf_tail_brackets hc hf htail hα hRV hvonMises hη hη₁
  have ht : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk_top
  have herr : Tendsto (fun n ↦ (1 + δ) / (δ ^ 2 * (k n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ht.const_mul_atTop (by positivity))
  have hsum := (ENNReal.tendsto_ofReal herr).add (ENNReal.tendsto_ofReal herr)
  rw [ENNReal.ofReal_zero, add_zero] at hsum
  refine (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun _ ↦ prob_le_one)).mp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 2, hq.eventually (eventually_gt_atTop 0), hm,
    hq.eventually hb] with n hn hq' hm' hb'
  obtain ⟨hk₁, hk₂⟩ := hk n hn
  exact measure_localization_error_le hindep hlaw hk₂ (Nat.cast_pos.mpr hk₁) hδ hq' hηε hm'
    hb'.1 hb'.2

end MathlibExt.Probability.RegularVariation
