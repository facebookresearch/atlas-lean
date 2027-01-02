/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum

/-!
# The law of a discounted return: no atoms, no density, or uniform

A reward is paid at every step and rewards are discounted by a factor $\gamma$. When the
rewards are independent fair coin flips with values $0$ and $1$, what does the law of the
discounted return $G = \sum_{t \ge 0} \gamma^t R_t$ look like: has it atoms, has it a
density?

* With rewards in a finite set of $k$ numbers and $0 \le \gamma$, $\gamma k < 1$, the set of
  all possible returns has Lebesgue measure zero.
* Under the same conditions the law of the return of random rewards with values in that set is
  singular to Lebesgue measure; when the rewards are measurable and the measure is a
  probability, it has no density with respect to Lebesgue measure.
* Independent rewards with values in a finite set whose distinct values are at least
  $\delta > 0$ apart and at most $D$ apart, none of them taken with probability more than
  $p < 1$, and a discount $\gamma > 0$ with $\gamma (\delta + D) < \delta$, give a return
  without atoms.
* Independent measurable digits in base $k \ge 2$, all $k$ digits equally likely, with discount
  $1/k$, give a return that is uniform on $[0, k]$.

**Reading.** Rewards are independent fair coin flips with values $0$ and $1$, so $k = 2$,
$\delta = D = 1$ and $p = 1/2$. For $0 \le \gamma < 1/2$ the law of the return is singular to
Lebesgue measure and has no density; for $0 < \gamma < 1/2$ it also has no atoms. At
$\gamma = 1/2$ the return is uniform on $[0, 2]$.

Nothing is claimed for discounts $\gamma$ with $1/k < \gamma < 1$.

## References

* R. Kershner and A. Wintner, *On symmetric Bernoulli convolutions*, American Journal of Mathematics
  57 (1935).
* P. Lévy, *Sur les séries dont les termes sont des variables éventuelles indépendantes*, Studia
  Mathematica 3 (1931).
* P. Billingsley, *Probability and Measure*, 3rd edition, Wiley, 1995.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CantorReturns

open MeasureTheory ProbabilityTheory Filter Topology MathlibExt.DiscountedSum
open scoped ENNReal

-- every element of a finite set of reals is at most the sum of the absolute values
private lemma abs_le_sum_abs {A : Finset ℝ} {x : ℝ} (hx : x ∈ A) : |x| ≤ ∑ a ∈ A, |a| :=
  Finset.single_le_sum (f := fun a => |a|) (fun a _ => abs_nonneg a) hx

-- a discounted sum of measurable bounded random terms is measurable
private lemma measurable_discountedValue {Ω : Type*} [MeasurableSpace Ω] {R : ℕ → Ω → ℝ}
    (hR : ∀ t, Measurable (R t)) {γ M : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hM : ∀ t ω, |R t ω| ≤ M) :
    Measurable fun ω => discountedValue γ fun t => R t ω := by
  refine measurable_of_tendsto_metrizable
    (f := fun n ω => truncatedValue γ (fun t => R t ω) n) (fun n => ?_) ?_
  · simp only [truncatedValue]
    exact Finset.measurable_sum _ fun t _ => (hR t).const_mul _
  · rw [tendsto_pi_nhds]
    intro ω
    exact (summable_discounted hγ0 hγ1 (fun t => hM t ω)).hasSum.tendsto_sum_nat

/-- **Returns with rewards in a finite set of $k$ numbers and a discount $0 \le \gamma$ with
$\gamma k < 1$ fill a Lebesgue null set.** Let $A$ be a finite set of $k$ real numbers and
$\gamma$ a real number with $0 \le \gamma$ and $\gamma k < 1$. Then the set of the returns
$\sum_{t \ge 0} \gamma^t a_t$ of all sequences $a_0, a_1, \ldots$ with values in $A$ has
Lebesgue measure zero. The discount $\gamma = 0$ and the empty set $A$ are allowed.

Source: in substance, for two reward values and $\gamma < 1/2$, R. Kershner and A. Wintner,
*On symmetric Bernoulli convolutions*, American Journal of Mathematics 57 (1935). Derived
here: the statement for $k$ values and $\gamma k < 1$, with its proof. -/
theorem volume_range_discountedValue (A : Finset ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ * A.card < 1) :
    MeasureTheory.volume (Set.range fun a : ℕ → A => discountedValue γ fun t => (a t : ℝ))
      = 0 := by
  classical
  rcases isEmpty_or_nonempty (ℕ → A) with hE | hN
  · rw [Set.range_eq_empty]
    exact measure_empty
  obtain ⟨a₀⟩ := hN
  have hA : A.Nonempty := ⟨(a₀ 0 : ℝ), (a₀ 0).2⟩
  have hk1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
  have hγ1 : γ < 1 := by nlinarith
  have h1γ : 0 < 1 - γ := by linarith
  set M : ℝ := ∑ a ∈ A, |a| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun a _ => abs_nonneg a
  have hcover : ∀ n : ℕ,
      MeasureTheory.volume (Set.range fun a : ℕ → A => discountedValue γ fun t => (a t : ℝ))
        ≤ ENNReal.ofReal (((A.card : ℝ) * γ) ^ n * (2 * M / (1 - γ))) := by
    intro n
    set F : Finset ℝ := Finset.univ.image
      (fun b : Fin n → A => ∑ t : Fin n, γ ^ (t : ℕ) * (b t : ℝ))
    have hsub : (Set.range fun a : ℕ → A => discountedValue γ fun t => (a t : ℝ)) ⊆
        ⋃ s ∈ F, Metric.closedBall s (M * γ ^ n / (1 - γ)) := by
      rintro _ ⟨a, rfl⟩
      refine Set.mem_biUnion (x := truncatedValue γ (fun t => (a t : ℝ)) n) ?_ ?_
      · refine Finset.mem_image.2 ⟨fun t => a t, Finset.mem_univ _, ?_⟩
        simp only [truncatedValue]
        exact (Finset.sum_range fun t => γ ^ t * (a t : ℝ)).symm
      · rw [Metric.mem_closedBall, Real.dist_eq]
        exact abs_discountedValue_sub_truncatedValue_le hγ0 hγ1
          (fun t => abs_le_sum_abs (a t).2) n
    have hr : 0 ≤ 2 * (M * γ ^ n / (1 - γ)) :=
      mul_nonneg zero_le_two (div_nonneg (mul_nonneg hM0 (pow_nonneg hγ0 n)) h1γ.le)
    calc _ ≤ MeasureTheory.volume (⋃ s ∈ F, Metric.closedBall s (M * γ ^ n / (1 - γ))) :=
          measure_mono hsub
      _ ≤ ∑ s ∈ F, MeasureTheory.volume (Metric.closedBall s (M * γ ^ n / (1 - γ))) :=
          measure_biUnion_finset_le F _
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (M * γ ^ n / (1 - γ))) := by
          simp only [Real.volume_closedBall, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A.card ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * (M * γ ^ n / (1 - γ))) := by
          gcongr
          calc F.card ≤ (Finset.univ : Finset (Fin n → A)).card := Finset.card_image_le
            _ = A.card ^ n := by
              simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_coe]
      _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          ring
  have htend : Tendsto
      (fun n : ℕ => ENNReal.ofReal (((A.card : ℝ) * γ) ^ n * (2 * M / (1 - γ))))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by linarith : (A.card : ℝ) * γ < 1)).mul_const (2 * M / (1 - γ))
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' htend hcover)

/-- **With rewards in a finite set of $k$ numbers and a discount $0 \le \gamma$ with
$\gamma k < 1$, the law of the return is singular to Lebesgue measure, and it has no density
when the rewards are measurable and the measure is a probability.** Let $A$ be a finite set of
$k$ real numbers, $\gamma$ a real number with $0 \le \gamma$ and $\gamma k < 1$, $P$ a
measure on a measurable space $\Omega$ and $R_0, R_1, \ldots$ functions on $\Omega$ with values
in $A$. Let $G = \sum_{t \ge 0} \gamma^t R_t$ and let $\nu$ be the image of $P$ under $G$;
when $G$ is not almost everywhere measurable, $\nu$ is by convention $0$ or a unit point mass.
Then:

1. $\nu$ and Lebesgue measure are mutually singular;
2. if every $R_t$ is measurable and $P$ is a probability measure, then for every function
   $f$ from the reals to $[0, \infty]$, $\nu$ differs from the measure with density $f$ with
   respect to Lebesgue measure.

Source: in substance, for independent fair coin flips and $0 < \gamma < 1/2$, R. Kershner and A.
Wintner, *On symmetric Bernoulli convolutions*, American Journal of Mathematics 57 (1935). Derived
here: the statement for $k$ values and $\gamma k < 1$, with its proof. -/
theorem map_discountedValue_singular {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℕ → Ω → ℝ) (A : Finset ℝ) (hRA : ∀ t ω, R t ω ∈ A) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ * A.card < 1) :
    P.map (fun ω => discountedValue γ fun t => R t ω) ⟂ₘ MeasureTheory.volume ∧
      ((∀ t, Measurable (R t)) → IsProbabilityMeasure P → ∀ f : ℝ → ℝ≥0∞,
        P.map (fun ω => discountedValue γ fun t => R t ω)
          ≠ MeasureTheory.volume.withDensity f) := by
  set G : Ω → ℝ := fun ω => discountedValue γ fun t => R t ω with hGdef
  have hrange : ∀ ω,
      G ω ∈ Set.range (fun a : ℕ → A => discountedValue γ fun t => (a t : ℝ)) :=
    fun ω => ⟨fun t => ⟨R t ω, hRA t ω⟩, rfl⟩
  obtain ⟨s, hsub, hsm, hs0⟩ :=
    exists_measurable_superset_of_null (volume_range_discountedValue A hγ0 hγ)
  have hsing : P.map G ⟂ₘ MeasureTheory.volume := by
    by_cases hG : AEMeasurable G P
    · refine ⟨sᶜ, hsm.compl, ?_, by rwa [compl_compl]⟩
      rw [Measure.map_apply_of_aemeasurable hG hsm.compl]
      have hempty : G ⁻¹' sᶜ = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_not]
        exact hsub (hrange ω)
      rw [hempty, measure_empty]
    · rcases eq_or_ne P 0 with hP0 | hP0
      · rw [hP0, Measure.map_zero]
        exact Measure.MutuallySingular.zero_left
      · rw [Measure.map_of_not_aemeasurable_of_ne_zero hG hP0]
        refine ⟨{Classical.ofNonempty}ᶜ, (measurableSet_singleton _).compl, ?_, ?_⟩
        · rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
          simp
        · rw [compl_compl, Real.volume_singleton]
  refine ⟨hsing, fun hR hP f hf => ?_⟩
  have hγ1 : γ < 1 := by
    rcases A.eq_empty_or_nonempty with hA | hA
    · exfalso
      rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω⟩⟩
      · have h1 := hP.measure_univ
        rw [Set.univ_eq_empty_iff.mpr hΩ, measure_empty] at h1
        exact zero_ne_one h1
      · have := hRA 0 ω
        simp [hA] at this
    · have hk1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
      nlinarith
  have hGm : Measurable G :=
    measurable_discountedValue hR hγ0 hγ1 (fun t ω => abs_le_sum_abs (hRA t ω))
  have hac : P.map G ≪ MeasureTheory.volume := hf ▸ withDensity_absolutelyContinuous _ f
  have h0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hsing
  have h1 : P.map G Set.univ = 1 := by
    rw [Measure.map_apply hGm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [h0] at h1
  simp at h1

-- the return of a bounded sequence splits off its first term
private lemma discountedValue_eq_head_add {γ M : ℝ} {c : ℕ → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hc : ∀ t, |c t| ≤ M) :
    discountedValue γ c = c 0 + γ * discountedValue γ (fun t => c (t + 1)) := by
  have hs := summable_discounted hγ0 hγ1 hc
  unfold discountedValue
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · congr 1
    funext t
    ring

-- the return of a bounded sequence that vanishes before time `t` is `γ ^ t` times the return
-- of the sequence shifted by `t`
private lemma discountedValue_eq_pow_mul {γ M : ℝ} {c : ℕ → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hc : ∀ t, |c t| ≤ M) {t : ℕ} (h0 : ∀ s < t, c s = 0) :
    discountedValue γ c = γ ^ t * discountedValue γ (fun s => c (s + t)) := by
  have hs := summable_discounted hγ0 hγ1 hc
  unfold discountedValue
  rw [← hs.sum_add_tsum_nat_add t,
    Finset.sum_eq_zero (fun s hs => by rw [h0 s (Finset.mem_range.1 hs), mul_zero]), zero_add,
    ← tsum_mul_left]
  congr 1
  funext s
  rw [pow_add]
  ring

-- separated values and `γ (δ + D) < δ`: two sequences with values in `A` and equal returns
-- are equal
private lemma eq_of_discountedValue_eq {A : Finset ℝ} {γ δ D : ℝ} (hγ0 : 0 < γ) (hδ : 0 < δ)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ |a - b|) (hD : ∀ a ∈ A, ∀ b ∈ A, |a - b| ≤ D)
    (hγδ : γ * (δ + D) < δ) {a b : ℕ → ℝ} (ha : ∀ t, a t ∈ A) (hb : ∀ t, b t ∈ A)
    (h : discountedValue γ a = discountedValue γ b) : a = b := by
  classical
  by_contra hne
  have hex : ∃ t, a t ≠ b t := by
    by_contra h'
    push Not at h'
    exact hne (funext h')
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD _ (ha 0) _ (ha 0))
  have hγ1 : γ < 1 := by nlinarith
  have h1γ : 0 < 1 - γ := by linarith
  set t := Nat.find hex with ht
  set c : ℕ → ℝ := fun s => a s - b s with hcdef
  have hc : ∀ s, |c s| ≤ D := fun s => hD _ (ha s) _ (hb s)
  have hsa := summable_discounted hγ0.le hγ1 (fun s => abs_le_sum_abs (ha s))
  have hsb := summable_discounted hγ0.le hγ1 (fun s => abs_le_sum_abs (hb s))
  have hdiff : discountedValue γ c = 0 := by
    have hcab : discountedValue γ c = discountedValue γ a - discountedValue γ b := by
      unfold discountedValue
      rw [← hsa.tsum_sub hsb]
      congr 1
      funext s
      simp only [hcdef]
      ring
    rw [hcab, h, sub_self]
  have hbefore : ∀ s < t, c s = 0 := fun s hs => by
    have h1 := Nat.find_min hex hs
    push Not at h1
    simp [hcdef, h1]
  set c' : ℕ → ℝ := fun s => c (s + t) with hc'def
  have hc' : ∀ s, |c' s| ≤ D := fun s => hc (s + t)
  rw [discountedValue_eq_pow_mul hγ0.le hγ1 hc hbefore,
    discountedValue_eq_head_add hγ0.le hγ1 hc'] at hdiff
  have hpos : γ ^ t ≠ 0 := pow_ne_zero _ hγ0.ne'
  have hzero : c' 0 + γ * discountedValue γ (fun s => c' (s + 1)) = 0 := by
    rcases mul_eq_zero.1 hdiff with h1 | h1
    · exact absurd h1 hpos
    · exact h1
  have htail : |discountedValue γ (fun s => c' (s + 1))| ≤ D / (1 - γ) := by
    have h1 := abs_discountedValue_sub_truncatedValue_le hγ0.le hγ1 (fun s => hc' (s + 1)) 0
    simpa [truncatedValue] using h1
  have hct : δ ≤ |c' 0| := by
    simp only [hc'def, hcdef, zero_add]
    exact hsep _ (ha t) _ (hb t) (Nat.find_spec hex)
  have hc0 : c' 0 = -(γ * discountedValue γ (fun s => c' (s + 1))) := by linarith
  have hle : |c' 0| ≤ γ * (D / (1 - γ)) := by
    rw [hc0, abs_neg, abs_mul, abs_of_pos hγ0]
    exact mul_le_mul_of_nonneg_left htail hγ0.le
  have hlt : γ * (D / (1 - γ)) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ h1γ]
    nlinarith
  linarith

/-- **Independent rewards with values in a finite set whose distinct values are at least
$\delta > 0$ and at most $D$ apart, none taken with probability more than $p < 1$, and a
discount $\gamma > 0$ with $\gamma (\delta + D) < \delta$, give a return without atoms.** Let
$A$ be a finite set of real numbers, $\delta > 0$ and $D$ real numbers with
$\delta \le |a - b|$ for all distinct $a, b \in A$ and $|a - b| \le D$ for all $a, b \in A$,
and $\gamma$ a real number with $0 < \gamma$ and $\gamma (\delta + D) < \delta$. Let
$R_0, R_1, \ldots$ be independent functions with values in $A$ on a measurable space $\Omega$
with a measure $P$ (independence makes $P$ a probability measure), and $p < 1$ a real number
with $P(R_t = a) \le p$ for every $t$ and every real $a$. Then the return
$G = \sum_{t \ge 0} \gamma^t R_t$ has no atom: $P(G = x) = 0$ for every real $x$, with $P$ the
outer measure when the event is not shown measurable. A set $A$ with one element is excluded by
$p < 1$, and the discount $\gamma = 0$ is excluded.

Source: a case of the theorem of P. Lévy, *Sur les séries dont les termes sont des variables
éventuelles indépendantes*, Studia Mathematica 3 (1931), that the sum of a convergent series of
independent discrete random variables has no atom when the product of the largest probabilities of
their values is $0$; for fair coin flips and $0 < \gamma < 1/2$, in substance, also in R. Kershner
and A. Wintner, *On symmetric Bernoulli convolutions*, American Journal of Mathematics 57 (1935).
Derived here: this form, with the separation of the values, with its proof. -/
theorem measure_discountedValue_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℕ → Ω → ℝ) (hind : iIndepFun R P) (A : Finset ℝ) (hRA : ∀ t ω, R t ω ∈ A)
    {γ δ D p : ℝ} (hγ0 : 0 < γ) (hδ : 0 < δ) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ |a - b|)
    (hD : ∀ a ∈ A, ∀ b ∈ A, |a - b| ≤ D) (hγδ : γ * (δ + D) < δ) (hp : p < 1)
    (hatom : ∀ t a, P (R t ⁻¹' {a}) ≤ ENNReal.ofReal p) (x : ℝ) :
    P {ω | discountedValue γ (fun t => R t ω) = x} = 0 := by
  by_cases hne : ∃ ω₀, discountedValue γ (fun t => R t ω₀) = x
  swap
  · push Not at hne
    have hempty : {ω | discountedValue γ (fun t => R t ω) = x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hne ω hω
    rw [hempty, measure_empty]
  obtain ⟨ω₀, hω₀⟩ := hne
  have hsub : ∀ n, {ω | discountedValue γ (fun t => R t ω) = x} ⊆
      ⋂ t ∈ Finset.range n, R t ⁻¹' {R t ω₀} := by
    intro n ω hω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    intro t _
    have heq := eq_of_discountedValue_eq hγ0 hδ hsep hD hγδ (fun t => hRA t ω)
      (fun t => hRA t ω₀) (hω.trans hω₀.symm)
    exact congrFun heq t
  have hbound : ∀ n, P {ω | discountedValue γ (fun t => R t ω) = x} ≤ ENNReal.ofReal p ^ n := by
    intro n
    calc P {ω | discountedValue γ (fun t => R t ω) = x}
        ≤ P (⋂ t ∈ Finset.range n, R t ⁻¹' {R t ω₀}) := measure_mono (hsub n)
      _ = ∏ t ∈ Finset.range n, P (R t ⁻¹' {R t ω₀}) :=
          hind.measure_inter_preimage_eq_mul (Finset.range n)
            (sets := fun t => {R t ω₀}) (fun _ _ => measurableSet_singleton _)
      _ ≤ ∏ _t ∈ Finset.range n, ENNReal.ofReal p :=
          Finset.prod_le_prod fun t _ => hatom t _
      _ = ENNReal.ofReal p ^ n := by rw [Finset.prod_const, Finset.card_range]
  have htend := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.2 hp)
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' htend hbound)

-- the truncated return of digits in base `k` with discount `1/k`, as a number of the grid
private lemma truncatedValue_digits {k : ℕ} (hk : 0 < k) (d : ℕ → Fin k) (n : ℕ) :
    truncatedValue (1 / k) (fun t => ((d t : ℕ) : ℝ)) n
      = k * (((∑ t : Fin n, (d t : ℕ) * k ^ (n - 1 - (t : ℕ)) : ℕ) : ℝ) / k ^ n) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold truncatedValue
  rw [Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun t => (((d t : ℕ) * k ^ (n - 1 - t) : ℕ) : ℝ)) n,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htn : t < n := Finset.mem_range.1 ht
  have h1 : (k : ℝ) ^ n = k ^ t * (k ^ (n - 1 - t) * k) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [h1, one_div_pow]
  push_cast
  field_simp

-- the numbers with `n` digits in base `k`, most significant first, that are below `j ≤ k ^ n`
-- are exactly `j`
private lemma card_digits_lt {k n j : ℕ} (hj : j ≤ k ^ n) :
    (Finset.univ.filter fun d : Fin n → Fin k =>
      ∑ t : Fin n, (d t : ℕ) * k ^ (n - 1 - (t : ℕ)) < j).card = j := by
  classical
  have hval : ∀ d : Fin n → Fin k, ∑ t : Fin n, (d t : ℕ) * k ^ (n - 1 - (t : ℕ))
      = (finFunctionFinEquiv (fun i => d (Fin.rev i)) : ℕ) := by
    intro d
    rw [finFunctionFinEquiv_apply, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  have hinj : Function.Injective
      fun d : Fin n → Fin k => (finFunctionFinEquiv (fun i => d (Fin.rev i)) : ℕ) := by
    intro d d' h
    have h' := finFunctionFinEquiv.injective (Fin.ext h)
    funext t
    simpa using congrFun h' (Fin.rev t)
  have himage : (Finset.univ.filter fun d : Fin n → Fin k =>
      ∑ t : Fin n, (d t : ℕ) * k ^ (n - 1 - (t : ℕ)) < j).image
        (fun d : Fin n → Fin k => (finFunctionFinEquiv (fun i => d (Fin.rev i)) : ℕ))
      = Finset.range j := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rwa [hval] at hd
    · intro hx
      have hxK : x < k ^ n := lt_of_lt_of_le hx hj
      refine ⟨fun t => finFunctionFinEquiv.symm ⟨x, hxK⟩ (Fin.rev t), ?_, ?_⟩
      · rw [hval]
        simpa [Fin.rev_rev] using hx
      · simp [Fin.rev_rev]
  rw [← Finset.card_image_of_injective _ hinj, himage, Finset.card_range]

/-- **Independent measurable digits in base $k \ge 2$, all $k$ digits equally likely, with discount
$1/k$ give a return uniform on $[0, k]$.** Let $k \ge 2$ be a natural number and $D_0, D_1, \ldots$
independent measurable functions with values in the digits $\{0, \dots, k - 1\}$ on a measurable
space $\Omega$ with a measure $P$, each digit equally likely: $P(D_t = j) = 1/k$ for every $t$ and
every digit $j$. Then the law of the return $G = \sum_{t \ge 0} k^{-t} D_t$ is $1/k$ times Lebesgue
measure on $[0, k]$. For $k = 2$ the digits are fair coin flips with values $0$ and $1$ and the
discount is $1/2$.

Source: for $k = 2$ the converse statement, that the binary digits of a number drawn uniformly from
$[0, 1)$ are independent fair coin flips, is in P. Billingsley, *Probability and Measure*, 3rd
edition, Wiley, 1995. Derived here: the law of the return for every $k \ge 2$, with its proof.
-/
theorem map_discountedValue_eq_uniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (hk : 2 ≤ k) (D : ℕ → Ω → Fin k) (hDm : ∀ t, Measurable (D t))
    (hind : iIndepFun D P) (hunif : ∀ t j, P (D t ⁻¹' {j}) = (k : ℝ≥0∞)⁻¹) :
    P.map (fun ω => discountedValue (1 / k) fun t => ((D t ω : ℕ) : ℝ))
      = (k : ℝ≥0∞)⁻¹ • MeasureTheory.volume.restrict (Set.Icc 0 (k : ℝ)) := by
  classical
  have hk0 : 0 < k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set γ : ℝ := 1 / k with hγdef
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ < 1 := by
    rw [hγdef, div_lt_one hkpos]
    linarith
  set d : ℕ → Ω → ℝ := fun t ω => ((D t ω : ℕ) : ℝ) with hddef
  have hd0 : ∀ t ω, 0 ≤ d t ω := fun t ω => Nat.cast_nonneg _
  have hdk : ∀ t ω, |d t ω| ≤ k - 1 := by
    intro t ω
    rw [abs_of_nonneg (hd0 t ω)]
    have h1 : (D t ω : ℕ) + 1 ≤ k := (D t ω).isLt
    have h2 : ((D t ω : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h1
    simp only [hddef]
    linarith
  set G : Ω → ℝ := fun ω => discountedValue γ fun t => d t ω with hGdef
  have hdm : ∀ t, Measurable (d t) := fun t =>
    (measurable_of_finite (fun j : Fin k => ((j : ℕ) : ℝ))).comp (hDm t)
  have hGm : Measurable G := measurable_discountedValue hdm hγ0 hγ1 hdk
  have hsum : ∀ ω, Summable fun t => γ ^ t * d t ω :=
    fun ω => summable_discounted hγ0 hγ1 (fun t => hdk t ω)
  -- the grid index of the first `n` digits
  set N : ℕ → Ω → ℕ := fun n ω => ∑ t : Fin n, (D t ω : ℕ) * k ^ (n - 1 - (t : ℕ)) with hNdef
  have htrunc : ∀ n ω, truncatedValue γ (fun t => d t ω) n = k * ((N n ω : ℝ) / k ^ n) :=
    fun n ω => truncatedValue_digits hk0 (fun t => D t ω) n
  have htail_eq : ∀ n ω, G ω - truncatedValue γ (fun t => d t ω) n
      = ∑' i, γ ^ (i + n) * d (i + n) ω := by
    intro n ω
    have h := (hsum ω).sum_add_tsum_nat_add n
    simp only [hGdef, discountedValue, truncatedValue]
    linarith
  have htail_le : ∀ n ω, G ω - truncatedValue γ (fun t => d t ω) n ≤ k * (1 / k ^ n) := by
    intro n ω
    have h := abs_discountedValue_sub_truncatedValue_le hγ0 hγ1 (fun t => hdk t ω) n
    have he : ((k : ℝ) - 1) * γ ^ n / (1 - γ) = k * (1 / k ^ n) := by
      rw [hγdef, one_div_pow]
      field_simp
    exact (le_abs_self _).trans (h.trans he.le)
  have hG0 : ∀ ω, 0 ≤ G ω :=
    fun ω => tsum_nonneg fun t => mul_nonneg (pow_nonneg hγ0 t) (hd0 t ω)
  have hGk : ∀ ω, G ω ≤ k := by
    intro ω
    simpa [truncatedValue] using htail_le 0 ω
  have hS_le : ∀ n ω, truncatedValue γ (fun t => d t ω) n ≤ G ω := by
    intro n ω
    have h1 := htail_eq n ω
    have h2 : 0 ≤ ∑' i, γ ^ (i + n) * d (i + n) ω :=
      tsum_nonneg fun i => mul_nonneg (pow_nonneg hγ0 _) (hd0 _ _)
    linarith
  -- the digit `0`
  set j₀ : Fin k := ⟨0, hk0⟩ with hj₀
  have hzero : ∀ n ω, G ω ≤ truncatedValue γ (fun t => d t ω) n → ∀ i, D (i + n) ω = j₀ := by
    intro n ω h i
    have hs : Summable fun i => γ ^ (i + n) * d (i + n) ω := (summable_nat_add_iff n).2 (hsum ω)
    have hle := hs.le_tsum i (fun j _ => mul_nonneg (pow_nonneg hγ0 _) (hd0 _ _))
    have htail := htail_eq n ω
    have hpos : 0 < γ ^ (i + n) := pow_pos (by positivity) _
    have hd : d (i + n) ω ≤ 0 := by nlinarith
    have hd' : ((D (i + n) ω : ℕ) : ℝ) = 0 := le_antisymm hd (hd0 _ _)
    exact Fin.ext (by exact_mod_cast hd')
  -- cylinders: given digits at `m` distinct times have probability `k⁻¹ ^ m`
  have hcyl : ∀ (m : ℕ) (g : ℕ → ℕ), Function.Injective g → ∀ a : Fin m → Fin k,
      P {ω | ∀ i : Fin m, D (g i) ω = a i} = (k : ℝ≥0∞)⁻¹ ^ m := by
    intro m g hg a
    have hind' : iIndepFun (fun i : Fin m => D (g i)) P :=
      hind.precomp (hg.comp Fin.val_injective)
    have hset : {ω | ∀ i : Fin m, D (g i) ω = a i}
        = ⋂ i ∈ (Finset.univ : Finset (Fin m)), (fun ω => D (g i) ω) ⁻¹' {a i} := by
      ext ω
      simp
    rw [hset, hind'.measure_inter_preimage_eq_mul Finset.univ (sets := fun i => {a i})
      (fun _ _ => measurableSet_singleton _)]
    simp [hunif]
  have hgridval : ∀ n j : ℕ, (j : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ ^ n = ENNReal.ofReal (j / k ^ n) := by
    intro n j
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hkpos.le, ENNReal.ofReal_natCast, div_eq_mul_inv, ENNReal.inv_pow]
  -- the law of the first `n` digits read as a number of the grid
  have hlaw : ∀ n j, j ≤ k ^ n → P {ω | N n ω < j} = j * (k : ℝ≥0∞)⁻¹ ^ n := by
    intro n j hj
    set T := Finset.univ.filter fun a : Fin n → Fin k =>
      ∑ t : Fin n, (a t : ℕ) * k ^ (n - 1 - (t : ℕ)) < j with hT
    set Φ : Ω → (Fin n → Fin k) := fun ω t => D t ω with hΦ
    have hΦm : Measurable Φ := Measurable.of_eval fun t => hDm t
    have hev : {ω | N n ω < j} = Φ ⁻¹' (T : Set (Fin n → Fin k)) := by
      ext ω
      simp [hT, hΦ, hNdef]
    rw [hev, ← sum_measure_preimage_singleton T
      (fun a _ => hΦm (measurableSet_singleton a))]
    have hone : ∀ a : Fin n → Fin k, P (Φ ⁻¹' {a}) = (k : ℝ≥0∞)⁻¹ ^ n := by
      intro a
      have h := hcyl n (fun t => t) (fun _ _ h => h) a
      convert h using 2
      ext ω
      simp [hΦ, funext_iff]
    simp only [hone, Finset.sum_const, nsmul_eq_mul]
    rw [hT, card_digits_lt hj]
  have hk_inv : (k : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by exact_mod_cast (by omega : 1 < k))
  -- the distribution function at the points of the grid
  have hgrid : ∀ n j, j ≤ k ^ n →
      P {ω | G ω ≤ k * ((j : ℝ) / k ^ n)} = j * (k : ℝ≥0∞)⁻¹ ^ n := by
    intro n j hj
    have hkn : (0 : ℝ) < k ^ n := by positivity
    have hlow : {ω | N n ω < j} ⊆ {ω | G ω ≤ k * ((j : ℝ) / k ^ n)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h1 := htail_le n ω
      rw [htrunc] at h1
      have h2 : ((N n ω : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hω
      have h3 : k * ((N n ω : ℝ) / k ^ n) + k * (1 / k ^ n) ≤ k * ((j : ℝ) / k ^ n) := by
        rw [← mul_add, ← add_div]
        gcongr
      linarith
    have hup : ∀ m, {ω | G ω ≤ k * ((j : ℝ) / k ^ n)}
        ⊆ {ω | N n ω < j} ∪ {ω | ∀ i : Fin m, D ((i : ℕ) + n) ω = (fun _ => j₀) i} := by
      intro m ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hlt : N n ω < j
      · exact Or.inl hlt
      · right
        have hS := hS_le n ω
        rw [htrunc] at hS
        have hNj : (j : ℝ) ≤ N n ω := by exact_mod_cast not_lt.1 hlt
        have hNj' : (N n ω : ℝ) ≤ j := by
          by_contra hcon
          push Not at hcon
          have : k * ((j : ℝ) / k ^ n) < k * ((N n ω : ℝ) / k ^ n) := by gcongr
          linarith
        have hGS : G ω ≤ truncatedValue γ (fun t => d t ω) n := by
          rw [htrunc, show (N n ω : ℝ) = j by linarith]
          exact hω
        intro i
        exact hzero n ω hGS i
    have hbound : ∀ m : ℕ, P {ω | G ω ≤ k * ((j : ℝ) / k ^ n)}
        ≤ j * (k : ℝ≥0∞)⁻¹ ^ n + (k : ℝ≥0∞)⁻¹ ^ m := by
      intro m
      calc P {ω | G ω ≤ k * ((j : ℝ) / k ^ n)}
          ≤ P ({ω | N n ω < j} ∪ {ω | ∀ i : Fin m, D ((i : ℕ) + n) ω = (fun _ => j₀) i}) :=
            measure_mono (hup m)
        _ ≤ P {ω | N n ω < j} + P {ω | ∀ i : Fin m, D ((i : ℕ) + n) ω = (fun _ => j₀) i} :=
            measure_union_le _ _
        _ = j * (k : ℝ≥0∞)⁻¹ ^ n + (k : ℝ≥0∞)⁻¹ ^ m := by
            rw [hlaw n j hj, hcyl m (fun i => i + n) (add_left_injective n)]
    have htend : Tendsto (fun m : ℕ => (j : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ ^ n + (k : ℝ≥0∞)⁻¹ ^ m)
        atTop (𝓝 ((j : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ ^ n)) := by
      simpa using tendsto_const_nhds.add (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hk_inv)
    refine le_antisymm (ge_of_tendsto' htend hbound) ?_
    rw [← hlaw n j hj]
    exact measure_mono hlow
  -- the distribution function on `[0, k]`
  have hcdf : ∀ x : ℝ, 0 ≤ x → x ≤ k → P {ω | G ω ≤ x} = ENNReal.ofReal (x / k) := by
    intro x hx0 hxk
    set y := x / k with hy
    have hy0 : 0 ≤ y := div_nonneg hx0 hkpos.le
    have hy1 : y ≤ 1 := by rw [hy, div_le_one hkpos]; exact hxk
    have hxy : x = k * y := by rw [hy]; field_simp
    have hlo : ∀ n : ℕ, ENNReal.ofReal (y - 1 / k ^ n) ≤ P {ω | G ω ≤ x} := by
      intro n
      have hkn : (0 : ℝ) < k ^ n := by positivity
      set j := ⌊y * k ^ n⌋₊ with hjdef
      have hj : j ≤ k ^ n := by
        rw [hjdef]
        exact Nat.floor_le_of_le (by push_cast; nlinarith)
      have hjle : (j : ℝ) ≤ y * k ^ n := Nat.floor_le (by positivity)
      have hjgt : y * k ^ n < j + 1 := Nat.lt_floor_add_one _
      calc ENNReal.ofReal (y - 1 / k ^ n) ≤ ENNReal.ofReal ((j : ℝ) / k ^ n) := by
            apply ENNReal.ofReal_le_ofReal
            rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hkn]
            linarith
        _ = P {ω | G ω ≤ k * ((j : ℝ) / k ^ n)} := by rw [hgrid n j hj, hgridval]
        _ ≤ P {ω | G ω ≤ x} := by
            apply measure_mono
            intro ω hω
            simp only [Set.mem_ofPred_eq] at hω ⊢
            have : k * ((j : ℝ) / k ^ n) ≤ x := by
              rw [hxy]
              gcongr
              rw [div_le_iff₀ hkn]
              exact hjle
            linarith
    have hhi : ∀ n : ℕ, P {ω | G ω ≤ x} ≤ ENNReal.ofReal (y + 1 / k ^ n) := by
      intro n
      have hkn : (0 : ℝ) < k ^ n := by positivity
      set j := ⌈y * k ^ n⌉₊ with hjdef
      have hj : j ≤ k ^ n := by
        rw [hjdef, Nat.ceil_le]
        push_cast
        nlinarith
      have hjge : y * k ^ n ≤ j := Nat.le_ceil _
      have hjlt : (j : ℝ) < y * k ^ n + 1 := Nat.ceil_lt_add_one (by positivity)
      calc P {ω | G ω ≤ x} ≤ P {ω | G ω ≤ k * ((j : ℝ) / k ^ n)} := by
            apply measure_mono
            intro ω hω
            simp only [Set.mem_ofPred_eq] at hω ⊢
            have : x ≤ k * ((j : ℝ) / k ^ n) := by
              rw [hxy]
              gcongr
              rw [le_div_iff₀ hkn]
              exact hjge
            linarith
        _ = ENNReal.ofReal ((j : ℝ) / k ^ n) := by rw [hgrid n j hj, hgridval]
        _ ≤ ENNReal.ofReal (y + 1 / k ^ n) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_le_iff₀ hkn, add_mul, one_div_mul_cancel hkn.ne']
            linarith
    have hpow : Tendsto (fun n : ℕ => 1 / (k : ℝ) ^ n) atTop (𝓝 0) := by
      simp_rw [← one_div_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1
    have hto1 : Tendsto (fun n : ℕ => ENNReal.ofReal (y - 1 / k ^ n)) atTop
        (𝓝 (ENNReal.ofReal y)) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hpow)
    have hto2 : Tendsto (fun n : ℕ => ENNReal.ofReal (y + 1 / k ^ n)) atTop
        (𝓝 (ENNReal.ofReal y)) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.add hpow)
    exact le_antisymm (ge_of_tendsto' hto2 hhi) (le_of_tendsto' hto1 hlo)
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply hGm measurableSet_Iic, smul_apply,
    Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have hpre : G ⁻¹' Set.Iic x = {ω | G ω ≤ x} := rfl
  rw [hpre]
  rcases lt_or_ge x 0 with hx | hx
  · have h1 : {ω | G ω ≤ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => by
        simp only [Set.mem_ofPred_eq] at hω
        linarith [hG0 ω]
    have h2 : Set.Iic x ∩ Set.Icc 0 (k : ℝ) = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz => by
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc] at hz
        linarith
    rw [h1, h2, measure_empty, measure_empty, mul_zero]
  rcases le_or_gt x k with hxk | hxk
  · have hI : Set.Iic x ∩ Set.Icc 0 (k : ℝ) = Set.Icc 0 x := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, h2.trans hxk⟩
    rw [hcdf x hx hxk, hI, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_div_of_pos hkpos, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  · have h1 : {ω | G ω ≤ x} = Set.univ :=
      Set.eq_univ_of_forall fun ω => by
        simp only [Set.mem_ofPred_eq]
        linarith [hGk ω]
    have hI : Set.Iic x ∩ Set.Icc 0 (k : ℝ) = Set.Icc 0 (k : ℝ) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨-, h2⟩
        exact h2
      · rintro ⟨h1, h2⟩
        exact ⟨h2.trans hxk.le, h1, h2⟩
    rw [h1, measure_univ, hI, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel (by exact_mod_cast hk0.ne')
        (ENNReal.natCast_ne_top k)]

end Cslib.Algorithms.Lean.CantorReturns
