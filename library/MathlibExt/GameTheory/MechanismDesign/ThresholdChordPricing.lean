/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Program
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Anonymous pricing earns a quarter of the ex ante relaxation

For finitely many independent bidders whose value laws are regular and nonnegative but
otherwise arbitrary and possibly different, one common posted price earns at least a quarter
of the ex ante objective `E = exAnteObjective μ q = ∑ i, R i (q i)` at every ex ante feasible
quantile vector `q` (`q ≥ 0`, `∑ q ≤ 1`). The price is `E / 2`. Taking the supremum over
feasible `q` bounds the ex ante revenue `ExAnteRelaxation.exAnteRevenue` of the program in
`ExAnteRelaxation.Program` by four times the best such receipt.

The revenue curve comes from the law itself. `quantilePrice μ q` is the supremum of the
prices accepted with probability at least `q`, ties accepting; for a probability law on
`[0, ∞)` and `0 < q ≤ 1` it is the largest such price (`le_acceptProb_quantilePrice`), and for
`q ≤ 0` the real-supremum convention makes it `0`. `revenueCurve μ q` is
`q * quantilePrice μ q`. Regularity here means concavity of this raw curve on `(0, 1]`,
not concavity of a randomized interpolation across gaps in the support. Serving a bidder
with probability zero gives objective contribution zero. This need not agree with the
right limit of the revenue curve at zero, which can be positive for unbounded values.
No bound on acceptance at a price is assumed. The chord inequality follows from concavity.

Anonymous pricing enters through the product expression `p * (1 - ∏ i, (μ i).real (Iio p))`,
written with strict lower tails so that an atom at the price sells. It is a number computed from
the marginals; for independent values, that is under the profile law `Measure.pi μ`, it equals
the expected receipt `∫ v, anonymousReceipt p v ∂Measure.pi μ` of the common price `p`
(`expectedAnonymousRevenue_eq` in `MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice`).
The theorems here are stated for the product expression.

## Conventions

`quantilePrice μ q` is the upper end of the quantile level set. The ordinary lower quantile
`ProbabilityTheory.cdfQuantile μ (1 - q)` lies below it (`cdfQuantile_one_sub_le_quantilePrice`)
and differs at gaps in the support and at the endpoint `q = 1`, where it is `0` rather than
the bottom of the support. The chord bound is proved for an abstract price-at-quantile
function and holds for both conventions (`revenueCurve_mul_refusal_le`,
`cdfQuantile_curve_mul_refusal_le`).

## Sources

The model (single-agent price-posting revenue curves, regularity as concavity of the revenue
curve, the ex ante relaxation, anonymous pricing) follows Alaei, Hartline, Niazadeh,
Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”, *Games and Economic
Behavior* 118 (2019), §§2–4. Their main result (Thm 3.1) is the sharp constant for the ex
ante relaxation against anonymous pricing, proved by a reduction to triangular instances.
The factor-four argument here is a different, coarse threshold/chord argument, not the proof
of that theorem: offers priced at most `E / 2` are covered by the threshold, and each higher
offer forces acceptance at `E / 2` through the chord of its revenue curve from `q i` to `1`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

section FiniteAlgebra

variable {ι : Type*}

/-- Let `p > 0`, and for every `i ∈ s` let `a i ≥ 0` and `r i ≥ 0` satisfy
`a i * (p + r i) ≤ p` (which forces `a i ≤ 1`). Then `(∏ i ∈ s, a i) * (p + ∑ i ∈ s, r i) ≤ p`.
For refusal probabilities `a i` of independent bidders, everyone refuses with probability at
most `p / (p + ∑ r)`. -/
theorem prod_mul_add_sum_le (s : Finset ι) {a r : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (h : ∀ i ∈ s, a i * (p + r i) ≤ p) :
    (∏ i ∈ s, a i) * (p + ∑ i ∈ s, r i) ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hr i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have haj := ha j (Finset.mem_insert_self j s)
    have hrj := hr j (Finset.mem_insert_self j s)
    have hj' := h j (Finset.mem_insert_self j s)
    have hA0 : 0 ≤ ∏ i ∈ s, a i :=
      Finset.prod_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hR0 : 0 ≤ ∑ i ∈ s, r i :=
      Finset.sum_nonneg (fun i hi => hr i (Finset.mem_insert_of_mem hi))
    have hA1 : ∏ i ∈ s, a i ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ih' haj, mul_le_mul_of_nonneg_left hA1
      (mul_nonneg haj hrj)]

/-- Threshold step. Let `p ≥ 0`, and let `q i ≥ 0` for `i ∈ s` with `∑ i ∈ s, q i ≤ 1`. Then the
terms with `R i ≤ p * q i` sum to at most `p`: `∑ i ∈ s with R i ≤ p * q i, R i ≤ p`. The
values `R i` may have any sign. -/
theorem sum_filter_le_mul_le (s : Finset ι) {R q : ι → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq : ∑ i ∈ s, q i ≤ 1) :
    ∑ i ∈ s with R i ≤ p * q i, R i ≤ p := by
  classical
  calc ∑ i ∈ s with R i ≤ p * q i, R i
      ≤ ∑ i ∈ s with R i ≤ p * q i, p * q i :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.1 hi).2)
    _ = p * ∑ i ∈ s with R i ≤ p * q i, q i := by rw [Finset.mul_sum]
    _ ≤ p * ∑ i ∈ s, q i := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => hq0 i hi)) hp
    _ ≤ p := by nlinarith

/-- **Finite core of the threshold/chord argument.** Let `q i ≥ 0` with `∑ i, q i ≤ 1`, let
`t i ∈ [0, 1]`, let `E = ∑ i, R i > 0` and `p = E / 2`. If every `i` with `p * q i < R i`
satisfies `(1 - t i) * (p + R i) ≤ p`, then `1 - ∏ i, (1 - t i) ≥ 1 / 2`, stated as
`E / 4 ≤ p * (1 - ∏ i, (1 - t i))`. When `t i` are the acceptance probabilities of independent
bidders at the price `p`, `1 - ∏ i, (1 - t i)` is the probability of a sale and the right side
is the expected receipt. -/
theorem quarter_le_threshold_revenue [Fintype ι] {t R q : ι → ℝ}
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (hq0 : ∀ i, 0 ≤ q i) (hq : ∑ i, q i ≤ 1)
    (hE : 0 < ∑ i, R i)
    (hhigh : ∀ i, (∑ j, R j) / 2 * q i < R i →
      (1 - t i) * ((∑ j, R j) / 2 + R i) ≤ (∑ j, R j) / 2) :
    (∑ i, R i) / 4 ≤ (∑ i, R i) / 2 * (1 - ∏ i, (1 - t i)) := by
  classical
  set E := ∑ i, R i with hEdef
  set p := E / 2 with hpdef
  have hp : 0 < p := by positivity
  set H := (Finset.univ : Finset ι).filter (fun i => ¬ R i ≤ p * q i) with hH
  set L := (Finset.univ : Finset ι).filter (fun i => ¬ ¬ R i ≤ p * q i) with hL
  have hlow := sum_filter_le_mul_le (Finset.univ : Finset ι) (R := R) hp.le
    (fun i _ => hq0 i) hq
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
    (fun i => R i ≤ p * q i) R
  have hHsum : p ≤ ∑ i ∈ H, R i := by
    have hE2 : E = 2 * p := by rw [hpdef]; ring
    linarith
  have hHr : ∀ i ∈ H, 0 ≤ R i := fun i hi => by
    have := (Finset.mem_filter.1 hi).2
    nlinarith [hq0 i]
  have hHprod := prod_mul_add_sum_le H hp (a := fun i => 1 - t i)
    (fun i _ => by linarith [ht1 i]) hHr
    (fun i hi => hhigh i (lt_of_not_ge (Finset.mem_filter.1 hi).2))
  have hH0 : 0 ≤ ∏ i ∈ H, (1 - t i) := Finset.prod_nonneg (fun i _ => by linarith [ht1 i])
  have hHhalf : ∏ i ∈ H, (1 - t i) ≤ 1 / 2 := by nlinarith
  have hLle : ∏ i ∈ L, (1 - t i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by linarith [ht1 i]) (fun i _ => by linarith [ht0 i])
  have hL0 : 0 ≤ ∏ i ∈ L, (1 - t i) := Finset.prod_nonneg (fun i _ => by linarith [ht1 i])
  have hall : ∏ i, (1 - t i) ≤ 1 / 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ¬ R i ≤ p * q i)]
    change (∏ i ∈ H, (1 - t i)) * ∏ i ∈ L, (1 - t i) ≤ 1 / 2
    nlinarith
  have h4 : E / 4 = p * (1 / 2) := by rw [hpdef]; ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

end FiniteAlgebra

section Chord

/-- Abstract chord bound. Let `P` be a price-at-quantile function whose revenue curve
`q ↦ q * P q` is concave on `(0, 1]` with `P 1 ≥ 0`. Let `0 < q ≤ t ≤ 1` and `p ≥ 0`, and
suppose the price of every quantile `s ∈ (t, 1]` is at most `p`. Then
`q * P q * (1 - t) ≤ (1 - q) * p * t`. -/
theorem chord_refusal_le {P : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioc (0 : ℝ) 1) (fun q => q * P q))
    (hP1 : 0 ≤ P 1) {q p t : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hp : 0 ≤ p) (hqt : q ≤ t)
    (ht1 : t ≤ 1) (hPs : ∀ s, t < s → s ≤ 1 → P s ≤ p) :
    q * P q * (1 - t) ≤ (1 - q) * p * t := by
  rcases eq_or_lt_of_le ht1 with ht | ht
  · rw [ht, sub_self, mul_zero, mul_one]
    exact mul_nonneg (by linarith) hp
  have hq1' : q < 1 := lt_of_le_of_lt hqt ht
  have h1q : 0 < 1 - q := by linarith
  have key : ∀ s, t < s → s ≤ 1 → q * P q * (1 - s) ≤ (1 - q) * p * s := by
    intro s hts hs1
    have hs0 : 0 < s := by linarith
    have hRs : s * P s ≤ s * p := mul_le_mul_of_nonneg_left (hPs s hts hs1) hs0.le
    have ha : 0 ≤ (1 - s) / (1 - q) := div_nonneg (by linarith) h1q.le
    have hb : 0 ≤ (s - q) / (1 - q) := div_nonneg (by linarith) h1q.le
    have hab : (1 - s) / (1 - q) + (s - q) / (1 - q) = 1 := by
      field_simp
      ring
    have hc := hconc.2 (show q ∈ Ioc (0 : ℝ) 1 from ⟨hq0, hq1⟩)
      (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨one_pos, le_rfl⟩) ha hb hab
    have hpt : ((1 - s) / (1 - q)) • q + ((s - q) / (1 - q)) • (1 : ℝ) = s := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [hpt] at hc
    simp only [smul_eq_mul, one_mul] at hc
    have hb1 : 0 ≤ (s - q) / (1 - q) * P 1 := mul_nonneg hb hP1
    have h2 : (1 - s) / (1 - q) * (q * P q) ≤ s * p := by linarith
    have h3 : q * P q * (1 - s) = (1 - q) * ((1 - s) / (1 - q) * (q * P q)) := by
      field_simp
    rw [h3]
    nlinarith
  have hf : Tendsto (fun s => q * P q * (1 - s) - (1 - q) * p * s) (𝓝[>] t)
      (𝓝 (q * P q * (1 - t) - (1 - q) * p * t)) := by
    have hc : Continuous (fun s : ℝ => q * P q * (1 - s) - (1 - q) * p * s) := by
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] t, q * P q * (1 - s) - (1 - q) * p * s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    linarith [key s hs.1 hs.2.le]
  linarith [le_of_tendsto hf hev]

end Chord

section RevenueCurve

/-- **Tail mass at a posted price.** `acceptProb μ p = μ.real [p, ∞)`, the real-valued mass of the
values at least `p` (ties accept). For a probability law `μ` it is the probability that a value
drawn from `μ` accepts the price `p`. For an arbitrary measure it is a nonnegative real that may
exceed `1`, and it is `0` when `μ [p, ∞) = ∞`, by the convention of `Measure.real`. -/
noncomputable def acceptProb (μ : Measure ℝ) (p : ℝ) : ℝ := μ.real (Ici p)

/-- **Price at sale quantile `q`.** `quantilePrice μ q = sSup {v | q ≤ acceptProb μ v}`, the real
supremum of the prices whose real-valued tail mass `acceptProb μ v = μ.real [v, ∞)` is at least
`q`. For a probability law these are the prices accepted with probability at least `q`. By the
convention for `sSup` in `ℝ` it is `0` when that set is empty or not bounded above; for instance
it is `0` for every `q ≤ 0`, where every price qualifies (`quantilePrice_eq_zero_of_nonpos`).
Properties for probability laws on `[0, ∞)`: `quantilePrice_nonneg`,
`le_acceptProb_quantilePrice`. -/
noncomputable def quantilePrice (μ : Measure ℝ) (q : ℝ) : ℝ := sSup {v | q ≤ acceptProb μ v}

/-- **Raw quantile revenue curve.** `revenueCurve μ q = q * quantilePrice μ q`: the specified
sale probability `q` times the price of quantile `q`, with no interpolation. It uses `q`, not
the acceptance probability of that price, which can be larger when the price is an atom. -/
noncomputable def revenueCurve (μ : Measure ℝ) (q : ℝ) : ℝ := q * quantilePrice μ q

/-- Regularity: the raw price-posting revenue curve is concave on `(0, 1]`. No value or
limit is imposed at `q = 0`. -/
def IsRegular (μ : Measure ℝ) : Prop := ConcaveOn ℝ (Ioc (0 : ℝ) 1) (revenueCurve μ)

theorem acceptProb_nonneg {μ : Measure ℝ} (p : ℝ) : 0 ≤ acceptProb μ p := measureReal_nonneg

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem acceptProb_antitone : Antitone (acceptProb μ) := fun _ _ hab =>
  measureReal_mono (Ici_subset_Ici.2 hab)

theorem acceptProb_le_one (p : ℝ) : acceptProb μ p ≤ 1 := by
  unfold acceptProb
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- For a probability law `μ`, the strict lower tail at `p` (the left limit of the CDF) and
acceptance at `p` are complementary: `μ(Iio p) = 1 - acceptProb μ p`. -/
theorem real_Iio_eq_one_sub_acceptProb (p : ℝ) : μ.real (Iio p) = 1 - acceptProb μ p := by
  rw [acceptProb, ← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]

theorem acceptProb_zero (h0 : μ (Iio 0) = 0) : acceptProb μ 0 = 1 := by
  have h : μ.real (Iio 0) = 0 := by simp [measureReal_def, h0]
  linarith [real_Iio_eq_one_sub_acceptProb (μ := μ) 0]

theorem zero_mem_setOf_le_acceptProb (h0 : μ (Iio 0) = 0) {q : ℝ} (hq : q ≤ 1) :
    (0 : ℝ) ∈ {v | q ≤ acceptProb μ v} := by
  simp [acceptProb_zero h0, hq]

/-- For a probability law and `q > 0`, the set of prices accepted with probability at least
`q` is bounded above. -/
theorem bddAbove_setOf_le_acceptProb {q : ℝ} (hq : 0 < q) :
    BddAbove {v | q ≤ acceptProb μ v} := by
  have hlim : Tendsto (fun n : ℕ => μ (Ici (n : ℝ))) atTop (𝓝 (μ (⋂ n : ℕ, Ici (n : ℝ)))) :=
    tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun m n hmn => Ici_subset_Ici.2 (by exact_mod_cast hmn)) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, Ici (n : ℝ)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt x
  rw [hempty, measure_empty] at hlim
  have hq' : (0 : ENNReal) < ENNReal.ofReal q := ENNReal.ofReal_pos.2 hq
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hq')).exists
  refine ⟨n, fun v hv => ?_⟩
  by_contra hvn
  have h1 : q ≤ acceptProb μ n := (show q ≤ acceptProb μ v from hv).trans
    (acceptProb_antitone (le_of_lt (lt_of_not_ge hvn)))
  have h2 : acceptProb μ n < q := by
    unfold acceptProb
    rw [measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hn
  linarith

theorem le_acceptProb_of_lt_quantilePrice (h0 : μ (Iio 0) = 0) {q p : ℝ} (hq : q ≤ 1)
    (hp : p < quantilePrice μ q) : q ≤ acceptProb μ p := by
  obtain ⟨v, hv, hpv⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_setOf_le_acceptProb h0 hq⟩ hp
  exact (show q ≤ acceptProb μ v from hv).trans (acceptProb_antitone hpv.le)

theorem quantilePrice_le_of_acceptProb_lt (h0 : μ (Iio 0) = 0) {s p : ℝ} (hs : s ≤ 1)
    (hlt : acceptProb μ p < s) : quantilePrice μ s ≤ p := by
  refine csSup_le ⟨0, zero_mem_setOf_le_acceptProb h0 hs⟩ (fun v hv => ?_)
  by_contra hvp
  have : s ≤ acceptProb μ p := (show s ≤ acceptProb μ v from hv).trans
    (acceptProb_antitone (le_of_lt (lt_of_not_ge hvp)))
  linarith

theorem quantilePrice_nonneg (h0 : μ (Iio 0) = 0) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ quantilePrice μ q :=
  le_csSup (bddAbove_setOf_le_acceptProb hq0) (zero_mem_setOf_le_acceptProb h0 hq1)

omit [IsProbabilityMeasure μ] in
/-- **The quantile price at a nonpositive quantile.** For every measure `μ` on `ℝ` and every real
`q ≤ 0`, `quantilePrice μ q = 0`. Here `acceptProb μ v = μ.real [v, ∞)` is a nonnegative
real-valued mass, an acceptance probability when `μ` is a probability law and `0` when the tail
has infinite measure; so every `v` satisfies `q ≤ acceptProb μ v`, and the supremum of all of `ℝ`
is `0` by the convention for `sSup` in `ℝ`. -/
theorem quantilePrice_eq_zero_of_nonpos {q : ℝ} (hq : q ≤ 0) : quantilePrice μ q = 0 := by
  have h : {v | q ≤ acceptProb μ v} = univ :=
    eq_univ_of_forall fun v => hq.trans (acceptProb_nonneg (μ := μ) v)
  rw [quantilePrice, h, Real.sSup_univ]

/-- For a probability law on `[0, ∞)` (`μ (Iio 0) = 0`) and every `q ≤ 1`, the price of
quantile `q` is accepted with probability at least `q`:
`q ≤ acceptProb μ (quantilePrice μ q)`. -/
theorem le_acceptProb_quantilePrice (h0 : μ (Iio 0) = 0) {q : ℝ} (hq1 : q ≤ 1) :
    q ≤ acceptProb μ (quantilePrice μ q) := by
  set V := quantilePrice μ q
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hmem : ∀ n : ℕ, q ≤ acceptProb μ (V - 1 / ((n : ℝ) + 1)) := fun n =>
    le_acceptProb_of_lt_quantilePrice h0 hq1 (by linarith [hpos n])
  have hinter : (⋂ n : ℕ, Ici (V - 1 / ((n : ℝ) + 1))) = Ici V := by
    ext x
    simp only [mem_iInter, mem_Ici]
    constructor
    · intro hx
      by_contra hxV
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (lt_of_not_ge hxV))
      linarith [hx n]
    · intro hx n
      linarith [hpos n]
  have hlim : Tendsto (fun n : ℕ => μ (Ici (V - 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (μ (⋂ n : ℕ, Ici (V - 1 / ((n : ℝ) + 1))))) :=
    tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun m n hmn => Ici_subset_Ici.2 (by
        have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith)) ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  have hlimR : Tendsto (fun n : ℕ => acceptProb μ (V - 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (acceptProb μ V)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
  exact ge_of_tendsto' hlimR hmem

/-- **Chord bound for a regular law on `[0, ∞)`**, the bridge from the revenue curve to
acceptance at a price. Let `μ` be a probability law with `μ (Iio 0) = 0` whose raw revenue curve
`R = revenueCurve μ` is concave on `(0, 1]` (`IsRegular μ`). Let `0 < q ≤ 1` and let `p ≥ 0`
be below the price of quantile `q`. Then the acceptance probability `t = acceptProb μ p`
satisfies `R q * (1 - t) ≤ (1 - q) * p * t`. -/
theorem revenueCurve_mul_refusal_le (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp : 0 ≤ p) (hpq : p < quantilePrice μ q) :
    revenueCurve μ q * (1 - acceptProb μ p) ≤ (1 - q) * p * acceptProb μ p :=
  chord_refusal_le (P := quantilePrice μ) hreg (quantilePrice_nonneg h0 one_pos le_rfl) hq0 hq1
    hp (le_acceptProb_of_lt_quantilePrice h0 hq1 hpq) (acceptProb_le_one p)
    (fun _ hts hs1 => quantilePrice_le_of_acceptProb_lt h0 hs1 hts)

/-- Chord bound in the form used by the product formula. Let `μ` be a probability law with
`μ (Iio 0) = 0` and `IsRegular μ`, let `0 < q ≤ 1`, and let `0 ≤ p < quantilePrice μ q`. Then the
strict lower tail at `p` satisfies `μ(Iio p) * (p + revenueCurve μ q) ≤ p`. -/
theorem real_Iio_mul_le_of_isRegular (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp : 0 ≤ p) (hpq : p < quantilePrice μ q) :
    μ.real (Iio p) * (p + revenueCurve μ q) ≤ p := by
  have h := revenueCurve_mul_refusal_le h0 hreg hq0 hq1 hp hpq
  have ht0 := acceptProb_nonneg (μ := μ) p
  rw [real_Iio_eq_one_sub_acceptProb]
  nlinarith [mul_nonneg (mul_nonneg hq0.le hp) ht0]

/-- For a probability law `μ` and `0 < q < 1`, the ordinary lower quantile at level `1 - q` is at
most the price of quantile `q`: `cdfQuantile μ (1 - q) ≤ quantilePrice μ q`. -/
theorem cdfQuantile_one_sub_le_quantilePrice {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : ProbabilityTheory.cdfQuantile μ (1 - q) ≤ quantilePrice μ q := by
  have hu : 1 - q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  by_contra hlt
  obtain ⟨x, hVx, hxQ⟩ := exists_between (lt_of_not_ge hlt)
  have hF : ProbabilityTheory.cdf μ x < 1 - q :=
    lt_of_not_ge (fun h => (not_le.2 hxQ) ((ProbabilityTheory.cdfQuantile_le_iff μ hu).2 h))
  rw [ProbabilityTheory.cdf_eq_real] at hF
  have hIoi : μ.real (Ioi x) = 1 - μ.real (Iic x) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hsub : μ.real (Ioi x) ≤ acceptProb μ x := measureReal_mono Ioi_subset_Ici_self
  have hx : x ≤ quantilePrice μ q :=
    le_csSup (bddAbove_setOf_le_acceptProb hq0) (show q ≤ acceptProb μ x by linarith)
  linarith

/-- **Chord bound for the lower-quantile curve.** Let `μ` be a probability law whose curve
`q ↦ q * cdfQuantile μ (1 - q)` is concave on `(0, 1]`, let `0 < q ≤ 1`, and let
`0 ≤ p < cdfQuantile μ (1 - q)`. Then
`q * cdfQuantile μ (1 - q) * (1 - acceptProb μ p) ≤ (1 - q) * p * acceptProb μ p`. The curve is
`0` at `q = 1` by the convention `cdfQuantile μ 0 = 0`, so no nonnegativity of the law is
needed; that convention understates the curve at `q = 1` for a law bounded away from zero. -/
theorem cdfQuantile_curve_mul_refusal_le
    (hreg : ConcaveOn ℝ (Ioc (0 : ℝ) 1)
      (fun q => q * ProbabilityTheory.cdfQuantile μ (1 - q))) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp : 0 ≤ p)
    (hpq : p < ProbabilityTheory.cdfQuantile μ (1 - q)) :
    q * ProbabilityTheory.cdfQuantile μ (1 - q) * (1 - acceptProb μ p) ≤
      (1 - q) * p * acceptProb μ p := by
  have hIoi : ∀ x, μ.real (Ioi x) = 1 - μ.real (Iic x) := fun x => by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hQ0 : ProbabilityTheory.cdfQuantile μ 0 = 0 := by
    simp [ProbabilityTheory.cdfQuantile]
  refine chord_refusal_le (P := fun q => ProbabilityTheory.cdfQuantile μ (1 - q)) hreg
    (by simp [hQ0]) hq0 hq1 hp ?_ (acceptProb_le_one p) ?_
  · rcases eq_or_lt_of_le hq1 with h | h
    · rw [h, sub_self, hQ0] at hpq
      linarith
    have hu : 1 - q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hF : ProbabilityTheory.cdf μ p < 1 - q :=
      lt_of_not_ge (fun h' => (not_le.2 hpq) ((ProbabilityTheory.cdfQuantile_le_iff μ hu).2 h'))
    rw [ProbabilityTheory.cdf_eq_real] at hF
    have hsub : μ.real (Ioi p) ≤ acceptProb μ p := measureReal_mono Ioi_subset_Ici_self
    linarith [hIoi p]
  · intro s hts hs1
    rcases eq_or_lt_of_le hs1 with h | h
    · simp only [h, sub_self, hQ0]
      exact hp
    have hs0 : 0 < s := lt_of_le_of_lt (acceptProb_nonneg p) hts
    have hu : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine (ProbabilityTheory.cdfQuantile_le_iff μ hu).2 ?_
    rw [ProbabilityTheory.cdf_eq_real]
    have hsub : μ.real (Ioi p) ≤ acceptProb μ p := measureReal_mono Ioi_subset_Ici_self
    linarith [hIoi p]

end RevenueCurve

section AnonymousPricing

variable {ι : Type*} [Fintype ι]

/-- The ex ante objective at one quantile vector `q`: `∑ i, revenueCurve (μ i) (q i)`, where
bidder `i` is served with ex ante probability `q i` and contributes its revenue curve value there.
This is one point of the ex ante program; its supremum over feasible `q` is
`ExAnteRelaxation.exAnteRevenue`. -/
noncomputable def exAnteObjective (μ : ι → Measure ℝ) (q : ι → ℝ) : ℝ :=
  ∑ i, revenueCurve (μ i) (q i)

/-- **Constructive anonymous-pricing bound.** For finitely many independent bidders with
regular value laws on `[0, ∞)` (`μ i (Iio 0) = 0` and `IsRegular (μ i)`), not necessarily
identical, and an ex ante feasible quantile vector `q` (`q i ≥ 0`, `∑ i, q i ≤ 1`) with positive
objective `E = exAnteObjective μ q`, the common price `E / 2` sells with probability at least one
half: `E / 4 ≤ (E / 2) * (1 - ∏ i, μ i (Iio (E / 2)))`. The right side is the product expression,
which equals the expected receipt at the price `E / 2` (`expectedAnonymousRevenue_eq`). -/
theorem quarter_exAnteObjective_le_anonymousPrice (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (μ i)) {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq : ∑ i, q i ≤ 1)
    (hE : 0 < exAnteObjective μ q) :
    exAnteObjective μ q / 4 ≤
      exAnteObjective μ q / 2 * (1 - ∏ i, (μ i).real (Iio (exAnteObjective μ q / 2))) := by
  classical
  set p := exAnteObjective μ q / 2 with hpdef
  have hp : 0 < p := by positivity
  have hq1 : ∀ i, q i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => hq0 j) (Finset.mem_univ i)).trans hq
  have hprod : ∏ i, (μ i).real (Iio p) = ∏ i, (1 - acceptProb (μ i) p) :=
    Finset.prod_congr rfl (fun i _ => real_Iio_eq_one_sub_acceptProb p)
  rw [hprod]
  refine quarter_le_threshold_revenue (R := fun i => revenueCurve (μ i) (q i))
    (fun i => acceptProb_nonneg p) (fun i => acceptProb_le_one p) hq0 hq hE (fun i hi => ?_)
  change p * q i < revenueCurve (μ i) (q i) at hi
  change (1 - acceptProb (μ i) p) * (p + revenueCurve (μ i) (q i)) ≤ p
  have hqi : 0 < q i := by
    rcases eq_or_lt_of_le (hq0 i) with h | h
    · rw [← h] at hi
      simp [revenueCurve] at hi
    · exact h
  have hpq : p < quantilePrice (μ i) (q i) := by
    unfold revenueCurve at hi
    exact lt_of_mul_lt_mul_left (by linarith) hqi.le
  have := real_Iio_mul_le_of_isRegular (h0 i) (hreg i) hqi (hq1 i) hp.le hpq
  rwa [real_Iio_eq_one_sub_acceptProb] at this

/-- **Factor four for regular laws.** For finitely many independent bidders with regular value
laws on `[0, ∞)` (`μ i (Iio 0) = 0` and `IsRegular (μ i)`), let `A` bound the product expression
`p * (1 - ∏ i, μ i (Iio p))` at every common price `p ≥ 0` (for independent values, the expected
receipt at `p`, by `expectedAnonymousRevenue_eq`). Then every ex ante feasible quantile
vector `q` (`q i ≥ 0`, `∑ i, q i ≤ 1`) has objective `exAnteObjective μ q ≤ 4 * A`. -/
theorem exAnteObjective_le_four_mul (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h0 : ∀ i, μ i (Iio 0) = 0) (hreg : ∀ i, IsRegular (μ i)) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq : ∑ i, q i ≤ 1) {A : ℝ}
    (hA : ∀ p, 0 ≤ p → p * (1 - ∏ i, (μ i).real (Iio p)) ≤ A) :
    exAnteObjective μ q ≤ 4 * A := by
  have hA0 : 0 ≤ A := by simpa using hA 0 le_rfl
  rcases le_or_gt (exAnteObjective μ q) 0 with hE | hE
  · linarith
  · have h := quarter_exAnteObjective_le_anonymousPrice μ h0 hreg hq0 hq hE
    have h2 := hA _ (by positivity : 0 ≤ exAnteObjective μ q / 2)
    linarith

end AnonymousPricing

section RawCurveBridge

/-- Bridge from a given raw revenue curve. For a probability law `μ`, if the price `v` is
accepted with probability exactly `q`, every higher price with probability below `q`, and
`R q = v * q`, then the law's own revenue curve equals `R` at `q`. -/
theorem revenueCurve_eq_of_acceptProb_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ → ℝ} {q v : ℝ} (hv : acceptProb μ v = q)
    (hlt : ∀ w, v < w → acceptProb μ w < q) (hR : R q = v * q) :
    revenueCurve μ q = R q := by
  have hset : {w | q ≤ acceptProb μ w} = Iic v := by
    ext w
    change q ≤ acceptProb μ w ↔ w ≤ v
    constructor
    · intro hw
      by_contra hwv
      exact absurd hw (not_le.2 (hlt w (lt_of_not_ge hwv)))
    · intro hw
      rw [← hv]
      exact acceptProb_antitone hw
  rw [revenueCurve, quantilePrice, hset, csSup_Iic, hR, mul_comm]

variable {ι : Type*} [Fintype ι]

/-- **Factor four for given curves.** Let `μ i` be probability laws on `[0, ∞)` and let `R i` be
concave on `[0, 1]` with `R i 0 = 0`, agreeing with `revenueCurve (μ i)` on `(0, 1]`. If `A`
bounds the product expression `p * (1 - ∏ i, μ i (Iio p))` at every common price `p ≥ 0` (for
independent values, the expected receipt at `p`, by `expectedAnonymousRevenue_eq`), then the ex
ante revenue `ExAnteRelaxation.exAnteRevenue R`, the supremum of `∑ i, R i (q i)` over ex ante
feasible `q` (`q i ≥ 0`, `∑ i, q i ≤ 1`), is at most `4 * A`. -/
theorem sSup_exAnte_le_four_mul_of_agree (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0) {R : ι → ℝ → ℝ}
    (hconc : ∀ i, ConcaveOn ℝ (Icc (0 : ℝ) 1) (R i)) (hR0 : ∀ i, R i 0 = 0)
    (hagree : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (μ i) q = R i q) {A : ℝ}
    (hA : ∀ p, 0 ≤ p → p * (1 - ∏ i, (μ i).real (Iio p)) ≤ A) :
    ExAnteRelaxation.exAnteRevenue R ≤ 4 * A := by
  have hreg : ∀ i, IsRegular (μ i) := fun i =>
    (((hconc i).subset Ioc_subset_Icc_self (convex_Ioc 0 1))).congr
      (fun q hq => (hagree i q hq).symm)
  refine ExAnteRelaxation.exAnteRevenue_le fun q hq' => ?_
  obtain ⟨hq0, hq⟩ := hq'
  have hsum : ∑ i, R i (q i) = exAnteObjective μ q := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases eq_or_lt_of_le (hq0 i) with h | h
    · rw [← h, hR0, revenueCurve, zero_mul]
    · exact (hagree i (q i) ⟨h, (Finset.single_le_sum (fun j _ => hq0 j)
        (Finset.mem_univ i)).trans hq⟩).symm
  rw [hsum]
  exact exAnteObjective_le_four_mul μ h0 hreg hq0 hq hA

/-- **Factor four when every positive quantile is realized exactly by a price.** Let `μ i` be
probability laws on `[0, ∞)` and let `R i` be concave on `[0, 1]` with `R i 0 = 0`. Suppose
that for every `q ∈ (0, 1]` some price `v` is accepted with probability exactly `q`, every
higher price with probability below `q`, and `R i q = v * q`. If `A` bounds the product
expression `p * (1 - ∏ i, μ i (Iio p))` at every common price `p ≥ 0` (for independent values,
the expected receipt at `p`), then `ExAnteRelaxation.exAnteRevenue R ≤ 4 * A`. The
exact-realization hypothesis fails inside a jump of an atomic law; agreement of the curves,
as in `sSup_exAnte_le_four_mul_of_agree`, suffices. -/
theorem sSup_exAnte_le_four_mul_of_rawCurve (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0) {R : ι → ℝ → ℝ}
    (hconc : ∀ i, ConcaveOn ℝ (Icc (0 : ℝ) 1) (R i)) (hR0 : ∀ i, R i 0 = 0)
    (hraw : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, ∃ v, acceptProb (μ i) v = q ∧
      (∀ w, v < w → acceptProb (μ i) w < q) ∧ R i q = v * q) {A : ℝ}
    (hA : ∀ p, 0 ≤ p → p * (1 - ∏ i, (μ i).real (Iio p)) ≤ A) :
    ExAnteRelaxation.exAnteRevenue R ≤ 4 * A :=
  sSup_exAnte_le_four_mul_of_agree μ h0 hconc hR0 (fun i q hq => by
    obtain ⟨v, hv, hlt, hR⟩ := hraw i q hq
    exact revenueCurve_eq_of_acceptProb_eq hv hlt hR) hA

end RawCurveBridge

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
