/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQAux.Lemma12Law
import MathlibExt.GameTheory.MechanismDesign.JQAux.SpecialBuyerBound

@[expose] public section

/-! # Lemma 11 of Jin, Lu, Qi, Tang and Xiao for value laws

Bidders `0, 1, …, n` have independent values; bidder `i` has a probability law `μ i` on `ℝ`, and
the profile has law `Measure.pi μ`. Write `Fᵢ(p) = (μ i).real (Iio p)` for the left CDF (a value
equal to the price buys) and `AP(p) = ∫ anonymousReceipt p ∂(Measure.pi μ)` for the expected
receipt of the anonymous price `p`, which is `p (1 - ∏ᵢ Fᵢ(p))` (`expectedAnonymousRevenue_eq`).
Bidder `0` is the special buyer, with `F₀(p) = p / (p + r₀)` at every positive price. The other
bidders have laws on `[0, ∞)` whose raw revenue curves `rᵢ(q) = q · quantilePrice (μ i) q` are
concave on `(0, 1]` (`SingleItemPricing.IsRegular`), with endpoint the right limit
`rᵢ(0+) = limitAtZero (revenueCurve (μ i))`.

`inv_sqrt_three_lt_of_critical_receipt`: let `β > 1` be a price with
* `AP(β) = 1`;
* the equal-revenue tail: every ordinary bidder with `Fᵢ(β) < 1` has `aᵢ > 1`, `bᵢ ≥ 0` with
  `Fᵢ(p) = 1 - bᵢ / (p - aᵢ)` for every `p > β`;
* zero right derivative: `HasDerivWithinAt AP 0 (Ici β) β`;
* Lemma 6 in chord form: every ordinary bidder with `rᵢ(0+) > 0` has some `u ∈ (0, 1]` with
  `(rᵢ(u) - rᵢ(0+)) / u > 1 + r₀`.

Then `1/√3 < r₀`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Lemma 11 (§4.3, Case I.2) with Definition 2, and its
proof (Appendix C.4). The source states Lemma 11 for a critical instance of Program (P0): the
instance is feasible (`AP(p) ≤ 1` for `p ∈ (1, ∞]`), `β = max {p ∈ (1, ∞] : AP(p) = 1}` is finite,
the tail condition holds and `∂₊AP(β) = 0`; its curves are continuous and concave on `[0, 1]`
and Lemma 6 reads `∂₊rᵢ(0) > 1 + r₀(0)`. The theorem here differs:

* feasibility and the maximality of `β` are not assumed; only `AP(β) = 1` at the given `β` is;
* regularity is concavity of the raw curve on `(0, 1]` and the endpoint is its right limit;
* Lemma 6 is used in chord form, as in `inv_sqrt_three_lt_of_receipt_le_one`.

The proof follows Appendix C.4. Analysis I: the zero right derivative makes `AP` right-continuous
at `β`, which rules out a jump of any `Fᵢ` at `β` (`no_jump`); so `bᵢ > 0`, `aᵢ < β` and
`Fᵢ(β) = 1 - bᵢ/(β - aᵢ)`. (The source obtains continuity of `Fᵢ` at `β` from regularity and
`bᵢ > 0`; an atom at `β` with `bᵢ = 0` is excluded here by the derivative, see the tests.) The
tail makes the raw curve `aᵢ q + bᵢ` near `0`, so `rᵢ(0+) = bᵢ`, and the chord bound
`limitAtZero_add_chord_mul_le` turns Lemma 6 into `aᵢ > 1 + r₀`. Analysis II: `AP(β) = 1` is
item (c), the derivative is item (d), `aᵢ > 1 + r₀` is inequality (27), and
`inv_sqrt_three_lt_of_critical` concludes.
-/

namespace MathlibExt.GameTheory.MechanismDesign.JQAux

open MeasureTheory Set Filter Topology Real
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/- A jump of a left CDF just above `β` contradicts right-continuity of `p (1 - ∏ Fⱼ(p))` at a
price `β > 1` where this receipt is `1`. -/
private theorem no_jump {n : ℕ} (μ : Fin (n + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {β : ℝ} (hβ : 1 < β) (hAP : β * (1 - ∏ j, (μ j).real (Iio β)) = 1)
    (hcont : Tendsto (fun p => p * (1 - ∏ j, (μ j).real (Iio p))) (𝓝[>] β) (𝓝 1))
    (i : Fin (n + 1)) {ℓ : ℝ} (hℓ : (μ i).real (Iio β) < ℓ)
    (hev : ∀ᶠ p in 𝓝[>] β, ℓ ≤ (μ i).real (Iio p)) : False := by
  classical
  have hβ0 : 0 < β := by linarith
  set P := ∏ j, (μ j).real (Iio β)
  have hP : P = 1 - 1 / β := by field_simp; linarith
  have hPpos : 0 < P := by rw [hP, sub_pos, div_lt_one hβ0]; exact hβ
  set E := ∏ j ∈ Finset.univ.erase i, (μ j).real (Iio β)
  have hPE : P = (μ i).real (Iio β) * E := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hE : 0 < E := by
    have hE0 : 0 ≤ E := Finset.prod_nonneg fun j _ => measureReal_nonneg
    rcases eq_or_lt_of_le hE0 with h | h
    · rw [← h, mul_zero] at hPE; linarith
    · exact h
  have hbound : ∀ᶠ p in 𝓝[>] β, p * (1 - ∏ j, (μ j).real (Iio p)) ≤ p * (1 - ℓ * E) := by
    filter_upwards [hev, self_mem_nhdsWithin] with p hp hpβ
    have hpβ' : β ≤ p := (mem_Ioi.1 hpβ).le
    have hprod : ℓ * E ≤ ∏ j, (μ j).real (Iio p) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact mul_le_mul hp (Finset.prod_le_prod₀ (fun j _ => measureReal_nonneg)
        fun j _ => measureReal_mono (Iio_subset_Iio hpβ')) hE.le measureReal_nonneg
    have : 0 ≤ p := by linarith
    nlinarith
  have hlim : Tendsto (fun p : ℝ => p * (1 - ℓ * E)) (𝓝[>] β) (𝓝 (β * (1 - ℓ * E))) :=
    ((continuous_id.mul continuous_const).tendsto β).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hcont hlim hbound
  have hlt : P < ℓ * E := by rw [hPE]; exact mul_lt_mul_of_pos_right hℓ hE
  have : β * (1 - ℓ * E) < 1 := by
    have : β * (1 - P) = 1 := by rw [hP]; field_simp; ring
    nlinarith
  linarith

/- Near `0` the raw revenue curve of a law with the tail `1 - b/(p - a)` above `β`, continuous at
`β`, is `a q + b`. -/
private theorem revenueCurve_tail {ν : Measure ℝ} [IsProbabilityMeasure ν] {β a b : ℝ}
    (hab : a < β) (htail : ∀ p > β, ν.real (Iio p) = 1 - b / (p - a))
    (hβv : ν.real (Iio β) = 1 - b / (β - a)) {q : ℝ} (hq : q ∈ Ioo 0 (b / (β - a))) :
    revenueCurve ν q = a * q + b := by
  have hβa : 0 < β - a := by linarith
  have hq0 := hq.1
  have hqb : β < a + b / q := by
    have := hq.2
    rw [lt_div_iff₀ hβa] at this
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hq0]
    linarith
  have hacc : ∀ v, acceptProb ν v = 1 - ν.real (Iio v) := fun v => by
    rw [acceptProb, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have hset : {v | q ≤ acceptProb ν v} = Iic (a + b / q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, hacc]
    constructor
    · intro hv
      by_contra hvq
      push Not at hvq
      have hvβ : β < v := lt_trans hqb hvq
      rw [htail v hvβ] at hv
      have hva : 0 < v - a := by linarith
      have : q ≤ b / (v - a) := by linarith
      rw [le_div_iff₀ hva] at this
      have : b / q < v - a := by linarith
      rw [div_lt_iff₀ hq0] at this
      linarith
    · intro hv
      rcases le_or_gt v β with hvβ | hvβ
      · have := measureReal_mono (μ := ν) (Iio_subset_Iio hvβ)
        rw [hβv] at this
        linarith [hq.2]
      · rw [htail v hvβ]
        have hva : 0 < v - a := by linarith
        have : q ≤ b / (v - a) := by
          rw [le_div_iff₀ hva]
          have : v - a ≤ b / q := by linarith
          rw [le_div_iff₀ hq0] at this
          linarith
        linarith
  rw [revenueCurve, quantilePrice, hset, csSup_Iic]
  field_simp

/-- **Lemma 11 for value laws.** Let bidders `0, …, n` have independent values with probability
laws `μ i`. Let the special buyer `0` have left CDF `Pr[V₀ < p] = p / (p + r₀)` for `p > 0`, with
`r₀ ≥ 0`, and let the ordinary buyers have laws on `[0, ∞)` with raw revenue curves `rᵢ` concave
on `(0, 1]`, with right limits `rᵢ(0+)` at `0`. For each ordinary buyer with `rᵢ(0+) > 0`, assume
the chord version of Lemma 6: some `u ∈ (0, 1]` satisfies `(rᵢ(u) - rᵢ(0+))/u > 1 + r₀`. Let
`β > 1` be a real price at which
* the expected receipt `AP(β)` of the anonymous price `β` (ties buy) is `1`;
* every ordinary buyer with `Pr[Vᵢ < β] < 1` has `Pr[Vᵢ < p] = 1 - bᵢ/(p - aᵢ)` for all `p > β`,
  for some `aᵢ > 1` and `bᵢ ≥ 0`;
* the expected receipt `p ↦ AP(p)` has right derivative `0` at `β` (within `[β, ∞)`).

Then `1/√3 < r₀`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 11 and Appendix C.4. The source
assumes a critical instance of Program (P0) (Definition 2), which is also feasible with `β` the
largest price where `AP = 1`; neither is assumed here. Lemma 6 is in chord form and regularity is
concavity of the raw curve on `(0, 1]`; the hypotheses are not identified with the source's. -/
theorem inv_sqrt_three_lt_of_critical_receipt {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hF₀ : ∀ p > 0, (μ 0).real (Iio p) = p / (p + r₀))
    (h0 : ∀ i : Fin n, μ i.succ (Iio 0) = 0) (hreg : ∀ i : Fin n, IsRegular (μ i.succ))
    (hL6 : ∀ i : Fin n, 0 < limitAtZero (revenueCurve (μ i.succ)) →
      ∃ u ∈ Ioc (0 : ℝ) 1, 1 + r₀ <
        (revenueCurve (μ i.succ) u - limitAtZero (revenueCurve (μ i.succ))) / u)
    {β : ℝ} (hβ : 1 < β) (hAP : ∫ v, anonymousReceipt β v ∂Measure.pi μ = 1)
    (htail : ∀ i : Fin n, (μ i.succ).real (Iio β) < 1 →
      ∃ a > 1, ∃ b ≥ 0, ∀ p > β, (μ i.succ).real (Iio p) = 1 - b / (p - a))
    (hD : HasDerivWithinAt (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ) 0 (Ici β) β) :
    1 / √3 < r₀ := by
  classical
  by_contra hcon
  push Not at hcon
  have hβ0 : 0 < β := by linarith
  set AP : ℝ → ℝ := fun p => p * (1 - ∏ j, (μ j).real (Iio p)) with hAPdef
  have hAPe : (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ) = AP :=
    funext fun p => expectedAnonymousRevenue_eq μ p
  rw [hAPe] at hD
  rw [expectedAnonymousRevenue_eq] at hAP
  have hcont : Tendsto AP (𝓝[>] β) (𝓝 1) := by
    have := hD.continuousWithinAt.tendsto
    rw [show AP β = 1 from hAP] at this
    exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  -- `∏ F(β) = 1 - 1/β > 0`, so every `F(β) > 0`
  have hP : ∏ j, (μ j).real (Iio β) = 1 - 1 / β := by field_simp; linarith
  have hFpos : ∀ j, 0 < (μ j).real (Iio β) := by
    intro j
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ j) (s := Iio β)) with h | h
    · have : ∏ j, (μ j).real (Iio β) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h.symm
      rw [hP] at this
      have : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ
      linarith
    · exact h
  -- the ordinary bidders below `1` at `β`
  set S := {i : Fin n // (μ i.succ).real (Iio β) < 1}
  choose aa haa1 bb hbb0 hform using fun i : S => htail i.1 i.2
  -- Analysis I
  have hbpos : ∀ i : S, 0 < bb i := by
    intro i
    rcases eq_or_lt_of_le (hbb0 i) with h | h
    · refine (no_jump μ hβ hAP hcont i.1.succ i.2 ?_).elim
      filter_upwards [self_mem_nhdsWithin] with p hp
      rw [hform i p hp, ← h, zero_div, sub_zero]
    · exact h
  have hab : ∀ i : S, aa i < β := by
    intro i
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with h' | h'
    · have hp : β < β + bb i / 2 := by linarith [hbpos i]
      have h1 := hform i _ hp
      have e : bb i / (β + bb i / 2 - aa i) = 2 := by
        rw [← h', add_sub_cancel_left]; field_simp [(hbpos i).ne']
      rw [e] at h1
      have := measureReal_nonneg (μ := μ i.1.succ) (s := Iio (β + bb i / 2))
      linarith
    · have hp : β < (β + aa i) / 2 := by linarith
      have h1 := hform i _ hp
      have hneg : (β + aa i) / 2 - aa i < 0 := by linarith
      have : bb i / ((β + aa i) / 2 - aa i) < 0 := div_neg_of_pos_of_neg (hbpos i) hneg
      have := measureReal_le_one (μ := μ i.1.succ) (s := Iio ((β + aa i) / 2))
      linarith
  set u : S → ℝ → ℝ := fun i p => 1 - bb i / (p - aa i)
  have hucont : ∀ i : S, ContinuousAt (u i) β := fun i =>
    continuousAt_const.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.2 (hab i).ne'))
  have hFβ : ∀ i : S, (μ i.1.succ).real (Iio β) = u i β := by
    intro i
    have hle : (μ i.1.succ).real (Iio β) ≤ u i β := by
      have ht : Tendsto (u i) (𝓝[>] β) (𝓝 (u i β)) :=
        (hucont i).tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      change _ ≤ 1 - bb i / (p - aa i)
      rw [← hform i p hp]
      exact measureReal_mono (Iio_subset_Iio (mem_Ioi.1 hp).le)
    rcases eq_or_lt_of_le hle with h | h
    · exact h
    · refine (no_jump μ hβ hAP hcont i.1.succ (ℓ := ((μ i.1.succ).real (Iio β) + u i β) / 2)
        (by linarith) ?_).elim
      have hev := ((hucont i).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi β))).eventually
        (lt_mem_nhds (show ((μ i.1.succ).real (Iio β) + u i β) / 2 < u i β by linarith))
      filter_upwards [hev, self_mem_nhdsWithin] with p hp hpβ
      rw [hform i p hpβ]; exact le_of_lt hp
  -- the chord of Lemma 6 gives `aᵢ > 1 + r₀`
  have haa : ∀ i : S, 1 + r₀ < aa i := by
    intro i
    have hβa : 0 < β - aa i := by linarith [hab i]
    set q₀ := bb i / (β - aa i)
    have hq₀ : 0 < q₀ := div_pos (hbpos i) hβa
    have hq₀1 : q₀ < 1 := by
      have := hFpos i.1.succ
      rw [hFβ i] at this
      change bb i / (β - aa i) < 1
      linarith
    have hcurve : ∀ q ∈ Ioo 0 q₀, revenueCurve (μ i.1.succ) q = aa i * q + bb i :=
      fun q hq => revenueCurve_tail (hab i) (hform i) (hFβ i) hq
    have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve (μ i.1.succ) x := fun x hx =>
      mul_nonneg hx.1.le (quantilePrice_nonneg (h0 i.1) hx.1 hx.2)
    have hL : limitAtZero (revenueCurve (μ i.1.succ)) = bb i := by
      have h1 := tendsto_limitAtZero (hreg i.1) hnn
      have h2 : Tendsto (fun q : ℝ => aa i * q + bb i) (𝓝[>] 0) (𝓝 (bb i)) := by
        have : Tendsto (fun q : ℝ => aa i * q + bb i) (𝓝 0) (𝓝 (aa i * 0 + bb i)) :=
          ((continuous_const.mul continuous_id).add continuous_const).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT hq₀] with q hq
      exact (hcurve q hq).symm
    obtain ⟨w, hw, hchord⟩ := hL6 i.1 (by rw [hL]; exact hbpos i)
    rw [hL] at hchord
    set q := min w (q₀ / 2)
    have hq : 0 < q := lt_min hw.1 (half_pos hq₀)
    have hqw : q ≤ w := min_le_left _ _
    have hsmall : q ∈ Ioo 0 q₀ := ⟨hq, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hq₀)⟩
    have h := limitAtZero_add_chord_mul_le (hreg i.1) hnn hw ⟨hq, hqw⟩
    rw [hL, hcurve q hsmall] at h
    have : (revenueCurve (μ i.1.succ) w - bb i) / w ≤ aa i := by
      by_contra hlt
      push Not at hlt
      nlinarith
    linarith
  -- Analysis II: `Fᵢ = uᵢ(β)`, `fᵢ = bᵢ/(β - aᵢ)²`
  have hFvpos : ∀ i : S, 0 < u i β := fun i => by
    have := hFpos i.1.succ; rw [hFβ i] at this; exact this
  have hnotS : ∀ i : Fin n, ¬ (μ i.succ).real (Iio β) < 1 →
      ∀ p ≥ β, (μ i.succ).real (Iio p) = 1 :=
    fun i hi p hp => le_antisymm measureReal_le_one
      ((not_lt.1 hi).trans (measureReal_mono (Iio_subset_Iio hp)))
  have hprod : ∀ p ≥ β, ∏ j, (μ j).real (Iio p) = p / (p + r₀) * ∏ i : S, u i p := by
    intro p hp
    rw [Fin.prod_univ_succ, hF₀ p (by linarith)]
    congr 1
    rw [← Fintype.prod_subtype_mul_prod_subtype
      (fun i : Fin n => (μ i.succ).real (Iio β) < 1)]
    have h1 : ∏ i : {i : Fin n // ¬ (μ i.succ).real (Iio β) < 1}, (μ i.1.succ).real (Iio p) =
        1 := Finset.prod_eq_one fun i _ => hnotS i.1 i.2 p hp
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_lt_of_le hp with h | h
    · rw [← h]; exact hFβ i
    · exact hform i p h
  have hβr0 : 0 < β + r₀ := by linarith
  have hβr : β + r₀ ≠ 0 := hβr0.ne'
  have hPival : ∏ i : S, u i β = (1 - 1 / β) * (1 + r₀ / β) := by
    have h := hprod β le_rfl
    rw [hP] at h
    have e : β / (β + r₀) ≠ 0 := by positivity
    have : ∏ i : S, u i β = (1 - 1 / β) / (β / (β + r₀)) := by
      rw [h, mul_div_cancel_left₀ _ e]
    rw [this]; field_simp
  -- (c)
  have h1β : 0 < 1 - 1 / β := by
    have : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ
    linarith
  have hc : ∑ i : S, log (u i β) = log (1 - 1 / β) + log (1 + r₀ / β) := by
    rw [← Real.log_prod (fun i _ => (hFvpos i).ne'), hPival,
      Real.log_mul h1β.ne' (by positivity)]
  -- (d)
  set g : ℝ → ℝ := fun p => p * (1 - p / (p + r₀) * ∏ i : S, u i p)
  have hgAP : ∀ p ∈ Ici β, AP p = g p := fun p hp => by
    simp only [AP, g, hprod p hp]
  have hud : ∀ i ∈ (Finset.univ : Finset S), HasDerivAt (u i) (bb i / (β - aa i) ^ 2) β := by
    intro i _
    have hβa : β - aa i ≠ 0 := by linarith [hab i]
    have := ((hasDerivAt_const β (bb i)).div ((hasDerivAt_id' β).sub_const (aa i)) hβa).const_sub 1
    convert this using 1
    ring
  have hPid := HasDerivAt.fun_finsetProd hud
  have hqd : HasDerivAt (fun p : ℝ => p / (p + r₀)) ((1 * (β + r₀) - β * 1) / (β + r₀) ^ 2) β :=
    (hasDerivAt_id' β).div ((hasDerivAt_id' β).add_const r₀) hβr
  have hgd := (hasDerivAt_id' β).fun_mul ((hasDerivAt_const β (1 : ℝ)).fun_sub (hqd.fun_mul hPid))
  have hg0 : HasDerivWithinAt g 0 (Ici β) β :=
    hD.congr (fun p hp => (hgAP p hp).symm) (hgAP β (mem_Ici.2 le_rfl)).symm
  have huniq := (uniqueDiffWithinAt_Ici β).eq_deriv _ hg0 (hgd.hasDerivWithinAt)
  have hsumprod : ∑ i : S, (∏ j ∈ Finset.univ.erase i, u j β) • (bb i / (β - aa i) ^ 2) =
      (∏ i : S, u i β) * ∑ i : S, bb i / (β - aa i) ^ 2 / u i β := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hne : u i β ≠ 0 := (hFvpos i).ne'
    field_simp
  rw [hsumprod, hPival] at huniq
  set Ssum := ∑ i : S, bb i / (β - aa i) ^ 2 / u i β
  have hβ1 : β - 1 ≠ 0 := by linarith
  have hβne : β ≠ 0 := hβ0.ne'
  have key : β * (β / (β + r₀)) * ((1 - 1 / β) * (1 + r₀ / β)) * Ssum =
      (1 - β / (β + r₀) * ((1 - 1 / β) * (1 + r₀ / β))) -
        β * ((1 * (β + r₀) - β * 1) / (β + r₀) ^ 2) * ((1 - 1 / β) * (1 + r₀ / β)) := by
    linear_combination huniq
  have hcoef : β * (β / (β + r₀)) * ((1 - 1 / β) * (1 + r₀ / β)) = β - 1 := by
    field_simp
  have hrhs : (1 - β / (β + r₀) * ((1 - 1 / β) * (1 + r₀ / β))) -
      β * ((1 * (β + r₀) - β * 1) / (β + r₀) ^ 2) * ((1 - 1 / β) * (1 + r₀ / β)) =
      (β + 2 * r₀ - r₀ * β) / (β * (β + r₀)) := by
    field_simp; ring
  rw [hcoef, hrhs] at key
  have hd : Ssum = 1 / (β - 1) + 1 / (β + r₀) - 2 / β := by
    have : Ssum = (β + 2 * r₀ - r₀ * β) / (β * (β + r₀)) / (β - 1) :=
      eq_div_of_mul_eq hβ1 (by rw [mul_comm]; exact key)
    rw [this]; field_simp; ring
  -- (27)
  have h27 : ∀ i : S, 1 - u i β ≤ (β - (1 + r₀)) * (bb i / (β - aa i) ^ 2) := by
    intro i
    have hβa : 0 < β - aa i := by linarith [hab i]
    change 1 - (1 - bb i / (β - aa i)) ≤ (β - (1 + r₀)) * (bb i / (β - aa i) ^ 2)
    rw [sub_sub_cancel, mul_div_assoc', le_div_iff₀ (by positivity)]
    have : (β - aa i) ≤ β - (1 + r₀) := by linarith [haa i]
    have h2 : bb i / (β - aa i) * (β - aa i) ^ 2 = bb i * (β - aa i) := by
      field_simp
    rw [h2]
    nlinarith [(hbpos i).le]
  exact absurd (inv_sqrt_three_lt_of_critical (F := fun i => u i β)
    (f := fun i => bb i / (β - aa i) ^ 2) hβ hr₀ hFvpos hc hd h27) (not_lt.2 hcon)

end MathlibExt.GameTheory.MechanismDesign.JQAux
