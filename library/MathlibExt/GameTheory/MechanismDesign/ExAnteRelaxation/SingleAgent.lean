/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualValuation
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # One bidder: revenue at an ex ante sale probability is at most the revenue curve

A bidder's value has a continuous positive density `f` on `[a, b]`, normalised by
`∫_a^b f = 1`; write `S v = 1 - ∫_a^v f` for the probability of a value above `v`, so posting
the price `v` earns `v * S v`. A *revenue curve majorant* is a function `R` on quantiles,
concave on `[0, 1]`, with `R 0 ≥ 0` and `v * S v ≤ R (S v)` for every price `v ∈ [a, b]`:
it lies above the point that every posted price produces in the quantile–revenue plane.

The main theorem `integral_payment_mul_density_le_of_concave` says that every incentive-
compatible, individually rational single-bidder mechanism `(Q, P)` with `0 ≤ Q ≤ 1` earns at
most `R q`, where `q = ∫_a^b Q f` is its ex ante sale probability. This is the single-agent
step of the ex ante relaxation of Alaei, Hartline, Niazadeh, Pountourakis and Yuan (2019, §2).

Revenue curves are those of Bulow and Roberts (1989, §III), and the revenue identity is
Myerson's (1981, (4.10)). The statement for an arbitrary concave majorant `R` with `R 0 ≥ 0`
is derived here; it is not stated in these sources. For a regular bidder `R` can be the revenue
curve itself; for any other bidder a concave majorant of its posted-price revenues serves. No
regularity, Jensen inequality or quantile bridge is assumed: the hypotheses on `R` are
concavity, `R 0 ≥ 0` and the pointwise majorization of posted prices.

## Proof

Myerson's identity (`integral_payment_mul_density`) writes the revenue as `∫ φ Q f - U a`
with `φ f = t f - S`. Fix a supergradient `λ` of `R` at `q`. With `g = φ f - λ f`, the tail
integrals are `∫_c^b g = c S c - λ S c ≤ R (S c) - λ S c ≤ R q - λ q`. A monotone `Q` with
values in `[0, 1]` is an average of indicators of upper sets (`Q t = |{s ∈ (0,1] : s < Q t}|`),
so by Fubini `∫ g Q` is an average of tail integrals of `g` and is at most `R q - λ q`
(`integral_mul_le_of_monotoneOn`). Hence `∫ φ Q f = ∫ g Q + λ q ≤ R q`. The endpoint
quantiles `q = 0` and `q = 1`, where a concave function on `[0, 1]` may have no supergradient,
use the slopes `λ = b` and `λ = -K` for a constant `K` from a positive lower bound on `f`.

## Main results

* `ConcaveOn.exists_le_add_mul`: a supergradient at an interior point of a closed interval.
* `integral_mul_le_of_monotoneOn`: the layer-cake bound for monotone weights.
* `integral_payment_mul_density_le_of_concave`: the single-bidder revenue bound.

## References

* S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions vs.
  anonymous pricing", *Games Econ. Behav.* 118 (2019), 494–510, §2 (the ex ante relaxation).
* J. Bulow and J. Roberts, "The simple economics of optimal auctions", *J. Political Econ.*
  97(5) (1989), 1060–1090, §III (revenue curves).
* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, (4.10)
  (the revenue identity).
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

/-- **Supergradient of a concave function on a closed interval.** A function concave on
`[a, b]` has, at every interior point `q ∈ (a, b)`, a slope `λ` with `R x ≤ R q + λ (x - q)` for
all `x ∈ [a, b]`. -/
theorem _root_.ConcaveOn.exists_le_add_mul {R : ℝ → ℝ} {a b : ℝ} (hR : ConcaveOn ℝ (Icc a b) R)
    {q : ℝ} (hq : q ∈ Ioo a b) :
    ∃ l : ℝ, ∀ x ∈ Icc a b, R x ≤ R q + l * (x - q) := by
  set T : Set ℝ := (fun x => (R q - R x) / (q - x)) '' Ico a q with hT
  have hq' : q ∈ Icc a b := Ioo_subset_Icc_self hq
  have h1 : b ∈ Icc a b := ⟨(hq.1.trans hq.2).le, le_rfl⟩
  have hTne : T.Nonempty := ⟨_, a, ⟨le_rfl, hq.1⟩, rfl⟩
  have hTbdd : BddBelow T := by
    refine ⟨(R b - R q) / (b - q), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hR.slope_anti_adjacent ⟨hx.1, hx.2.le.trans hq'.2⟩ h1 hx.2 hq.2
  refine ⟨sInf T, fun x hx => ?_⟩
  rcases lt_trichotomy x q with hxq | rfl | hqx
  · have hle : sInf T ≤ (R q - R x) / (q - x) := csInf_le hTbdd ⟨x, ⟨hx.1, hxq⟩, rfl⟩
    have hpos : 0 < q - x := sub_pos.2 hxq
    rw [le_div_iff₀ hpos] at hle
    nlinarith
  · simp
  · have hle : (R x - R q) / (x - q) ≤ sInf T := by
      refine le_csInf hTne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hR.slope_anti_adjacent ⟨hy.1, hy.2.le.trans hq'.2⟩ hx hy.2 hqx
    have hpos : 0 < x - q := sub_pos.2 hqx
    rw [div_le_iff₀ hpos] at hle
    linarith

/- An upper set meets `(a, b]` in a set whose integral is a tail integral. -/
private theorem setIntegral_upperSet_le {g : ℝ → ℝ} {a b M : ℝ} {U : Set ℝ}
    (hU : IsUpperSet U) (hM : 0 ≤ M)
    (htail : ∀ c ∈ Icc a b, ∫ t in c..b, g t ≤ M) :
    ∫ t in U ∩ Ioc a b, g t ≤ M := by
  set S := U ∩ Ioc a b with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe, Measure.restrict_empty, integral_zero_measure]; exact hM
  have hbdd : BddBelow S := ⟨a, fun x hx => hx.2.1.le⟩
  set c := sInf S with hc
  have hac : a ≤ c := le_csInf hSne fun x hx => hx.2.1.le
  obtain ⟨x₀, hx₀⟩ := hSne
  have hcb : c ≤ b := (csInf_le hbdd hx₀).trans hx₀.2.2
  have hsub : Ioc c b ⊆ S := by
    intro t ht
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ ht.1
    exact ⟨hU hut.le hu.1, lt_of_le_of_lt hac ht.1, ht.2⟩
  have hdiff : S \ Ioc c b ⊆ {c} := by
    intro x hx
    have hcx : c ≤ x := csInf_le hbdd hx.1
    have hxb : x ≤ b := hx.1.2.2
    have : ¬ (c < x) := fun h => hx.2 ⟨h, hxb⟩
    exact le_antisymm (not_lt.1 this) hcx
  have hae : S =ᵐ[volume] Ioc c b := by
    refine ae_eq_set.2 ⟨measure_mono_null hdiff (Real.volume_singleton), ?_⟩
    rw [sdiff_eq_empty.2 hsub, measure_empty]
  rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hcb]
  exact htail c ⟨hac, hcb⟩

/-- **Layer-cake bound for monotone weights.** Let `Q` be monotone on `[a, b]` with values in
`[0, 1]`, and let `g` be integrable on `(a, b]` with every tail integral `∫_c^b g`, `c ∈ [a, b]`,
at most `M`. Then `∫_a^b g Q ≤ M`. The tail at `c = b` is `0`, so `M ≥ 0`; this is derived here. -/
theorem integral_mul_le_of_monotoneOn {g Q : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Ioc a b)) (hQ : MonotoneOn Q (Icc a b))
    (hQ01 : ∀ t ∈ Icc a b, Q t ∈ Icc (0 : ℝ) 1)
    (htail : ∀ c ∈ Icc a b, ∫ t in c..b, g t ≤ M) :
    ∫ t in a..b, g t * Q t ≤ M := by
  -- The tail at `c = b` vanishes, so `0 ≤ M`.
  have hM : 0 ≤ M := by simpa using htail b ⟨hab, le_rfl⟩
  set Qt : ℝ → ℝ := fun x => Q (projIcc a b hab x) with hQt
  have hQtm : Monotone Qt := fun x y hxy =>
    hQ (projIcc a b hab x).2 (projIcc a b hab y).2 (monotone_projIcc hab hxy)
  have hQeq : EqOn Q Qt (Icc a b) := fun x hx => by simp [hQt, projIcc_of_mem hab hx]
  have hQt01 : ∀ x, Qt x ∈ Icc (0 : ℝ) 1 := fun x => hQ01 _ (projIcc a b hab x).2
  set μ : Measure ℝ := volume.restrict (Ioc a b) with hμ
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  set E : Set (ℝ × ℝ) := {p | p.2 < Qt p.1} with hE
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_snd (hQtm.measurable.comp measurable_fst)
  set F : ℝ × ℝ → ℝ := E.indicator fun p => g p.1 with hF
  have hFi : Integrable F (μ.prod ν) := (hg.comp_fst ν).indicator hEm
  -- step 1: replace `Q` by its monotone extension
  have h1 : ∫ t in a..b, g t * Q t = ∫ t, g t * Qt t ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      rw [hQeq (Ioc_subset_Icc_self ht)]
  -- step 2: each weight is the length of a sublevel interval
  have h2 : ∀ t, g t * Qt t = ∫ s, F (t, s) ∂ν := by
    intro t
    have hfun : (fun s => F (t, s)) = (Iio (Qt t)).indicator fun _ => g t := by
      funext s; simp [hF, hE, Set.indicator, mem_Iio]
    rw [hfun, integral_indicator_const _ measurableSet_Iio, hν,
      measureReal_restrict_apply measurableSet_Iio]
    have hset : Iio (Qt t) ∩ Ioc (0 : ℝ) 1 = Ioo 0 (Qt t) := by
      ext s
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans (hQt01 t).2⟩
    rw [hset, Real.volume_real_Ioo_of_le (hQt01 t).1, sub_zero, smul_eq_mul, mul_comm]
  -- step 3: exchange the integrals
  have h3 : ∫ t, g t * Qt t ∂μ = ∫ s, ∫ t, F (t, s) ∂μ ∂ν := by
    simp_rw [h2]
    exact integral_integral_swap (f := fun t s => F (t, s)) hFi
  -- step 4: each slice integral is a tail integral
  have h4 : ∀ s, ∫ t, F (t, s) ∂μ ≤ M := by
    intro s
    have hUm : MeasurableSet {t | s < Qt t} := measurableSet_lt measurable_const hQtm.measurable
    have hU : IsUpperSet {t | s < Qt t} := fun x y hxy hx => lt_of_lt_of_le hx (hQtm hxy)
    have hfun : (fun t => F (t, s)) = {t | s < Qt t}.indicator g := by
      funext t; simp [hF, hE, Set.indicator]
    rw [hfun, integral_indicator hUm, hμ, Measure.restrict_restrict hUm]
    exact setIntegral_upperSet_le hU hM htail
  rw [h1, h3]
  calc ∫ s, ∫ t, F (t, s) ∂μ ∂ν ≤ ∫ _s, M ∂ν :=
        integral_mono hFi.integral_prod_right (integrable_const M) h4
    _ = M := by
        rw [integral_const, hν, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_real_Ioc_of_le zero_le_one]
        simp

variable {Q P f : ℝ → ℝ} {a b : ℝ}

/- The distribution function of a continuous density has derivative `f` inside `(a, b)`. -/
private theorem hasDerivAt_cdf (hfc : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ s in a..t, f s) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hfc.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hfc.mono Ioo_subset_Icc_self) x hx)
    (hfc.continuousAt (Icc_mem_nhds hx.1 hx.2))

private theorem continuousOn_cdf (hab : a ≤ b) (hfc : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => ∫ s in a..t, f s) (Icc a b) := by
  have := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn f (uIcc a b) by rw [uIcc_of_le hab]; exact hfc.integrableOn_Icc)
  rwa [uIcc_of_le hab] at this

/-- **Tail integrals of the shifted virtual surplus.** For `c ∈ [a, b]` and any slope `l`,
`∫_c^b (t f t - S t - l f t) dt = c S c - l S c`, where `S t = 1 - ∫_a^t f` and `S b = 0`. -/
theorem integral_virtualSurplus_sub_mul_density (hfc : ContinuousOn f (Icc a b))
    (hf1 : ∫ t in a..b, f t = 1) (l : ℝ) {c : ℝ} (hc : c ∈ Icc a b) :
    ∫ t in c..b, (t * f t - (1 - ∫ s in a..t, f s) - l * f t) =
      c * (1 - ∫ s in a..c, f s) - l * (1 - ∫ s in a..c, f s) := by
  -- `a ≤ b` follows from `c ∈ [a, b]`.
  have hab : a ≤ b := hc.1.trans hc.2
  set F : ℝ → ℝ := fun t => ∫ s in a..t, f s with hF
  have hFc := continuousOn_cdf hab hfc
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
  have hG : ∀ x ∈ Ioo c b, HasDerivAt (fun t => -(t * (1 - F t)) + l * (1 - F t))
      (x * f x - (1 - F x) - l * f x) x := by
    intro x hx
    have hx' : x ∈ Ioo a b := ⟨lt_of_le_of_lt hc.1 hx.1, hx.2⟩
    have hd := hasDerivAt_cdf hfc hx'
    have hS : HasDerivAt (fun t => 1 - F t) (0 - f x) x :=
      HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) hd
    have h1 : HasDerivAt (fun t => -(t * (1 - F t))) (-(1 * (1 - F x) + x * (0 - f x))) x :=
      HasDerivAt.neg (HasDerivAt.mul (hasDerivAt_id x) hS)
    have h2 : HasDerivAt (fun t => l * (1 - F t)) (l * (0 - f x)) x :=
      HasDerivAt.const_mul l hS
    convert HasDerivAt.add h1 h2 using 1
    ring
  have hcont : ContinuousOn (fun t => -(t * (1 - F t)) + l * (1 - F t)) (Icc c b) :=
    ((continuousOn_id.mul (continuousOn_const.sub (hFc.mono hsub))).neg).add
      (continuousOn_const.mul (continuousOn_const.sub (hFc.mono hsub)))
  have hint : IntervalIntegrable (fun t => t * f t - (1 - F t) - l * f t) volume c b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hc.2]
    exact ((continuousOn_id.mul (hfc.mono hsub)).sub
      (continuousOn_const.sub (hFc.mono hsub))).sub (continuousOn_const.mul (hfc.mono hsub))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2 hcont hG hint]
  have hFb : F b = 1 := hf1
  simp only [hFb, sub_self, mul_zero, neg_zero, zero_add]
  ring

/-- **Single-bidder revenue bound by a concave revenue-curve majorant.** Let the value have a
continuous positive density `f` on `[a, b]` with `∫_a^b f = 1`, and write
`S v = 1 - ∫_a^v f`. Let `(Q, P)` be incentive compatible on `[a, b]` with `0 ≤ Q ≤ 1` and
`U a ≥ 0` (interim individual rationality of the lowest type). If `R` is concave on `[0, 1]`
with `R 0 ≥ 0` and `v * S v ≤ R (S v)` for every price `v ∈ [a, b]`, then the expected payment
is at most `R` at the ex ante sale probability: `∫_a^b P f ≤ R (∫_a^b Q f)`. This majorant form
is derived here from Myerson's revenue identity (1981, (4.10)); it is not stated in the
sources. -/
theorem integral_payment_mul_density_le_of_concave (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfpos : ∀ t ∈ Icc a b, 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1) (h : IsIncentiveCompatibleOn Q P a b)
    (hQ : ∀ t ∈ Icc a b, Q t ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ truthfulUtility Q P a)
    {R : ℝ → ℝ} (hR : ConcaveOn ℝ (Icc 0 1) R) (hR0 : 0 ≤ R 0)
    (hRv : ∀ v ∈ Icc a b, v * (1 - ∫ s in a..v, f s) ≤ R (1 - ∫ s in a..v, f s)) :
    ∫ t in a..b, P t * f t ≤ R (∫ t in a..b, Q t * f t) := by
  have hle := hab.le
  set F : ℝ → ℝ := fun t => ∫ s in a..t, f s with hF
  have hFc : ContinuousOn F (Icc a b) := continuousOn_cdf hle hfc
  set q := ∫ t in a..b, Q t * f t with hqdef
  set h0 : ℝ → ℝ := fun t => t * f t - (1 - F t) with hh0
  have hh0c : ContinuousOn h0 (Icc a b) :=
    (continuousOn_id.mul hfc).sub (continuousOn_const.sub hFc)
  have hQi : IntervalIntegrable Q volume a b :=
    MonotoneOn.intervalIntegrable (by rw [uIcc_of_le hle]; exact h.allocation_monotoneOn)
  have hQf : IntervalIntegrable (fun t => Q t * f t) volume a b :=
    hQi.mul_continuousOn (by rw [uIcc_of_le hle]; exact hfc)
  have hh0Q : IntervalIntegrable (fun t => h0 t * Q t) volume a b := by
    have := hQi.mul_continuousOn (g := h0) (by rw [uIcc_of_le hle]; exact hh0c)
    exact this.congr fun t _ => mul_comm _ _
  -- the revenue is at most the expected virtual surplus `∫ h0 Q`
  have hrev : ∫ t in a..b, P t * f t ≤ ∫ t in a..b, h0 t * Q t := by
    rw [integral_payment_mul_density hab hfc hfpos hf1 h]
    have : ∫ t in a..b, virtualValue f a b hf1 t * Q t * f t = ∫ t in a..b, h0 t * Q t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hle] at ht
      have e := virtualValue_mul_density (t := t) hf1 (hfpos t ht).ne'
      simp only [hh0, hF]
      rw [← e]; ring
    linarith
  -- the ex ante sale probability is in `[0, 1]`
  have hq0 : 0 ≤ q := intervalIntegral.integral_nonneg hle fun t ht =>
    mul_nonneg (hQ t ht).1 (hfpos t ht).le
  have hq1 : q ≤ 1 := by
    rw [← hf1]
    exact intervalIntegral.integral_mono_on hle hQf (hfc.intervalIntegrable_of_Icc hle)
      fun t ht => mul_le_of_le_one_left (hfpos t ht).le (hQ t ht).2
  have hSmem : ∀ c ∈ Icc a b, 1 - F c ∈ Icc (0 : ℝ) 1 := by
    intro c hc
    have hfa : IntervalIntegrable f volume a c :=
      (hfc.mono (Icc_subset_Icc_right hc.2)).intervalIntegrable_of_Icc hc.1
    have hfcb : IntervalIntegrable f volume c b :=
      (hfc.mono (Icc_subset_Icc_left hc.1)).intervalIntegrable_of_Icc hc.2
    have h0c : 0 ≤ F c := intervalIntegral.integral_nonneg hc.1 fun t ht =>
      (hfpos t ⟨ht.1, ht.2.trans hc.2⟩).le
    have hcb : 0 ≤ ∫ s in c..b, f s := intervalIntegral.integral_nonneg hc.2 fun t ht =>
      (hfpos t ⟨hc.1.trans ht.1, ht.2⟩).le
    have hsplit : F c + ∫ s in c..b, f s = 1 := by
      rw [hF]; simp only; rw [intervalIntegral.integral_add_adjacent_intervals hfa hfcb, hf1]
    constructor <;> linarith
  -- generic step: a slope `l` and a cap `M` on the tails give `∫ h0 Q ≤ M + l q`
  have step : ∀ l M : ℝ, 0 ≤ M → (∀ c ∈ Icc a b, c * (1 - F c) - l * (1 - F c) ≤ M) →
      ∫ t in a..b, h0 t * Q t ≤ M + l * q := by
    intro l M hM hc
    set g : ℝ → ℝ := fun t => h0 t - l * f t with hg
    have hgc : ContinuousOn g (Icc a b) := hh0c.sub (continuousOn_const.mul hfc)
    have hgi : IntegrableOn g (Ioc a b) := hgc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hlayer : ∫ t in a..b, g t * Q t ≤ M :=
      integral_mul_le_of_monotoneOn hle hgi h.allocation_monotoneOn hQ fun c hcm => by
        have := integral_virtualSurplus_sub_mul_density hfc hf1 l hcm
        simp only [hg, hh0]
        rw [this]; exact hc c hcm
    have hgQ : IntervalIntegrable (fun t => g t * Q t) volume a b := by
      have := hQi.mul_continuousOn (g := g) (by rw [uIcc_of_le hle]; exact hgc)
      exact this.congr fun t _ => mul_comm _ _
    have hsplit : ∫ t in a..b, h0 t * Q t =
        (∫ t in a..b, g t * Q t) + l * ∫ t in a..b, Q t * f t := by
      have hl : IntervalIntegrable (fun x => l * (Q x * f x)) volume a b := hQf.const_mul l
      have hadd : ∫ t in a..b, (g t * Q t + l * (Q t * f t)) =
          (∫ t in a..b, g t * Q t) + ∫ t in a..b, l * (Q t * f t) :=
        intervalIntegral.integral_add hgQ hl
      rw [intervalIntegral.integral_const_mul] at hadd
      rw [← hadd]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hg]; ring
    rw [hsplit, ← hqdef]; linarith
  refine hrev.trans ?_
  rcases eq_or_lt_of_le hq0 with hq | hq
  · -- `q = 0`: the slope `b`
    have := step b (R 0) hR0 fun c hc => by
      have hS := hSmem c hc
      have := mul_nonneg (sub_nonneg.2 hc.2) hS.1
      linarith
    rw [← hq] at this ⊢; linarith
  rcases eq_or_lt_of_le hq1 with hq' | hq'
  · -- `q = 1`: a steep negative slope, from a positive lower bound on the density
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hle⟩ hfc
    set m := f t₀ with hm
    have hmpos : 0 < m := hfpos t₀ ht₀
    have hRa : a ≤ R 1 := by
      have := hRv a ⟨le_rfl, hle⟩
      simp only [intervalIntegral.integral_same, sub_zero, mul_one] at this
      exact this
    set K : ℝ := 1 / m + |a| + |b| with hK
    have hFlow : ∀ c ∈ Icc a b, m * (c - a) ≤ F c := by
      intro c hc
      have := intervalIntegral.integral_mono_on hc.1
        (intervalIntegrable_const : IntervalIntegrable (fun _ => m) volume a c)
        ((hfc.mono (Icc_subset_Icc_right hc.2)).intervalIntegrable_of_Icc hc.1)
        fun t ht => hmin ⟨ht.1, ht.2.trans hc.2⟩
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
    have hR1 : 0 ≤ R 1 + K := by
      have h1m : 0 ≤ 1 / m := by positivity
      rw [hK]; linarith [neg_abs_le a, abs_nonneg b]
    have := step (-K) (R 1 + K) hR1 fun c hc => by
      have hS := hSmem c hc
      have hFc0 : 0 ≤ F c := by linarith [hS.2]
      have hca : c - a ≤ F c / m := by rw [le_div_iff₀ hmpos]; linarith [hFlow c hc]
      have hcabs : -c * F c ≤ (|a| + |b|) * F c := by
        have : -c ≤ |a| + |b| := by
          rcases le_total 0 c with h0 | h0
          · linarith [abs_nonneg a, abs_nonneg b]
          · linarith [hc.1, neg_le_abs a, abs_nonneg b]
        exact mul_le_mul_of_nonneg_right this hFc0
      have hdiv : F c / m = (1 / m) * F c := by ring
      have hKF : K * F c = (1 / m) * F c + (|a| + |b|) * F c := by rw [hK]; ring
      have e : c * (1 - F c) - -K * (1 - F c) = c + K - c * F c - K * F c := by ring
      rw [e]
      linarith
    rw [hq'] at this ⊢; linarith
  · -- interior `q`: a supergradient
    obtain ⟨l, hl⟩ := hR.exists_le_add_mul ⟨hq, hq'⟩
    have hM : 0 ≤ R q - l * q := by
      have := hl 0 ⟨le_rfl, zero_le_one⟩; linarith
    have := step l (R q - l * q) hM fun c hc => by
      have hS := hSmem c hc
      have h1 := hRv c hc
      have h2 := hl _ hS
      simp only [hF] at h1 h2 ⊢
      linarith
    linarith

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
