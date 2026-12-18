/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.OddsCurve.Monopoly

/-! # One DIMINISH step for a buyer with linear odds below the top price

Algorithm 3 (DIMINISH) of Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous
pricing* (arXiv:1811.00763, §5.3) lowers a buyer's potential
`Ψ(p) = ln(1 + p (1 - F(p))/F(p))` by `Δ` at every price `p ∈ (0, ū]`, where
`F(p) = Pr[value < p]` is the left-continuous CDF (a buyer accepts a price equal to the value).
In odds coordinates `Y = F/(1 - F)` the update is `Ȳ(p) = p Y(p)/(d p - c Y(p))` with
`d = e^{-Δ}` and `c = 1 - e^{-Δ}` (`topOdds`). The formula is algebra valid wherever `p > 0`
and `d p - c Y(p) > 0`; the algorithm applies it only for `0 < p ≤ ū`, with `Δ = Δ_i` the
decrement assigned to the buyer.

This file treats one conditional specialization, not the general step of the source. The
buyer's revenue curve `r` is continuous and concave with `r(0) = 0`, and its odds are linear,
`odds r p = p/λ`, on `(0, U]` for a price `U > 1`; nothing is assumed or concluded about prices
above `U` for `r`. The new buyer is the curve `r̄ = curveOfOdds U Ȳ` built from the updated odds
on `(0, U)` (`OddsCurve.Construction`); its law has no mass above `U` and an atom
`q̄ = 1/(1 + Ȳ(U))` at `U`, where `Ȳ(U)` is the value of the formula at `U` and also the limit
of `Ȳ` from the left. The step needs a positive residual potential at the top,
`e^{-Δ} λ - (1 - e^{-Δ}) > 0`, that is `Δ < ln(1 + λ) = Ψ(U)`.

* `diminishTop_data`: `r̄` is a continuous concave revenue curve with `r̄(0) = 0`; `q̄`
  maximizes it with `r̄(q̄) = U q̄` (so `U` is a monopoly price of `r̄`, by `isMonopoly_iff`;
  see the tests); `Pr_r̄[value ≥ U] = q̄`; the left CDF at `U` is updated as Algorithm 3
  prescribes, in odds, closed and potential form; `q̄ ≤ Pr_r[value ≥ U]` (the source's
  Lemma 16(2) gives `q̄_i ≤ q_i` at the unchanged monopoly price `v̄_i = v_i`; here the old
  quantile is taken at the specified `U`, which need not be the old monopoly
  price); the right slope of `r̄` is at least `1` on `(0, q̄)` (constraint (C1)) and at
  most `γ` on `(0, 1)` whenever `U ≤ γ`.
* `topOdds_eq_zero_of_residual_eq_zero`: at zero residual (`e^{-Δ} λ = 1 - e^{-Δ}`) the source
  removes the buyer (`F̄ = 1` on `(0, ū]`); the totalized formula `topOdds` divides by zero there
  and evaluates to `0` on `(0, U]`. This is a statement about the formula only, not about a
  value law.
* Helpers: `odds_eq_left`, `curveOfOdds_congr`, `oddsData_linear`, `rightSlope_le_of_le_mul`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.JQTopAtom

open RevenueCurveLaw OddsCurve

/-- **The DIMINISH update in odds.** `topOdds c d p Y = p Y/(d p - c Y)`: with `d = e^{-Δ}`,
`c = 1 - e^{-Δ}` and `Y` the odds `F/(1 - F)` of the left CDF at `p`, the odds after lowering the
potential at `p` by `Δ` when `p > 0`, `0 < F < 1` and `d p - c Y > 0`. At a zero denominator
Lean's total division instead gives `0`; this does not realize a potential update.

Algorithm 3 of Jin et al. sets `Ψ̄_i(p) = Ψ_i(p) - Δ_i` for `0 < p ≤ ū`, with `Δ_i` the
decrement assigned to that buyer. Here `p > 0` and a positive denominator suffice for the
algebra; they do not make a price above the new support cutoff `ū` part of Algorithm 3.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, Algorithm 3. This is its
pointwise odds formula, extended by total division. -/
noncomputable def topOdds (c d : ℝ) (p Y : ℝ) : ℝ := p * Y / (d * p - c * Y)

/-- **Odds from the left CDF.** For every revenue curve `r` and price `p`,
`odds r p = F(p)/(1 - F(p))` with `F(p) = Pr[value < p]` under the value law of `r` (both sides
with total division). -/
theorem odds_eq_left {r : ℝ → ℝ} (p : ℝ) :
    odds r p = (valueLaw r).real (Iio p) / (1 - (valueLaw r).real (Iio p)) := by
  rw [odds, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]

/-- **The curve of odds depends only on the open interior.** If `Y₁ = Y₂` on `(0, U)`, then
`curveOfOdds U Y₁ = curveOfOdds U Y₂`. -/
theorem curveOfOdds_congr {U : ℝ} {Y₁ Y₂ : ℝ → ℝ} (h : EqOn Y₁ Y₂ (Ioo 0 U)) :
    curveOfOdds U Y₁ = curveOfOdds U Y₂ := by
  funext q
  unfold curveOfOdds
  congr 2
  ext p
  simp only [admissible, mem_ofPred_eq, mem_Ico, extOdds]
  constructor <;> rintro ⟨⟨hp0, hpU⟩, hq⟩ <;> refine ⟨⟨hp0, hpU⟩, ?_⟩ <;>
    rcases eq_or_lt_of_le hp0 with h0 | h0
  · simp only [← h0, le_refl, ↓reduceIte] at hq ⊢; exact hq
  · simp only [not_le.2 h0, ↓reduceIte] at hq ⊢; rwa [← h ⟨h0, hpU⟩]
  · simp only [← h0, le_refl, ↓reduceIte] at hq ⊢; exact hq
  · simp only [not_le.2 h0, ↓reduceIte] at hq ⊢; rwa [h ⟨h0, hpU⟩]

/-- **Linear odds are admissible.** For `U > 0` and `μ > 0`, `p ↦ p/μ` satisfies `OddsData U`. -/
theorem oddsData_linear {U μ : ℝ} (hU : 0 < U) (hμ : 0 < μ) : OddsData U fun p => p / μ where
  pos := hU
  nonneg := fun p hp => div_nonneg hp.1.le hμ.le
  mono := fun x _ y _ hxy => div_le_div_of_nonneg_right hxy hμ.le
  convex := ⟨convex_Ioo 0 U, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]; field_simp)⟩
  lim_zero := by
    have : Tendsto (fun p : ℝ => p / μ) (𝓝 0) (𝓝 (0 / μ)) := (continuous_id.div_const _).tendsto 0
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- **A cap on the right slope.** If `r` is concave on `[0, 1]`, `r(0) = 0` and `r(x) ≤ x U` on
`[0, 1]`, then `∂₊r(u) ≤ U` for every `u ∈ (0, 1)`. -/
theorem rightSlope_le_of_le_mul {r : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hr0 : r 0 = 0)
    {U : ℝ} (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ x * U) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    rightSlope r u ≤ U := by
  have hd : HasDerivWithinAt r (rightSlope r u) (Ioi u) u := by
    have hint : u ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hu
    have := (hr.neg.differentiableWithinAt_Ioi_of_mem_interior hint).neg
    simp only [neg_neg] at this
    exact this.hasDerivWithinAt
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 hd)
  rw [show Ioi u \ {u} = Ioi u by
    ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne'⟩⟩] at hslope
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hu.2] with t ht
  -- `slope r u t ≤ slope r 0 u = r u / u ≤ U`
  have h3 := hr.slope_anti_adjacent (x := 0) (y := u) (z := t) ⟨le_rfl, zero_le_one⟩
    ⟨(hu.1.trans ht.1).le, ht.2.le⟩ hu.1 ht.1
  have h4 : (r u - r 0) / (u - 0) ≤ U := by
    rw [hr0, sub_zero, sub_zero, div_le_iff₀ hu.1]
    have := hcap u ⟨hu.1.le, hu.2.le⟩
    linarith
  rw [slope_def_field]
  exact h3.trans h4

/-- **One DIMINISH step for linear odds below the top.** Let `r` be continuous and concave on
`[0, 1]` with `r(0) = 0`, `1 < U ≤ γ`, `λ > 0`, `Δ ≥ 0` with positive residual
`e^{-Δ} λ - (1 - e^{-Δ}) > 0`, and `odds r p = p/λ` for `p ∈ (0, U]`. Let
`Ȳ(p) = topOdds (1 - e^{-Δ}) e^{-Δ} p (odds r p)`, `r̄ = curveOfOdds U Ȳ`, `q̄ = 1/(1 + Ȳ(U))`,
`F = Pr_r[value < U]` and `F̄ = Pr_r̄[value < U]`. Then `r̄` is concave and continuous on `[0, 1]`
with `r̄(0) = 0`; `q̄ ∈ [0, 1]` maximizes `r̄` and `r̄(q̄) = U q̄`; `Pr_r̄[value ≥ U] = q̄`;
`F̄/(1 - F̄) = U Y/(e^{-Δ} U - (1 - e^{-Δ}) Y)` with `Y = odds r U`;
`F̄ = U F/(U e^{-Δ} + (U - 1) F (1 - e^{-Δ}))`; `1 + U/Ȳ(U) = e^{-Δ} (1 + U/Y)`;
`q̄ ≤ sellQuantile r U`; `1 ≤ ∂₊r̄` on `(0, q̄)`; and `∂₊r̄ ≤ γ` on `(0, 1)`.
Linear odds through `U` are a hypothesis, not a conclusion about the support of the old law.
In particular the theorem does not say its old sales above `U` are zero.

Lemma 16(2) of Jin et al. gives `q̄_i ≤ q_i` at the unchanged monopoly price `v̄_i = v_i`.
Here the old quantile is taken at the specified `U`, which need not be the old monopoly price.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, Algorithm 3 and Lemma 16(2). -/
theorem diminishTop_data {r : ℝ → ℝ} {lam U γ D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hU1 : 1 < U) (hUγ : U ≤ γ) (hlam : 0 < lam) (hD0 : 0 ≤ D)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hlin : ∀ p ∈ Ioc 0 U, odds r p = p / lam) :
    let Yb := fun p => topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (odds r p)
    let rb := curveOfOdds U Yb
    let qb := 1 / (1 + Yb U)
    let F := (valueLaw r).real (Iio U)
    let Fb := (valueLaw rb).real (Iio U)
    ConcaveOn ℝ (Icc 0 1) rb ∧ ContinuousOn rb (Icc 0 1) ∧ rb 0 = 0 ∧
      qb ∈ Icc (0 : ℝ) 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, rb x ≤ rb qb) ∧ rb qb = U * qb ∧
      sellQuantile rb U = qb ∧ (valueLaw rb).real (Ici U) = qb ∧
      Fb / (1 - Fb) = U * odds r U / (Real.exp (-D) * U - (1 - Real.exp (-D)) * odds r U) ∧
      Fb = U * F / (U * Real.exp (-D) + (U - 1) * F * (1 - Real.exp (-D))) ∧
      1 + U / Yb U = Real.exp (-D) * (1 + U / odds r U) ∧
      qb ≤ sellQuantile r U ∧
      (∀ u ∈ Ioo 0 qb, 1 ≤ rightSlope rb u) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, rightSlope rb u ≤ γ) := by
  intro Yb rb qb F Fb
  set d := Real.exp (-D) with hdd
  set c := 1 - d with hcc
  have hd0 : 0 < d := Real.exp_pos _
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set μ := d * lam - c with hμ
  have hU : 0 < U := by linarith
  -- the new odds are `p/μ` on `(0, U]`
  have hYb : ∀ p ∈ Ioc 0 U, Yb p = p / μ := by
    intro p hp
    simp only [Yb, topOdds, hlin p hp]
    have hlp : 0 < p / lam := div_pos hp.1 hlam
    have : d * p - c * (p / lam) = p * μ / lam := by simp only [μ]; field_simp
    rw [this]
    field_simp
  have hcurve : rb = curveOfOdds U fun p => p / μ :=
    curveOfOdds_congr fun p hp => hYb p ⟨hp.1, hp.2.le⟩
  have hOD := oddsData_linear hU hl
  have hlimL : Tendsto (fun p : ℝ => p / μ) (𝓝[<] U) (𝓝 (U / μ)) :=
    ((continuous_id.div_const _).tendsto U).mono_left nhdsWithin_le_nhds
  have hYbU : Yb U = U / μ := hYb U ⟨hU, le_rfl⟩
  -- monopoly at the top: `p/(1 + p/μ)` increases
  have hmax : ∀ p ∈ Ioo 0 U, p / (1 + p / μ) ≤ U / (1 + U / μ) := by
    intro p hp
    rw [div_le_div_iff₀ (by have := div_pos hp.1 hl; linarith)
      (by have := div_pos hU hl; linarith)]
    have e1 : p * (1 + U / μ) = p + U * (p / μ) := by ring
    have e2 : U * (1 + p / μ) = U + U * (p / μ) := by ring
    rw [e1, e2]
    linarith [hp.2]
  obtain ⟨hqb, hmx, hrv⟩ := hOD.curve_max_of_odds ⟨hU, le_rfl⟩ hmax (fun _ => hlimL)
  have hqbeq : qb = 1 / (1 + U / μ) := by simp only [qb, hYbU]
  have hsell : sellQuantile rb U = qb := by
    rw [hcurve, hOD.sellQuantile_curve_top_of_tendsto hlimL, hqbeq]
  have hFb : Fb = (U / μ) / (1 + U / μ) := by
    simp only [Fb]; rw [hcurve, hOD.valueLaw_real_Iio_curve_top hlimL]
  -- the old buyer at `U`
  have hYU : odds r U = U / lam := hlin U ⟨hU, le_rfl⟩
  have hFodds : F / (1 - F) = U / lam := by rw [← hYU, odds_eq_left]
  have hF1 : F < 1 := by
    by_contra h
    push Not at h
    have hF1' : F = 1 := le_antisymm measureReal_le_one h
    rw [hF1', sub_self, div_zero] at hFodds
    have := div_pos hU hlam
    linarith
  have hFval : F = U / (U + lam) := by
    have h1 : 0 < 1 - F := by linarith
    rw [div_eq_iff h1.ne'] at hFodds
    rw [eq_div_iff (by linarith : U + lam ≠ 0)]
    field_simp at hFodds
    linarith
  have hsellr : sellQuantile r U = lam / (U + lam) := by
    have := valueLaw_real_Iio hr hc hr0.ge U
    simp only [F] at hFval
    rw [hFval] at this
    have hpos : U + lam ≠ 0 := by linarith
    field_simp at this ⊢
    linarith
  refine ⟨hcurve ▸ hOD.concaveOn_curve, hcurve ▸ hOD.continuousOn_curve,
    hcurve ▸ hOD.curve_zero, hqbeq ▸ hqb, ?_, ?_, hsell, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hcurve, hqbeq]; exact hmx x hx
  · rw [hcurve, hqbeq]; exact hrv
  · rw [valueLaw_real_Ici (hcurve ▸ hOD.concaveOn_curve) (hcurve ▸ hOD.continuousOn_curve)
      (hcurve ▸ hOD.curve_zero).ge, hsell]
  · have hμU : 0 < U / μ := div_pos hU hl
    have h1 : Fb / (1 - Fb) = U / μ := by
      rw [hFb]
      have : 1 - U / μ / (1 + U / μ) = 1 / (1 + U / μ) := by field_simp; ring
      rw [this, div_div_div_cancel_right₀ (by linarith)]
      simp
    have h2 : U * odds r U / (d * U - c * odds r U) = U / μ := by
      rw [hYU]
      have : d * U - c * (U / lam) = U * μ / lam := by simp only [μ]; field_simp
      rw [this]
      field_simp
    rw [h1, h2]
  · have hμ' : μ ≠ 0 := hl.ne'
    have hμU : μ + U ≠ 0 := by linarith
    have hL : Fb = U / (μ + U) := by rw [hFb]; field_simp
    have hR : U * F / (U * d + (U - 1) * F * c) = U / (μ + U) := by
      rw [hFval]
      have hUl : U + lam ≠ 0 := by linarith
      have e : U * (U / (U + lam)) / (U * d + (U - 1) * (U / (U + lam)) * c) =
          U * U / (U * d * (U + lam) + (U - 1) * U * c) := by
        field_simp
      rw [e]
      have e2 : U * d * (U + lam) + (U - 1) * U * c = U * (μ + U) := by
        simp only [μ, c]; ring
      rw [e2]
      field_simp
    rw [hL, hR]
  · rw [hYbU, hYU]
    have e1 : U / (U / μ) = μ := by field_simp
    have e2 : U / (U / lam) = lam := by field_simp
    rw [e1, e2]
    simp only [μ, c]
    ring
  · rw [hqbeq, hsellr]
    have hμle : μ ≤ lam := by simp only [μ, c]; nlinarith
    have e : 1 / (1 + U / μ) = μ / (μ + U) := by field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · -- on `[0, q̄]` the curve is `U q`
    have hrb := hcurve ▸ hOD.concaveOn_curve
    have hrb0 : rb 0 = 0 := hcurve ▸ hOD.curve_zero
    have hcap : ∀ x ∈ Icc (0 : ℝ) 1, rb x ≤ x * U := fun x hx => hcurve ▸ hOD.curve_le_mul hx
    have hqb' : qb ∈ Icc (0 : ℝ) 1 := hqbeq ▸ hqb
    have hrvq : rb qb = U * qb := by rw [hcurve, hqbeq]; exact hrv
    have hlinb : ∀ x ∈ Icc 0 qb, rb x = U * x := by
      intro x hx
      refine le_antisymm (by linarith [hcap x ⟨hx.1, hx.2.trans hqb'.2⟩]) ?_
      rcases eq_or_lt_of_le hqb'.1 with h0 | h0
      · have : x = 0 := le_antisymm (h0 ▸ hx.2) hx.1
        rw [this, hrb0, mul_zero]
      -- concavity between `0` and `q̄`
      have hconc := hrb.2 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) hqb'
        (show 0 ≤ 1 - x / qb by rw [sub_nonneg, div_le_one h0]; exact hx.2)
        (div_nonneg hx.1 h0.le) (by ring : 1 - x / qb + x / qb = 1)
      simp only [smul_eq_mul, mul_zero, zero_add] at hconc
      rw [div_mul_cancel₀ _ h0.ne', hrb0, mul_zero, zero_add, hrvq] at hconc
      have : x / qb * (U * qb) = U * x := by field_simp
      linarith
    intro u hu
    have hu1 : u < 1 := hu.2.trans_le hqb'.2
    have hev : rb =ᶠ[𝓝[Ioi u] u] fun x => U * x := by
      filter_upwards [Ioo_mem_nhdsGT hu.2] with x hx
      exact hlinb x ⟨(hu.1.trans hx.1).le, hx.2.le⟩
    have hderiv : rightSlope rb u = U := by
      unfold rightSlope
      rw [hev.derivWithin_eq (hlinb u ⟨hu.1.le, hu.2.le⟩)]
      exact ((hasDerivAt_id u).const_mul U).hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ioi u) |>.trans (by simp)
    rw [hderiv]; exact hU1.le
  · intro u hu
    have hcap : ∀ x ∈ Icc (0 : ℝ) 1, rb x ≤ x * U := fun x hx => hcurve ▸ hOD.curve_le_mul hx
    exact (rightSlope_le_of_le_mul (hcurve ▸ hOD.concaveOn_curve) (hcurve ▸ hOD.curve_zero)
      hcap hu).trans hUγ

/-! ### The vanishing subcase -/

/-- **The totalized update at zero residual.** If `λ > 0` and `e^{-Δ} λ = 1 - e^{-Δ}`, then
`topOdds (1 - e^{-Δ}) e^{-Δ} p (p/λ) = 0` for every `p ∈ (0, U]`: the denominator vanishes and
Lean's division by zero returns `0`. This is a fact about the formula only; it does not describe
the buyer after the step in the paper's vanishing case.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, proof of Lemma 17, Case II.
There the buyer's potential is exhausted and it is removed; a zero from division by zero is not
that operation. -/
theorem topOdds_eq_zero_of_residual_eq_zero {lam U D : ℝ} (hlam : 0 < lam)
    (hvan : Real.exp (-D) * lam - (1 - Real.exp (-D)) = 0) :
    ∀ p ∈ Ioc 0 U, topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (p / lam) = 0 := by
  intro p hp
  have : Real.exp (-D) * p - (1 - Real.exp (-D)) * (p / lam) = 0 := by
    have : Real.exp (-D) * p - (1 - Real.exp (-D)) * (p / lam) =
        p / lam * (Real.exp (-D) * lam - (1 - Real.exp (-D))) := by field_simp
    rw [this, hvan, mul_zero]
  simp only [topOdds, this, div_zero]

end MathlibExt.GameTheory.MechanismDesign.JQTopAtom
