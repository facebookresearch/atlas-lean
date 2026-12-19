/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Domains.Economics.ProfessionalManager

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Founder management and monitoring

`MathlibExt.Economics.FamilyFirmsWanted.familyPayoff` and
`MathlibExt.Economics.FamilyFirmsWanted.familyWelfare` describe family management.
`MathlibExt.Economics.FamilyFirmsWanted.monitoringPayoff` and
`MathlibExt.Economics.FamilyFirmsWanted.cappedMonitoringPayoff` describe the founder's
monitoring objectives.

## Main results

`MathlibExt.Economics.FamilyFirmsWanted.founderManagement_payoffs_and_monitoring`
proves payoff identities, participation, concavity, and clipped monitoring optimality for
retained shares and diversion caps in `[0, 1]`, positive monitoring cost, net professional
revenue exceeding family revenue, and `vM / k + c / vM < 1`. Monitoring feasibility and
optimality are conditional on nonnegative professional revenue. The proof uses quadratic
payoff differences and separates monitoring below and above the cap. The private lemmas
`MathlibExt.Economics.FamilyFirmsWanted.monitoring_le_optimum` and
`MathlibExt.Economics.FamilyFirmsWanted.monitoring_le_cap` supply the quadratic comparisons.

Source: M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", Journal of Finance
58(5):2167–2201 (2003), doi:10.1111/1540-6261.00601. Locators refer to the authors'
accepted manuscript, LSE Research Online eprint 69549, http://eprints.lse.ac.uk/69549/:
Section I, pp. 6–10 (timing, Assumption 1, diversion and monitoring), and Section
II.A–B, pp. 12–16 (welfare, participation, monitoring choice and Assumption 2).
-/

@[expose] public section

namespace MathlibExt.Economics.FamilyFirmsWanted

/-- The family's retained dividends and diverted benefits at date 3. -/
def familyPayoff (α vF φ : ℝ) : ℝ :=
  α * (1 - φ) * vF + φ * vF

/-- Family welfare, including the fair-value share sale and the amenity `B`. -/
def familyWelfare (α vF B φ : ℝ) : ℝ :=
  familyPayoff α vF φ + (1 - α) * (1 - φ) * vF + B

/-- The founder's date-2 objective: his share `α` of the dividends `(1 - w - φbar + m) * vM`,
less the monitoring cost `k * m ^ 2 / 2` (defined for every real `m`; the model uses
`m ∈ [0, φbar]`). -/
noncomputable def monitoringPayoff (α vM k w φbar m : ℝ) : ℝ :=
  α * (1 - w - φbar + m) * vM - k * m ^ 2 / 2

/-- The date-2 objective with monitoring's effect capped at `φbar`:
`α * (1 - w - φbar + min m φbar) * vM - k * m ^ 2 / 2` (the cost is not capped). -/
noncomputable def cappedMonitoringPayoff (α vM k w φbar m : ℝ) : ℝ :=
  α * (1 - w - φbar + min m φbar) * vM - k * m ^ 2 / 2

private theorem monitoring_le_optimum (α vM k w φbar m : ℝ) (hk : 0 < k) :
    monitoringPayoff α vM k w φbar m ≤
      monitoringPayoff α vM k w φbar (α * vM / k) := by
  have ht : α * vM / k * k = α * vM := div_mul_cancel₀ _ hk.ne'
  have hgap : monitoringPayoff α vM k w φbar (α * vM / k) -
      monitoringPayoff α vM k w φbar m = k / 2 * (m - α * vM / k) ^ 2 := by
    unfold monitoringPayoff
    nlinarith [congrArg (fun x : ℝ => x * m) ht,
      congrArg (fun x : ℝ => x * (α * vM / k)) ht]
  have hnonneg := mul_nonneg (div_nonneg hk.le (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg (m - α * vM / k))
  linarith

private theorem monitoring_le_cap (α vM k w φbar m : ℝ) (hk : 0 < k)
    (hm : m ≤ φbar) (hcap : φbar ≤ α * vM / k) :
    monitoringPayoff α vM k w φbar m ≤ monitoringPayoff α vM k w φbar φbar := by
  have ht : α * vM / k * k = α * vM := div_mul_cancel₀ _ hk.ne'
  have hbound := mul_le_mul_of_nonneg_right hcap hk.le
  have hfactor : 0 ≤ α * vM - k / 2 * (φbar + m) := by
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hm)]
  have hnonneg := mul_nonneg (sub_nonneg.mpr hm) hfactor
  have hgap : monitoringPayoff α vM k w φbar φbar -
      monitoringPayoff α vM k w φbar m =
        (φbar - m) * (α * vM - k / 2 * (φbar + m)) := by
    unfold monitoringPayoff
    ring
  linarith

/-- **The founder's family-or-professional management model and monitoring choice.**
At date 0 the founder chooses the management regime, retains `α ∈ [0, 1]`, and sells
`1 - α` to dispersed risk-neutral shareholders at fair value. Family management has
revenue `vF`, amenity `B`, and outside option zero. Professional management has revenue
`vM`; its manager holds no shares, receives wage `w * vM`, and has outside utility `c`
net of any management amenity. Net professional revenue exceeds family revenue.

The controller diverts `φ * v`, leaving `(1 - φ) * v` for shareholders, with
`φ ∈ [0, φbar]` and `φbar ∈ [0, 1]`. A lower cap protects a larger revenue fraction.
Under professional management the founder chooses monitoring at date 2, at cost
`k * m ^ 2 / 2` with `k > 0`, reducing the manager's private benefits by `m * vM`; the founder
receives none of those private benefits. The manager accepts at date 1 exactly when
his date-3 payoff at the cap reaches `c`.

Family welfare includes retained dividends, diversion, sale proceeds, and `B`.
Professional welfare includes retained dividends and sale proceeds, less monitoring
cost, subject to participation. The date-2 objective counts only the retained block.
Monitoring beyond `φbar` cannot increase protected revenue. The uncapped quadratic
is concave; when `vM ≥ 0`, its maximizer is `α * vM / k ≥ 0`, and the feasible choice
is `min φbar (α * vM / k)`. Feasibility is stated separately from `IsMaxOn`.
The restriction `vM / k + c / vM < 1` is retained verbatim; division has Lean's usual
totalized meaning, and no additional assumption that `vM` is positive is imposed.

Source: M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", Journal of Finance
58(5):2167–2201 (2003), doi:10.1111/1540-6261.00601. Locators refer to the authors'
accepted manuscript, LSE Research Online eprint 69549, http://eprints.lse.ac.uk/69549/:
Section I, pp. 6–10 (timing, Assumption 1, diversion and monitoring), and Section
II.A–B, pp. 12–16 (welfare, participation, monitoring choice and Assumption 2). -/
public theorem founderManagement_payoffs_and_monitoring
    (α vF vM B c k w φbar : ℝ)
    (hα : α ∈ Set.Icc 0 1) (hφbar : φbar ∈ Set.Icc 0 1)
    (hk : 0 < k) (hproductive : vF < vM - c)
    (hparameters : vM / k + c / vM < 1) :
    (∀ v φ : ℝ, φ * v + (1 - φ) * v = v) ∧
    (∀ φ₁ φ₂ : ℝ, φ₁ ∈ Set.Icc 0 1 → φ₂ ∈ Set.Icc 0 1 → φ₁ ≤ φ₂ →
      1 - φ₂ ≤ 1 - φ₁) ∧
    (∀ φ ∈ Set.Icc 0 φbar,
      familyPayoff α vF φ = α * vF + (1 - α) * φ * vF ∧
      familyWelfare α vF B φ =
        α * (1 - φ) * vF + φ * vF + (1 - α) * (1 - φ) * vF + B ∧
      familyWelfare α vF B φ = vF + B) ∧
    (∀ φ ∈ Set.Icc 0 φbar, ∀ m ∈ Set.Icc 0 1, m ≤ φ → 0 ≤ vM →
      managerPayoff vM w φ m = w * vM + φ * vM - m * vM) ∧
    (∀ m ∈ Set.Icc 0 φbar,
      (0 ≤ vM → (managerParticipates vM c w φbar m ↔ c ≤ (w + φbar - m) * vM)) ∧
      (managerParticipates vM c w φbar m →
        professionalWelfare vM k w φbar m =
          α * (1 - w - φbar + m) * vM +
            (1 - α) * (1 - w - φbar + m) * vM - k * m ^ 2 / 2) ∧
      cappedMonitoringPayoff α vM k w φbar m = monitoringPayoff α vM k w φbar m) ∧
    (∀ m ∈ Set.Icc φbar 1,
      cappedMonitoringPayoff α vM k w φbar m = α * (1 - w) * vM - k * m ^ 2 / 2) ∧
    ConcaveOn ℝ Set.univ (monitoringPayoff α vM k w φbar) ∧
    (0 ≤ vM →
      0 ≤ α * vM / k ∧
      IsMaxOn (monitoringPayoff α vM k w φbar) Set.univ (α * vM / k) ∧
      min φbar (α * vM / k) ∈ Set.Icc 0 φbar ∧
      min φbar (α * vM / k) ∈ Set.Icc 0 1 ∧
      IsMaxOn (monitoringPayoff α vM k w φbar) (Set.Icc 0 φbar)
        (min φbar (α * vM / k)) ∧
      IsMaxOn (cappedMonitoringPayoff α vM k w φbar) (Set.Icc 0 1)
        (min φbar (α * vM / k)))
 := by
  have _ := hproductive
  have _ := hparameters
  have hbelow (m : ℝ) (hm : m ≤ φbar) :
      cappedMonitoringPayoff α vM k w φbar m = monitoringPayoff α vM k w φbar m := by
    simp only [cappedMonitoringPayoff, monitoringPayoff, min_eq_left hm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v φ
    ring
  · intro φ₁ φ₂ _ _ hφ
    linarith
  · intro φ _
    unfold familyWelfare familyPayoff
    exact ⟨by ring, rfl, by ring⟩
  · intro φ _ m _ _ _
    unfold managerPayoff
    ring
  · intro m hm
    refine ⟨?_, ?_, hbelow m hm.2⟩
    · intro _
      have he : managerPayoff vM w φbar m = (w + φbar - m) * vM := by
        unfold managerPayoff
        ring
      simp only [managerParticipates, he]
    · intro _
      unfold professionalWelfare
      ring
  · intro m hm
    simp only [cappedMonitoringPayoff, min_eq_right hm.1]
    ring
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    have hgap : monitoringPayoff α vM k w φbar (a * x + b * y) -
        (a * monitoringPayoff α vM k w φbar x +
          b * monitoringPayoff α vM k w φbar y) = k / 2 * a * b * (x - y) ^ 2 := by
      rw [hb']
      unfold monitoringPayoff
      ring
    have hnonneg := mul_nonneg
      (mul_nonneg (mul_nonneg (div_nonneg hk.le (by norm_num : (0 : ℝ) ≤ 2)) ha) hb)
      (sq_nonneg (x - y))
    linarith
  · intro hvM
    have ht : 0 ≤ α * vM / k := div_nonneg (mul_nonneg hα.1 hvM) hk.le
    have hfeasible : min φbar (α * vM / k) ∈ Set.Icc 0 φbar :=
      ⟨le_min hφbar.1 ht, min_le_left _ _⟩
    have hmax : IsMaxOn (monitoringPayoff α vM k w φbar) (Set.Icc 0 φbar)
        (min φbar (α * vM / k)) := by
      intro m hm
      rcases le_total φbar (α * vM / k) with hcap | hcap
      · rw [min_eq_left hcap]
        exact monitoring_le_cap α vM k w φbar m hk hm.2 hcap
      · rw [min_eq_right hcap]
        exact monitoring_le_optimum α vM k w φbar m hk
    refine ⟨ht, ?_, hfeasible, ⟨hfeasible.1, hfeasible.2.trans hφbar.2⟩, hmax, ?_⟩
    · intro m _
      exact monitoring_le_optimum α vM k w φbar m hk
    · intro m hm
      change cappedMonitoringPayoff α vM k w φbar m ≤
        cappedMonitoringPayoff α vM k w φbar (min φbar (α * vM / k))
      rw [hbelow _ hfeasible.2]
      rcases le_total m φbar with hcap | hcap
      · rw [hbelow m hcap]
        exact hmax ⟨hm.1, hcap⟩
      · have hsquare : φbar ^ 2 ≤ m ^ 2 := by
          nlinarith [hφbar.1]
        have hcost := mul_le_mul_of_nonneg_left hsquare hk.le
        have hbound : cappedMonitoringPayoff α vM k w φbar m ≤
            monitoringPayoff α vM k w φbar φbar := by
          simp only [cappedMonitoringPayoff, min_eq_right hcap, monitoringPayoff]
          nlinarith
        exact hbound.trans (hmax ⟨hφbar.1, le_rfl⟩)

end MathlibExt.Economics.FamilyFirmsWanted
