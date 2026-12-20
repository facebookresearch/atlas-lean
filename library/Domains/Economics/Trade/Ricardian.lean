/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

/-!
# Ricardian gains from trade (Atlas AP01.T01)

Two goods, one factor (labor). A country needs `a₁` units of labor per unit of
good 1 and `a₂` per unit of good 2, and has `L` units of labor. Its autarky
consumption set is its production possibility set. At a world relative price
`p` (units of good 2 per unit of good 1), a country that specializes completely
in good 1 earns `p * (L / a₁)` in units of good 2; one that specializes in good 2
earns `L / a₂`.

"Gains from trade" here means the textbook statement about consumption
possibilities: trade strictly enlarges the set of bundles a country can consume.
Specializing in good 1 does so exactly when `p` exceeds the autarky opportunity
cost `a₁ / a₂`; specializing in good 2 exactly when `p` is below it. Hence any `p`
strictly between the two autarky prices enlarges both countries' consumption sets
(potential mutual gains). No preferences are modelled, so no claim is made that a
particular consumer's chosen bundle, or utility, strictly improves (a consumer
whose optimum is the specialization corner can be indifferent), and no
market-clearing allocation is constructed.

## References

* D. Ricardo, *On the Principles of Political Economy and Taxation* (1817),
  chapter 7 (comparative advantage).
* P. R. Krugman, M. Obstfeld and M. J. Melitz, *International Economics: Theory
  and Policy*, Pearson, chapter 3 (the one-factor Ricardian model: the world
  relative price lies between the autarky relative prices, and trade enlarges
  each country's consumption possibilities).
-/
@[expose] public section

namespace MathlibExt.Economics.Ricardian

/-- One country of a two-good Ricardian model. -/
structure Country where
  /-- Unit labor requirement of good 1. -/
  a₁ : ℝ
  /-- Unit labor requirement of good 2. -/
  a₂ : ℝ
  /-- Labor endowment. -/
  L : ℝ
  a₁_pos : 0 < a₁
  a₂_pos : 0 < a₂
  L_pos : 0 < L

/-- Autarky relative price of good 1 (its opportunity cost in units of good 2). -/
noncomputable def autarkyPrice (c : Country) : ℝ := c.a₁ / c.a₂

/-- Autarky consumption set = production possibility set:
`{x ≥ 0 | a₁ x₁ + a₂ x₂ ≤ L}`. -/
def autarkySet (c : Country) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ c.a₁ * x.1 + c.a₂ * x.2 ≤ c.L}

/-- Consumption set when the country specializes completely in good 1 and trades
at relative price `p`: `{x ≥ 0 | p x₁ + x₂ ≤ p (L / a₁)}`. -/
noncomputable def specializeGood1Set (c : Country) (p : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ p * x.1 + x.2 ≤ p * (c.L / c.a₁)}

/-- Consumption set when the country specializes completely in good 2 and trades
at relative price `p`: `{x ≥ 0 | p x₁ + x₂ ≤ L / a₂}`. -/
noncomputable def specializeGood2Set (c : Country) (p : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ p * x.1 + x.2 ≤ c.L / c.a₂}

/-- The triangle `{x ≥ 0 | A x₁ + B x₂ ≤ C}` (with `A, B, C > 0`) is strictly contained in the
budget set `{x ≥ 0 | p x₁ + x₂ ≤ D}` (with `p, D > 0`) iff the triangle's axis intercepts `C / A`
and `C / B` are at most the budget set's intercepts `D / p` and `D`, with at least one strictly
smaller. -/
private lemma triangle_ssubset_budgetSet_iff {A B C p D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hp : 0 < p) (hD : 0 < D) :
    {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ A * x.1 + B * x.2 ≤ C} ⊂
        {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ p * x.1 + x.2 ≤ D} ↔
      (C / A ≤ D / p ∧ C / B ≤ D) ∧ (C / A < D / p ∨ C / B < D) := by
  have hCA : A * (C / A) = C := mul_div_cancel₀ C hA.ne'
  have hCB : B * (C / B) = C := mul_div_cancel₀ C hB.ne'
  have hDp : p * (D / p) = D := mul_div_cancel₀ D hp.ne'
  rw [div_le_div_iff₀ hA hp, div_le_iff₀ hB, div_lt_div_iff₀ hA hp, div_lt_iff₀ hB,
    Set.ssubset_def]
  constructor
  · rintro ⟨hsub, hnot⟩
    -- the triangle's vertices `(C / A, 0)` and `(0, C / B)` lie in the budget set
    have h1 : p * (C / A) + 0 ≤ D :=
      (hsub (a := (C / A, 0)) ⟨by positivity, le_rfl, by simp [hCA]⟩).2.2
    have h2 : p * 0 + C / B ≤ D :=
      (hsub (a := (0, C / B)) ⟨le_rfl, by positivity, by simp [hCB]⟩).2.2
    have hle : C * p ≤ D * A ∧ C ≤ D * B := ⟨by nlinarith, by nlinarith⟩
    refine ⟨hle, ?_⟩
    by_contra hcon
    push Not at hcon
    -- with equal intercepts the budget set lies in the triangle
    refine hnot fun x ⟨hx1, hx2, hx⟩ => ⟨hx1, hx2, ?_⟩
    nlinarith
  · rintro ⟨⟨h1, h2⟩, hlt⟩
    refine ⟨fun x ⟨hx1, hx2, hx⟩ => ⟨hx1, hx2, ?_⟩, fun hsub => ?_⟩
    · nlinarith
    -- a vertex of the budget set beyond the triangle's intercept lies outside the triangle
    rcases hlt with h | h
    · have := (hsub (a := (D / p, 0)) ⟨by positivity, le_rfl, by simp [hDp]⟩).2.2
      nlinarith
    · have := (hsub (a := (0, D)) ⟨le_rfl, hD.le, by simp⟩).2.2
      nlinarith

/-- For a country (unit labor requirements `a₁, a₂ > 0`, labor endowment `L > 0`) and a positive
world price, specializing in good 1 strictly enlarges the consumption set iff the world price
exceeds the autarky price. -/
theorem autarkySet_ssubset_specializeGood1Set_iff (c : Country) {p : ℝ} (hp : 0 < p) :
    autarkySet c ⊂ specializeGood1Set c p ↔ autarkyPrice c < p := by
  have ha₁ : 0 < c.a₁ := c.a₁_pos
  have ha₂ : 0 < c.a₂ := c.a₂_pos
  have hL : 0 < c.L := c.L_pos
  refine (triangle_ssubset_budgetSet_iff ha₁ ha₂ hL hp (by positivity)).trans ?_
  -- the `x₁`-intercepts agree, so the `x₂`-intercepts decide
  rw [mul_div_cancel_left₀ _ hp.ne']
  simp only [le_refl, lt_irrefl, true_and, false_or, and_iff_right_of_imp le_of_lt]
  rw [autarkyPrice]
  field_simp

/-- For a country (unit labor requirements `a₁, a₂ > 0`, labor endowment `L > 0`) and a positive
world price, specializing in good 2 strictly enlarges the consumption set iff the world price is
below the autarky price. -/
theorem autarkySet_ssubset_specializeGood2Set_iff (c : Country) {p : ℝ} (hp : 0 < p) :
    autarkySet c ⊂ specializeGood2Set c p ↔ p < autarkyPrice c := by
  have ha₁ : 0 < c.a₁ := c.a₁_pos
  have ha₂ : 0 < c.a₂ := c.a₂_pos
  have hL : 0 < c.L := c.L_pos
  refine (triangle_ssubset_budgetSet_iff ha₁ ha₂ hL hp (by positivity)).trans ?_
  -- the `x₂`-intercepts agree, so the `x₁`-intercepts decide
  simp only [le_refl, lt_irrefl, and_true, or_false, and_iff_right_of_imp le_of_lt]
  rw [autarkyPrice]
  field_simp

/-- **Potential mutual gains from Ricardian trade.** For two countries, each with positive unit
labor requirements and a positive labor endowment: if the world price `p` satisfies
`autarkyPrice H < p < autarkyPrice F`, Home (specializing in good 1) and Foreign (specializing in
good 2) both strictly enlarge their consumption sets. This is an opportunity-set statement, not a
utility comparison. -/
theorem ssubset_specializeSets_of_mem_Ioo (H F : Country) {p : ℝ}
    (hp : p ∈ Set.Ioo (autarkyPrice H) (autarkyPrice F)) :
    autarkySet H ⊂ specializeGood1Set H p ∧ autarkySet F ⊂ specializeGood2Set F p := by
  rw [Set.mem_Ioo] at hp
  have hHpos : 0 < autarkyPrice H := div_pos H.a₁_pos H.a₂_pos
  have hp0 : 0 < p := lt_trans hHpos hp.1
  exact ⟨(autarkySet_ssubset_specializeGood1Set_iff H hp0).mpr hp.1,
    (autarkySet_ssubset_specializeGood2Set_iff F hp0).mpr hp.2⟩

/-- For two countries, each with positive unit labor requirements and a positive labor endowment, a
world price at which both countries' consumption sets strictly enlarge (Home specializing in good 1,
Foreign in good 2) exists iff Home has a comparative advantage in good 1. -/
theorem exists_ssubset_specializeSets_iff (H F : Country) :
    (∃ p, autarkySet H ⊂ specializeGood1Set H p ∧ autarkySet F ⊂ specializeGood2Set F p) ↔
      autarkyPrice H < autarkyPrice F := by
  constructor
  · rintro ⟨p, hH, hF⟩
    have h00 : ((0:ℝ), 0) ∈ autarkySet H := by
      change (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0 ∧ H.a₁ * 0 + H.a₂ * 0 ≤ H.L
      refine ⟨le_rfl, le_rfl, ?_⟩
      simp only [mul_zero, add_zero]
      exact le_of_lt H.L_pos
    have h00' := hH.1 h00
    have h0le' : p * (0:ℝ) + 0 ≤ p * (H.L / H.a₁) := h00'.2.2
    rw [mul_zero, add_zero] at h0le'
    have hp0 : 0 ≤ p := nonneg_of_mul_nonneg_left h0le' (div_pos H.L_pos H.a₁_pos)
    have hp : 0 < p := by
      rcases eq_or_lt_of_le hp0 with h | hpos
      · exfalso
        subst h
        have hmem : ((0:ℝ), H.L / H.a₂) ∈ autarkySet H := by
          change (0:ℝ) ≤ 0 ∧ 0 ≤ H.L / H.a₂ ∧ H.a₁ * 0 + H.a₂ * (H.L / H.a₂) ≤ H.L
          refine ⟨le_rfl, le_of_lt (div_pos H.L_pos H.a₂_pos), ?_⟩
          rw [mul_zero, zero_add, mul_div_cancel₀ _ (ne_of_gt H.a₂_pos)]
        have hcon := hH.1 hmem
        have hle0 : (0:ℝ) * 0 + H.L / H.a₂ ≤ 0 * (H.L / H.a₁) := hcon.2.2
        rw [mul_zero, zero_add, zero_mul] at hle0
        exact absurd hle0 (not_le_of_gt (div_pos H.L_pos H.a₂_pos))
      · exact hpos
    have h1 := (autarkySet_ssubset_specializeGood1Set_iff H hp).mp hH
    have h2 := (autarkySet_ssubset_specializeGood2Set_iff F hp).mp hF
    exact lt_trans h1 h2
  · intro hlt
    obtain ⟨p, hp⟩ := exists_between hlt
    exact ⟨p, ssubset_specializeSets_of_mem_Ioo H F (Set.mem_Ioo.mpr hp)⟩

end MathlibExt.Economics.Ricardian
