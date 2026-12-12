/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Sharp

@[expose] public section

/-!
# Interfaces for related developments

* `Qgap_eq_integral`: the series `Q` equals the integral form
  `Q(p) = ∫_{(p, ∞)} -R'(v)/v dv` used for the ex ante relaxation constant.
* `exists_equalRevenue_triangular_family`: the lower-bound family in the form "the limiting
  triangular law `TRI(∞)` plus a finite list `l` of triangular laws": the anonymous revenue of
  the combined family is at most `1` at every nonnegative price and
  `1 + seqRevenueList l ≥ C* - ε`. The `1` stays separate: it is the limit of the revenue
  `N/(N+1)` of offering the `TRI(∞)` buyer the price `N` first, and is not a buyer of `l`.
  The theorem asserts nothing about a deterministic buyer; its proof happens to put a
  triangular buyer `(1, q)` with `q` close to `1` into `l`.
-/

open MeasureTheory Set Filter Real Topology

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
  (tendsto_Q_atTop)

/-- For p > 1, Q(p) = −log(1 − p⁻²) − ½ Σ_{k≥1} p^(−2k)/k² equals ∫_{(p, ∞)} −R'(v)/v dv, where
R'(v) = dRgap v. -/
theorem Qgap_eq_integral {p : ℝ} (hp : 1 < p) : Q p = ∫ v in Ioi p, -(dRgap v / v) := by
  have hcont : ContinuousWithinAt Q (Ici p) p :=
    (hasDerivAt_Qgap hp).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Ioi p, HasDerivAt Q (dRgap x / x) x :=
    fun x hx => hasDerivAt_Qgap (lt_trans hp hx)
  have hneg : ∀ x ∈ Ioi p, dRgap x / x ≤ 0 :=
    fun x hx => (dRgap_div_neg (lt_trans hp hx)).le
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hder hneg tendsto_Q_atTop
  rw [integral_neg, h]
  ring

/-- For p > 1, v ↦ −R'(v)/v, with R'(v) = dRgap v, is integrable on (p, ∞). -/
theorem integrableOn_neg_dRgap_div {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun v => -(dRgap v / v)) (Ioi p) :=
  (integrableOn_Ioi_deriv_of_nonpos (hasDerivAt_Qgap hp).continuousAt.continuousWithinAt
    (fun _ hx => hasDerivAt_Qgap (lt_trans hp hx))
    (fun _ hx => (dRgap_div_neg (lt_trans hp hx)).le) tendsto_Q_atTop).neg

/-- For every ε > 0 there is a list l of pairs (vᵢ, qᵢ) with vᵢ > 0 and 0 < qᵢ < 1 such that
x (1 − x/(x + 1) · triProd l x) ≤ 1 for every x ≥ 0 (the anonymous revenue formula of TRI(∞)
together with the TRI(vᵢ, qᵢ)) and C* − ε ≤ 1 + seqRevenueList l. -/
theorem exists_equalRevenue_triangular_family {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (ℝ × ℝ), (∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) ∧
      (∀ x, 0 ≤ x → x * (1 - x / (x + 1) * triProd l x) ≤ 1) ∧
      cStar - ε ≤ 1 + seqRevenueList l := by
  obtain ⟨l, hl, hc, hex⟩ := exists_grid (ε := ε / 2) (by linarith)
  set η := ε / 2 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  set q := max (1 / 2) (1 - η) with hq
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq1 : q < 1 := max_lt (by norm_num) (by linarith)
  have hvalid : Valid l := fun a ha => ⟨(hl a ha).1.le, (hl a ha).2.1.le, (hl a ha).2.2.le⟩
  refine ⟨l ++ [(1, q)], ?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hl a ha
    · exact ⟨one_pos, hq0, hq1⟩
  · intro x hx
    have hP : 0 ≤ triProd (l ++ [(1, q)]) x := by
      refine triProd_nonneg ?_ x
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hvalid a ha
      · exact ⟨zero_le_one, hq0.le, hq1.le⟩
    rcases le_or_gt x 1 with hx1 | hx1
    · have : 0 ≤ x / (x + 1) * triProd (l ++ [(1, q)]) x := by positivity
      nlinarith
    · rw [triProd_append, triProd_cons, triRefuse_of_lt zero_le_one hx1]
      simp only [triProd, List.map_nil, List.prod_nil, mul_one]
      change x * (1 - x / (x + 1) * triProd l x) ≤ 1
      have h := hc x hx1
      have hx0 : 0 < x := by linarith
      have e : x * (1 - x / (x + 1) * (1 - (x ^ 2)⁻¹)) = 1 := by field_simp; ring
      calc x * (1 - x / (x + 1) * triProd l x) ≤ x * (1 - x / (x + 1) * (1 - (x ^ 2)⁻¹)) := by
            apply mul_le_mul_of_nonneg_left _ hx0.le
            have : 0 ≤ x / (x + 1) := by positivity
            nlinarith
        _ = 1 := e
  · rw [seqRevenueList_append]
    simp only [seqRevenueList, mul_zero, add_zero, one_mul]
    have h1 := excess_add_survProd l
    obtain ⟨hs0, hs1⟩ := survProd_nonneg_le_one hvalid
    have h2 : survProd l * q ≥ survProd l - η := by
      have : 1 - η ≤ q := le_max_right _ _
      nlinarith
    rw [cStar]
    linarith

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
