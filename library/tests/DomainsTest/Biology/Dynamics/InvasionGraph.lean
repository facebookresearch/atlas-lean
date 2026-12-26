/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.InvasionGraph
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.UnitInterval

/-! Tests for the invasion graph: a two-species community with explicit dynamics,

  `x₀' = x₀ (1 - x₀)`,   `x₁' = x₁ (1 - x₁ - 2 x₀)`,

with no auxiliary variables. Species `0` grows logistically and suppresses species `1`. With
`D(t) = 1 + x₀ (eᵗ - 1)` the solution from `(x₀, x₁)` is `x₀(t) = x₀ eᵗ / D(t)`,
`x₁(t) = x₁ eᵗ / (D(t) (D(t) + x₁ (eᵗ - 1)))`. Its ergodic measures are exactly the Dirac masses
at the equilibria `(0, 0)`, `(1, 0)` and `(0, 1)`, so `𝒮 = {∅, {0}, {1}}`, the sign table is
`r(∅) = (+, +)`, `r({0}) = (0, -)`, `r({1}) = (+, 0)`, (A3a) and (A3b) hold, and the invasion
graph has exactly the edges `∅ → {0}`, `∅ → {1}` and `{1} → {0}`. Among the non-edges,
`{0} → {1}` fails the second and the third condition, `{0} → ∅` and `{1} → ∅` fail only the third,
and the loops fail only the first. Finally the edge criterion applies to the trajectory along the
`x₀`-axis from `(0, 0)` to `(1, 0)`.

A second community, `still`, in which nothing changes (`f = 0`, `g = 0`, solved by the identity
semiflow), has a pair `∅ → {0}` of subcommunities that meets the first and the third condition but
not the second, as `r₀(∅) = 0`; so it is no edge. -/

open MeasureTheory Set Filter Topology MathlibExt.Dynamics.Ergodic Real
open scoped NNReal ENNReal

namespace DomainsTest.Biology.Dynamics.InvasionGraph

open Domains.Biology.Dynamics.InvasionGraph EcologicalModel

/-- No auxiliary variables: `E = Fin 0 → ℝ` is a single point. -/
abbrev E0 := Fin 0 → ℝ

/-- The community: `f₀ = 1 - x₀`, `f₁ = 1 - x₁ - 2 x₀`, `g = 0`, `Y = E`. -/
noncomputable def lv : EcologicalModel 2 E0 where
  f i z := ![1 - z.1 0, 1 - z.1 1 - 2 * z.1 0] i
  g _ := 0
  Y := univ

theorem lv_f0 (z : (Fin 2 → ℝ) × E0) : lv.f 0 z = 1 - z.1 0 := rfl

theorem lv_f1 (z : (Fin 2 → ℝ) × E0) : lv.f 1 z = 1 - z.1 1 - 2 * z.1 0 := rfl

/-- `D(x₀, t) = 1 + x₀ (eᵗ - 1)`. -/
noncomputable def D (x₀ t : ℝ) : ℝ := 1 + x₀ * (exp t - 1)

/-- The density of species `0` at time `t` from `x₀`. -/
noncomputable def X0 (x₀ t : ℝ) : ℝ := x₀ * exp t / D x₀ t

/-- The density of species `1` at time `t` from `(x₀, x₁)`. -/
noncomputable def X1 (x₀ x₁ t : ℝ) : ℝ :=
  x₁ * exp t / (D x₀ t * (D x₀ t + x₁ * (exp t - 1)))

theorem one_le_D {x₀ t : ℝ} (hx : 0 ≤ x₀) (ht : 0 ≤ t) : 1 ≤ D x₀ t := by
  have : 1 ≤ exp t := one_le_exp ht
  unfold D
  nlinarith

theorem one_le_D_add {x₀ x₁ t : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ x₁) (ht : 0 ≤ t) :
    1 ≤ D x₀ t + x₁ * (exp t - 1) := by
  have : 1 ≤ exp t := one_le_exp ht
  have := one_le_D hx ht
  nlinarith

theorem X0_nonneg {x₀ t : ℝ} (hx : 0 ≤ x₀) (ht : 0 ≤ t) : 0 ≤ X0 x₀ t :=
  div_nonneg (mul_nonneg hx (exp_pos t).le) (by linarith [one_le_D hx ht])

theorem X1_nonneg {x₀ x₁ t : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ x₁) (ht : 0 ≤ t) : 0 ≤ X1 x₀ x₁ t :=
  div_nonneg (mul_nonneg hy (exp_pos t).le)
    (mul_nonneg (by linarith [one_le_D hx ht]) (by linarith [one_le_D_add hx hy ht]))

theorem X0_add {x₀ s t : ℝ} (hx : 0 ≤ x₀) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X0 x₀ (t + s) = X0 (X0 x₀ s) t := by
  have h1 := one_le_D hx hs
  have h2 := one_le_D (X0_nonneg hx hs) ht
  unfold X0 at h2 ⊢
  unfold D at h1 h2 ⊢
  rw [exp_add]
  field_simp
  ring

theorem X1_add {x₀ x₁ s t : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ x₁) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X1 x₀ x₁ (t + s) = X1 (X0 x₀ s) (X1 x₀ x₁ s) t := by
  have h1 : D x₀ s ≠ 0 := (lt_of_lt_of_le one_pos (one_le_D hx hs)).ne'
  have h1' : D x₀ s + x₁ * (exp s - 1) ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_D_add hx hy hs)).ne'
  have h3 : D x₀ (t + s) ≠ 0 := (lt_of_lt_of_le one_pos (one_le_D hx (add_nonneg ht hs))).ne'
  have h3' : D x₀ (t + s) + x₁ * (exp (t + s) - 1) ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_D_add hx hy (add_nonneg ht hs))).ne'
  have hDX : D (X0 x₀ s) t = D x₀ (t + s) / D x₀ s := by
    rw [eq_div_iff h1]
    unfold X0
    unfold D at h1 ⊢
    rw [exp_add]
    field_simp
    ring
  have hQX : D (X0 x₀ s) t + X1 x₀ x₁ s * (exp t - 1) =
      (D x₀ (t + s) + x₁ * (exp (t + s) - 1)) / (D x₀ s + x₁ * (exp s - 1)) := by
    rw [hDX, eq_div_iff h1']
    unfold X1
    field_simp
    unfold D
    rw [exp_add]
    ring
  conv_rhs => rw [X1, hQX, hDX]
  unfold X1
  rw [exp_add]
  field_simp

/-- The state `(a, b)` of `K`. -/
def pt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : lv.K :=
  ⟨(![a, b], 0), fun i _ => by fin_cases i <;> simpa, mem_univ _⟩

theorem density_pt0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : lv.density 0 (pt a b ha hb) = a := rfl

theorem density_pt1 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : lv.density 1 (pt a b ha hb) = b := rfl

/-- States of `K` are determined by the two densities. -/
theorem eq_pt {z : lv.K} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : lv.density 0 z = a)
    (h1 : lv.density 1 z = b) : z = pt a b ha hb := by
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
  fin_cases i
  · exact h0
  · exact h1

/-- The time-`t` map of the explicit solution. -/
noncomputable def lvMap (t : ℝ≥0) (z : lv.K) : lv.K :=
  pt (X0 (lv.density 0 z) t) (X1 (lv.density 0 z) (lv.density 1 z) t)
    (X0_nonneg (lv.density_nonneg 0 z) t.coe_nonneg)
    (X1_nonneg (lv.density_nonneg 0 z) (lv.density_nonneg 1 z) t.coe_nonneg)

theorem continuous_X0 : Continuous fun p : ℝ≥0 × lv.K => X0 (lv.density 0 p.2) p.1 := by
  have hd : Continuous fun p : ℝ≥0 × lv.K => lv.density 0 p.2 :=
    (lv.continuous_density 0).comp continuous_snd
  have he : Continuous fun p : ℝ≥0 × lv.K => exp (p.1 : ℝ) :=
    continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst)
  refine (hd.mul he).div (continuous_const.add (hd.mul (he.sub continuous_const))) fun p => ?_
  exact (lt_of_lt_of_le one_pos (one_le_D (lv.density_nonneg 0 p.2) p.1.coe_nonneg)).ne'

theorem continuous_X1 :
    Continuous fun p : ℝ≥0 × lv.K => X1 (lv.density 0 p.2) (lv.density 1 p.2) p.1 := by
  have hd0 : Continuous fun p : ℝ≥0 × lv.K => lv.density 0 p.2 :=
    (lv.continuous_density 0).comp continuous_snd
  have hd1 : Continuous fun p : ℝ≥0 × lv.K => lv.density 1 p.2 :=
    (lv.continuous_density 1).comp continuous_snd
  have he : Continuous fun p : ℝ≥0 × lv.K => exp (p.1 : ℝ) :=
    continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst)
  have hD : Continuous fun p : ℝ≥0 × lv.K => D (lv.density 0 p.2) p.1 :=
    continuous_const.add (hd0.mul (he.sub continuous_const))
  refine (hd1.mul he).div (hD.mul (hD.add (hd1.mul (he.sub continuous_const)))) fun p => ?_
  have h1 := one_le_D (lv.density_nonneg 0 p.2) p.1.coe_nonneg
  have h2 := one_le_D_add (lv.density_nonneg 0 p.2) (lv.density_nonneg 1 p.2) p.1.coe_nonneg
  exact (mul_pos (by linarith) (by linarith)).ne'

/-- The explicit solution semiflow on `K`. -/
noncomputable def lvFlow : Flow ℝ≥0 lv.K where
  toFun := lvMap
  cont' := by
    refine Continuous.subtype_mk (continuous_prodMk.2 ⟨continuous_pi fun i => ?_,
      continuous_const⟩) _
    fin_cases i
    · exact continuous_X0
    · exact continuous_X1
  map_add' t s z := by
    refine eq_pt _ _ ?_ ?_
    · change X0 _ (t + s : ℝ≥0) = X0 (X0 (lv.density 0 z) s) t
      rw [NNReal.coe_add]
      exact X0_add (lv.density_nonneg 0 z) s.coe_nonneg t.coe_nonneg
    · change X1 _ _ (t + s : ℝ≥0) = X1 (X0 (lv.density 0 z) s)
        (X1 (lv.density 0 z) (lv.density 1 z) s) t
      rw [NNReal.coe_add]
      exact X1_add (lv.density_nonneg 0 z) (lv.density_nonneg 1 z) s.coe_nonneg t.coe_nonneg
  map_zero' z := by
    refine (eq_pt (lv.density_nonneg 0 z) (lv.density_nonneg 1 z) ?_ ?_).symm.symm.trans ?_
    · change X0 _ ((0 : ℝ≥0) : ℝ) = _
      simp [X0, D]
    · change X1 _ _ ((0 : ℝ≥0) : ℝ) = _
      simp [X1, D]
    · exact (eq_pt _ _ rfl rfl).symm

theorem lvFlow_density0 (t : ℝ≥0) (z : lv.K) :
    lv.density 0 (lvFlow t z) = X0 (lv.density 0 z) t := rfl

theorem lvFlow_density1 (t : ℝ≥0) (z : lv.K) :
    lv.density 1 (lvFlow t z) = X1 (lv.density 0 z) (lv.density 1 z) t := rfl

theorem hasDerivAt_D (x₀ t : ℝ) : HasDerivAt (fun s => D x₀ s) (x₀ * exp t) t := by
  unfold D
  exact (((hasDerivAt_exp t).sub_const 1).const_mul x₀).const_add 1

theorem hasDerivAt_X0 (x₀ t : ℝ) (hD : D x₀ t ≠ 0) :
    HasDerivAt (fun s => X0 x₀ s) (X0 x₀ t * (1 - X0 x₀ t)) t := by
  have h := ((hasDerivAt_exp t).const_mul x₀).fun_div (hasDerivAt_D x₀ t) hD
  refine h.congr_deriv ?_
  unfold X0
  field_simp

theorem hasDerivAt_X1 (x₀ x₁ t : ℝ) (hD : D x₀ t ≠ 0) (hQ : D x₀ t + x₁ * (exp t - 1) ≠ 0) :
    HasDerivAt (fun s => X1 x₀ x₁ s) (X1 x₀ x₁ t * (1 - X1 x₀ x₁ t - 2 * X0 x₀ t)) t := by
  have hQd : HasDerivAt (fun s => D x₀ s + x₁ * (exp s - 1)) (x₀ * exp t + x₁ * exp t) t :=
    (hasDerivAt_D x₀ t).add (by simpa using ((hasDerivAt_exp t).sub_const 1).const_mul x₁)
  have h := ((hasDerivAt_exp t).const_mul x₁).fun_div ((hasDerivAt_D x₀ t).fun_mul hQd)
    (mul_ne_zero hD hQ)
  refine h.congr_deriv ?_
  unfold X1 X0
  field_simp
  unfold D
  ring

/-- **Non-vacuity witness for `IsSolutionSemiflow`.** The explicit semiflow solves the
equations of the community. -/
theorem lvFlow_isSolutionSemiflow : lv.IsSolutionSemiflow lvFlow := by
  intro z t ht
  set x₀ := lv.density 0 z with hx₀
  set x₁ := lv.density 1 z with hx₁
  have hx₀0 : 0 ≤ x₀ := lv.density_nonneg 0 z
  have hx₁0 : 0 ≤ x₁ := lv.density_nonneg 1 z
  set F : ℝ → (Fin 2 → ℝ) × E0 := fun s => (![X0 x₀ s, X1 x₀ x₁ s], 0) with hFdef
  have hcurve : ∀ s ∈ Ici (0 : ℝ),
      ((lvFlow s.toNNReal z : lv.K) : (Fin 2 → ℝ) × E0) = F s := by
    intro s hs
    refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
    fin_cases i
    · change X0 x₀ (s.toNNReal : ℝ) = X0 x₀ s
      rw [Real.coe_toNNReal _ hs]
    · change X1 x₀ x₁ (s.toNNReal : ℝ) = X1 x₀ x₁ s
      rw [Real.coe_toNNReal _ hs]
  have hD : D x₀ t ≠ 0 := (lt_of_lt_of_le one_pos (one_le_D hx₀0 ht)).ne'
  have hQ : D x₀ t + x₁ * (exp t - 1) ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_D_add hx₀0 hx₁0 ht)).ne'
  have hF : HasDerivAt F (lv.field (F t)) t := by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_const t (0 : E0))
    fin_cases i
    · simpa [hFdef, EcologicalModel.field, lv_f0] using hasDerivAt_X0 x₀ t hD
    · simpa [hFdef, EcologicalModel.field, lv_f1] using hasDerivAt_X1 x₀ x₁ t hD hQ
  rw [hcurve t ht]
  exact hF.hasDerivWithinAt.congr_of_mem hcurve ht

/-! ### Equilibria and their Dirac masses -/

/-- The equilibrium `(0, 0)`. -/
def p00 : lv.K := pt 0 0 le_rfl le_rfl

/-- The equilibrium `(1, 0)`. -/
def p10 : lv.K := pt 1 0 zero_le_one le_rfl

/-- The equilibrium `(0, 1)`. -/
def p01 : lv.K := pt 0 1 le_rfl zero_le_one

theorem lvFlow_p00 (t : ℝ≥0) : lvFlow t p00 = p00 :=
  eq_pt _ _ (by simp [lvFlow_density0, p00, density_pt0, X0])
    (by simp [lvFlow_density1, p00, density_pt0, density_pt1, X1])

theorem lvFlow_p10 (t : ℝ≥0) : lvFlow t p10 = p10 := by
  refine eq_pt _ _ ?_ (by simp [lvFlow_density1, p10, density_pt0, density_pt1, X1])
  rw [lvFlow_density0]
  simp only [p10, density_pt0, X0, D, one_mul]
  field_simp
  ring

theorem lvFlow_p01 (t : ℝ≥0) : lvFlow t p01 = p01 := by
  refine eq_pt _ _ (by simp [lvFlow_density0, p01, density_pt0, X0]) ?_
  rw [lvFlow_density1]
  simp only [p01, density_pt0, density_pt1, X1, D, zero_mul, add_zero, one_mul]
  field_simp
  ring

theorem measurable_lvFlow (t : ℝ≥0) : Measurable (lvFlow t) :=
  (lvFlow.continuous_toFun t).measurable

theorem isExtremeInvariant_p00 : IsExtremeInvariant lvFlow (Measure.dirac p00) :=
  isExtremeInvariant_dirac measurable_lvFlow lvFlow_p00

theorem isExtremeInvariant_p10 : IsExtremeInvariant lvFlow (Measure.dirac p10) :=
  isExtremeInvariant_dirac measurable_lvFlow lvFlow_p10

theorem isExtremeInvariant_p01 : IsExtremeInvariant lvFlow (Measure.dirac p01) :=
  isExtremeInvariant_dirac measurable_lvFlow lvFlow_p01

/-- Growth rates at a Dirac mass are values of the per-capita growth rates. -/
theorem growthRate_dirac (p : lv.K) (i : Fin 2) :
    lv.growthRate (Measure.dirac p) i = lv.f i p := by
  simp [EcologicalModel.growthRate]

theorem growthRate_p00_0 : lv.growthRate (Measure.dirac p00) 0 = 1 := by
  rw [growthRate_dirac, lv_f0]
  simp [p00, pt]

theorem growthRate_p00_1 : lv.growthRate (Measure.dirac p00) 1 = 1 := by
  rw [growthRate_dirac, lv_f1]
  simp [p00, pt]

theorem growthRate_p10_0 : lv.growthRate (Measure.dirac p10) 0 = 0 := by
  rw [growthRate_dirac, lv_f0]
  simp [p10, pt]

theorem growthRate_p10_1 : lv.growthRate (Measure.dirac p10) 1 = -1 := by
  rw [growthRate_dirac, lv_f1]
  norm_num [p10, pt]

theorem growthRate_p01_0 : lv.growthRate (Measure.dirac p01) 0 = 1 := by
  rw [growthRate_dirac, lv_f0]
  simp [p01, pt]

theorem growthRate_p01_1 : lv.growthRate (Measure.dirac p01) 1 = 0 := by
  rw [growthRate_dirac, lv_f1]
  simp [p01, pt]

theorem speciesSupport_dirac {p : lv.K} {S : Finset (Fin 2)} (hp : p ∈ lv.face S) :
    lv.speciesSupport (Measure.dirac p) = S :=
  lv.speciesSupport_eq_of_measure_face_eq_one
    (Measure.dirac_apply_of_mem hp)

theorem speciesSupport_p00 : lv.speciesSupport (Measure.dirac p00) = ∅ :=
  speciesSupport_dirac fun j => by fin_cases j <;> simp [p00, density_pt0, density_pt1]

theorem speciesSupport_p10 : lv.speciesSupport (Measure.dirac p10) = {0} :=
  speciesSupport_dirac fun j => by fin_cases j <;> simp [p10, density_pt0, density_pt1]

theorem speciesSupport_p01 : lv.speciesSupport (Measure.dirac p01) = {1} :=
  speciesSupport_dirac fun j => by fin_cases j <;> simp [p01, density_pt0, density_pt1]

/-! ### The ergodic measures are the three Dirac masses -/

/-- A bounded continuous function that does not increase along the time-one map of an invariant
probability measure is almost surely unchanged by it. -/
theorem ae_eq_of_ae_le {μ : Measure lv.K} [IsProbabilityMeasure μ] {T : lv.K → lv.K}
    (hT : MeasurePreserving T μ μ) {W : lv.K → ℝ} (hW : Continuous W) (hWb : ∀ z, |W z| ≤ 1)
    (hle : ∀ᵐ z ∂μ, W (T z) ≤ W z) : ∀ᵐ z ∂μ, W (T z) = W z := by
  have hint : Integrable W μ := (integrable_const (1 : ℝ)).mono' hW.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hWb z)
  have hint' : Integrable (fun z => W (T z)) μ :=
    (hT.integrable_comp hW.aestronglyMeasurable).2 hint
  have h0 : ∫ z, (W z - W (T z)) ∂μ = 0 := by
    rw [integral_sub hint hint', sub_eq_zero]
    have := integral_map (μ := μ) hT.measurable.aemeasurable hW.aestronglyMeasurable
    rw [hT.map_eq] at this
    exact this
  have hae := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun z hz => sub_nonneg.2 hz)
    (hint.sub hint')).1 h0
  filter_upwards [hae] with z hz
  have : W z - W (T z) = 0 := hz
  linarith

/-- A probability measure carried by one point is the Dirac mass there. -/
theorem eq_dirac_of_ae_eq {μ : Measure lv.K} [IsProbabilityMeasure μ] {p : lv.K}
    (h : ∀ᵐ z ∂μ, z = p) : μ = Measure.dirac p := by
  have h0 : μ {p}ᶜ = 0 := ae_iff.1 (h.mono fun z hz => by simpa using hz)
  ext s hs
  rw [Measure.dirac_apply' p hs]
  by_cases hps : p ∈ s
  · rw [indicator_of_mem hps, Pi.one_apply]
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = μ {p} :=
          ((prob_compl_eq_zero_iff (measurableSet_singleton p)).1 h0).symm
      _ ≤ μ s := measure_mono (singleton_subset_iff.2 hps)
  · rw [indicator_of_notMem hps]
    refine measure_mono_null (show s ⊆ {p}ᶜ from fun x hx hxp => hps ?_) h0
    rw [mem_singleton_iff] at hxp
    exact hxp ▸ hx

/-- The increasing function `v ↦ v / (1 + v)` of `v ≥ 0`. -/
noncomputable def squash (v : ℝ) : ℝ := v / (1 + v)

theorem squash_le_squash {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : squash a ≤ squash b := by
  unfold squash
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem eq_of_squash_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : squash a = squash b) :
    a = b := by
  unfold squash at h
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  linarith

theorem abs_squash_le_one {a : ℝ} (ha : 0 ≤ a) : |squash a| ≤ 1 := by
  unfold squash
  rw [abs_of_nonneg (div_nonneg ha (by linarith)), div_le_one (by linarith)]
  linarith

theorem continuous_squash_comp {h : lv.K → ℝ} (hh : Continuous h) (h0 : ∀ z, 0 ≤ h z) :
    Continuous fun z => squash (h z) :=
  hh.div (continuous_const.add hh) fun z => by linarith [h0 z]

theorem X0_one_sub_one (x₀ : ℝ) (hx : 0 ≤ x₀) : X0 x₀ 1 - 1 = (x₀ - 1) / D x₀ 1 := by
  have hD : D x₀ 1 ≠ 0 := (lt_of_lt_of_le one_pos (one_le_D hx zero_le_one)).ne'
  unfold X0
  field_simp
  unfold D
  ring

theorem one_lt_D_one {x₀ : ℝ} (hx : 0 < x₀) : 1 < D x₀ 1 := by
  have : 1 < exp 1 := one_lt_exp_iff.2 one_pos
  unfold D
  nlinarith

/-- Along the time-one map, `|x₀ - 1|` does not increase, and it decreases unless `x₀ ∈ {0, 1}`. -/
theorem abs_X0_sub_one {x₀ : ℝ} (hx : 0 ≤ x₀) :
    |X0 x₀ 1 - 1| = |x₀ - 1| / D x₀ 1 := by
  rw [X0_one_sub_one x₀ hx, abs_div,
    abs_of_pos (lt_of_lt_of_le one_pos (one_le_D hx zero_le_one))]

theorem species0_eq_one {μ : Measure lv.K} [IsProbabilityMeasure μ]
    (hμ : ∀ t, MeasurePreserving (lvFlow t) μ μ) (hpos : ∀ᵐ z ∂μ, 0 < lv.density 0 z) :
    ∀ᵐ z ∂μ, lv.density 0 z = 1 := by
  set W : lv.K → ℝ := fun z => squash |lv.density 0 z - 1|
  have hW : Continuous W :=
    continuous_squash_comp (((lv.continuous_density 0).sub continuous_const).abs)
      fun z => abs_nonneg _
  have hle : ∀ z, W (lvFlow 1 z) ≤ W z := fun z => by
    have hx := lv.density_nonneg 0 z
    refine squash_le_squash (abs_nonneg _) ?_
    rw [lvFlow_density0, NNReal.coe_one, abs_X0_sub_one hx]
    exact div_le_self (abs_nonneg _) (one_le_D hx zero_le_one)
  have heq := ae_eq_of_ae_le (hμ 1) hW (fun z => abs_squash_le_one (abs_nonneg _))
    (ae_of_all _ hle)
  filter_upwards [heq, hpos] with z hz hzpos
  have hx := lv.density_nonneg 0 z
  have h1 := eq_of_squash_eq (abs_nonneg _) (abs_nonneg _) hz
  rw [lvFlow_density0, NNReal.coe_one, abs_X0_sub_one hx] at h1
  have hD := one_lt_D_one hzpos
  have habs : |lv.density 0 z - 1| = 0 := by
    by_contra hne
    have hpos' : 0 < |lv.density 0 z - 1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    rw [div_eq_iff (by linarith)] at h1
    nlinarith
  linarith [abs_eq_zero.1 habs]

theorem species1_eq_one_of_species0_eq_zero {μ : Measure lv.K} [IsProbabilityMeasure μ]
    (hμ : ∀ t, MeasurePreserving (lvFlow t) μ μ) (h0 : ∀ᵐ z ∂μ, lv.density 0 z = 0)
    (hpos : ∀ᵐ z ∂μ, 0 < lv.density 1 z) : ∀ᵐ z ∂μ, lv.density 1 z = 1 := by
  set W : lv.K → ℝ := fun z => squash |lv.density 1 z - 1|
  have hW : Continuous W :=
    continuous_squash_comp (((lv.continuous_density 1).sub continuous_const).abs)
      fun z => abs_nonneg _
  -- on `x₀ = 0` species `1` is logistic
  have hform : ∀ z, lv.density 0 z = 0 →
      |lv.density 1 (lvFlow 1 z) - 1| = |lv.density 1 z - 1| / D (lv.density 1 z) 1 := by
    intro z hz
    have hy := lv.density_nonneg 1 z
    have hD : D (lv.density 1 z) 1 ≠ 0 := (lt_of_lt_of_le one_pos (one_le_D hy zero_le_one)).ne'
    rw [lvFlow_density1, NNReal.coe_one, hz, ← abs_of_pos (lt_of_lt_of_le one_pos
      (one_le_D hy zero_le_one)), ← abs_div]
    congr 1
    unfold X1
    simp only [D, zero_mul, add_zero, one_mul]
    unfold D at hD
    field_simp
    ring
  have hle : ∀ᵐ z ∂μ, W (lvFlow 1 z) ≤ W z := by
    filter_upwards [h0] with z hz
    refine squash_le_squash (abs_nonneg _) ?_
    rw [hform z hz]
    exact div_le_self (abs_nonneg _) (one_le_D (lv.density_nonneg 1 z) zero_le_one)
  have heq := ae_eq_of_ae_le (hμ 1) hW (fun z => abs_squash_le_one (abs_nonneg _)) hle
  filter_upwards [heq, hpos, h0] with z hz hzpos hz0
  have h1 := eq_of_squash_eq (abs_nonneg _) (abs_nonneg _) hz
  rw [hform z hz0] at h1
  have hD := one_lt_D_one hzpos
  have habs : |lv.density 1 z - 1| = 0 := by
    by_contra hne
    have hpos' : 0 < |lv.density 1 z - 1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    rw [div_eq_iff (by linarith)] at h1
    nlinarith
  linarith [abs_eq_zero.1 habs]

theorem species1_eq_zero_of_species0_eq_one {μ : Measure lv.K} [IsProbabilityMeasure μ]
    (hμ : ∀ t, MeasurePreserving (lvFlow t) μ μ) (h1 : ∀ᵐ z ∂μ, lv.density 0 z = 1) :
    ∀ᵐ z ∂μ, lv.density 1 z = 0 := by
  set W : lv.K → ℝ := fun z => squash (lv.density 1 z)
  have hW : Continuous W := continuous_squash_comp (lv.continuous_density 1) (lv.density_nonneg 1)
  have he : 1 < exp 1 := one_lt_exp_iff.2 one_pos
  -- on `x₀ = 1`, species `1` decays: `x₁(1) = x₁ / (e + x₁ (e - 1))`
  have hform : ∀ z, lv.density 0 z = 1 →
      lv.density 1 (lvFlow 1 z) = lv.density 1 z / (exp 1 + lv.density 1 z * (exp 1 - 1)) := by
    intro z hz
    have hy := lv.density_nonneg 1 z
    have hQ : exp 1 + lv.density 1 z * (exp 1 - 1) ≠ 0 := by nlinarith
    rw [lvFlow_density1, NNReal.coe_one, hz]
    unfold X1 D
    field_simp
    ring
  have hle : ∀ᵐ z ∂μ, W (lvFlow 1 z) ≤ W z := by
    filter_upwards [h1] with z hz
    have hy := lv.density_nonneg 1 z
    refine squash_le_squash (by rw [hform z hz]; positivity) ?_
    rw [hform z hz]
    exact div_le_self hy (by nlinarith)
  have heq := ae_eq_of_ae_le (hμ 1) hW (fun z => abs_squash_le_one (lv.density_nonneg 1 z)) hle
  filter_upwards [heq, h1] with z hz hz1
  have hy := lv.density_nonneg 1 z
  have h2 := eq_of_squash_eq (by rw [hform z hz1]; positivity) hy hz
  rw [hform z hz1] at h2
  have hQ : 0 < exp 1 + lv.density 1 z * (exp 1 - 1) := by nlinarith
  rw [div_eq_iff hQ.ne'] at h2
  have hprod : lv.density 1 z * (exp 1 + lv.density 1 z * (exp 1 - 1) - 1) = 0 := by linarith
  rcases mul_eq_zero.1 hprod with h | h
  · exact h
  · nlinarith

theorem continuous_lv_f (i : Fin 2) : Continuous fun z : lv.K => lv.f i z := by
  have h0 : Continuous fun z : lv.K => (z : (Fin 2 → ℝ) × E0).1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)
  have h1 : Continuous fun z : lv.K => (z : (Fin 2 → ℝ) × E0).1 1 :=
    (continuous_apply 1).comp (continuous_fst.comp continuous_subtype_val)
  fin_cases i
  · exact continuous_const.sub h0
  · exact (continuous_const.sub h1).sub (continuous_const.mul h0)

/-- **The ergodic measures of the community** are the Dirac masses at `(0, 0)`, `(1, 0)` and
`(0, 1)`. -/
theorem isExtremeInvariant_iff {μ : Measure lv.K} :
    IsExtremeInvariant lvFlow μ ↔
      μ = Measure.dirac p00 ∨ μ = Measure.dirac p10 ∨ μ = Measure.dirac p01 := by
  refine ⟨fun hμ => ?_, fun h => ?_⟩
  · have := hμ.isProbabilityMeasure
    have hinv := hμ.measurePreserving
    have h01 : ∀ j, (∀ᵐ z ∂μ, lv.density j z = 0) ∨ (∀ᵐ z ∂μ, 0 < lv.density j z) := by
      intro j
      rcases hμ.measure_eq_zero_or_one (lv.measurableSet_setOf_density_pos j)
        (lvFlow_isSolutionSemiflow.preimage_setOf_density_pos continuous_lv_f j) with h0 | h1
      · left
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
        exact le_antisymm (not_lt.1 hz) (lv.density_nonneg j z)
      · right
        have hc : μ {z | 0 < lv.density j z}ᶜ = 0 := by
          rw [prob_compl_eq_zero_iff (lv.measurableSet_setOf_density_pos j)]
          exact h1
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc] with z hz
        simpa using hz
    rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1
    · left
      exact eq_dirac_of_ae_eq (by
        filter_upwards [h0, h1] with z hz0 hz1 using eq_pt _ _ hz0 hz1)
    · right; right
      have h1' := species1_eq_one_of_species0_eq_zero hinv h0 h1
      exact eq_dirac_of_ae_eq (by
        filter_upwards [h0, h1'] with z hz0 hz1 using eq_pt _ _ hz0 hz1)
    · right; left
      have h0' := species0_eq_one hinv h0
      exact eq_dirac_of_ae_eq (by
        filter_upwards [h0', h1] with z hz0 hz1 using eq_pt _ _ hz0 hz1)
    · exfalso
      have h0' := species0_eq_one hinv h0
      have h1' := species1_eq_zero_of_species0_eq_one hinv h0'
      have : ∀ᵐ z ∂μ, False := by
        filter_upwards [h1, h1'] with z hz hz' using by linarith
      simp only [eventually_false_iff_eq_bot, ae_eq_bot] at this
      exact IsProbabilityMeasure.ne_zero μ this
  · rcases h with rfl | rfl | rfl
    · exact isExtremeInvariant_p00
    · exact isExtremeInvariant_p10
    · exact isExtremeInvariant_p01

/-! ### Assumptions (A3a), (A3b), the subcommunities and the sign table -/

/-- (A3b) holds: distinct ergodic measures have distinct species supports. -/
theorem invasionSignsAgree : lv.InvasionSignsAgree lvFlow := by
  intro μ ν hμ hν hS j
  rcases isExtremeInvariant_iff.1 hμ with rfl | rfl | rfl <;>
    rcases isExtremeInvariant_iff.1 hν with rfl | rfl | rfl <;>
    simp_all [speciesSupport_p00, speciesSupport_p10, speciesSupport_p01]
  all_goals exact ((Finset.singleton_nonempty _).ne_empty hS.symm).elim

/-- (A3a) holds for every `Γ`: missing species never have zero growth rate. -/
theorem invasionRatesNonzero (Γ : Set lv.K) : lv.InvasionRatesNonzero lvFlow Γ := by
  intro μ hμ _ j hj
  rcases isExtremeInvariant_iff.1 hμ with rfl | rfl | rfl
  · fin_cases j
    · simp [growthRate_p00_0]
    · simp [growthRate_p00_1]
  · rw [speciesSupport_p10] at hj
    fin_cases j
    · simp at hj
    · simp [growthRate_p10_1]
  · rw [speciesSupport_p01] at hj
    fin_cases j
    · simp [growthRate_p01_0]
    · simp at hj

/-- The proper subcommunities are `∅`, `{0}` and `{1}`. -/
theorem subcommunities_eq : lv.subcommunities lvFlow = {∅, {0}, {1}} := by
  ext S
  simp only [EcologicalModel.subcommunities, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, μ, hμ, rfl⟩
    rcases isExtremeInvariant_iff.1 hμ with rfl | rfl | rfl
    · exact Or.inl speciesSupport_p00
    · exact Or.inr (Or.inl speciesSupport_p10)
    · exact Or.inr (Or.inr speciesSupport_p01)
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, _, isExtremeInvariant_p00, speciesSupport_p00⟩
    · exact ⟨by decide, _, isExtremeInvariant_p10, speciesSupport_p10⟩
    · exact ⟨by decide, _, isExtremeInvariant_p01, speciesSupport_p01⟩

/-- The full community `{0, 1}` is no vertex: no ergodic measure lives in the interior. -/
theorem univ_notMem_subcommunities : (Finset.univ : Finset (Fin 2)) ∉ lv.subcommunities lvFlow :=
  fun h => h.1 rfl

theorem invasionSign_empty (i : Fin 2) : lv.invasionSign lvFlow i ∅ = 1 := by
  rw [← speciesSupport_p00, invasionSign_eq invasionSignsAgree isExtremeInvariant_p00]
  fin_cases i
  · simp [growthRate_p00_0]
  · simp [growthRate_p00_1]

theorem invasionSign_zero_0 : lv.invasionSign lvFlow 0 {0} = 0 := by
  rw [← speciesSupport_p10, invasionSign_eq invasionSignsAgree isExtremeInvariant_p10,
    growthRate_p10_0, sign_zero]

theorem invasionSign_zero_1 : lv.invasionSign lvFlow 1 {0} = -1 := by
  rw [← speciesSupport_p10, invasionSign_eq invasionSignsAgree isExtremeInvariant_p10,
    growthRate_p10_1, sign_neg (by norm_num)]

theorem invasionSign_one_0 : lv.invasionSign lvFlow 0 {1} = 1 := by
  rw [← speciesSupport_p01, invasionSign_eq invasionSignsAgree isExtremeInvariant_p01,
    growthRate_p01_0, sign_pos one_pos]

theorem invasionSign_one_1 : lv.invasionSign lvFlow 1 {1} = 0 := by
  rw [← speciesSupport_p01, invasionSign_eq invasionSignsAgree isExtremeInvariant_p01,
    growthRate_p01_1, sign_zero]

/-- The invasion scheme at the subcommunity `{0}`: species `0` resident, species `1` negative. -/
example (h : ({0} : Finset (Fin 2)) ∈ lv.subcommunities lvFlow) :
    lv.invasionScheme lvFlow ⟨{0}, h⟩ = ![0, -1] := by
  funext i
  fin_cases i
  · exact invasionSign_zero_0
  · exact invasionSign_zero_1

/-! ### The invasion graph -/

theorem mem_empty : (∅ : Finset (Fin 2)) ∈ lv.subcommunities lvFlow := by
  rw [subcommunities_eq]; simp

theorem mem_zero : ({0} : Finset (Fin 2)) ∈ lv.subcommunities lvFlow := by
  rw [subcommunities_eq]; simp

theorem mem_one : ({1} : Finset (Fin 2)) ∈ lv.subcommunities lvFlow := by
  rw [subcommunities_eq]; simp

/-- The edge `∅ → {0}`: species `0` invades the empty community. -/
theorem adj_empty_zero : (lv.invasionGraph lvFlow).Adj ⟨∅, mem_empty⟩ ⟨{0}, mem_zero⟩ := by
  refine ⟨by decide, fun j _ => ?_, fun i hi => by simp at hi⟩
  rw [invasionSign_empty]
  decide

/-- The edge `∅ → {1}`. -/
theorem adj_empty_one : (lv.invasionGraph lvFlow).Adj ⟨∅, mem_empty⟩ ⟨{1}, mem_one⟩ := by
  refine ⟨by decide, fun j _ => ?_, fun i hi => by simp at hi⟩
  rw [invasionSign_empty]
  decide

/-- The edge `{1} → {0}`: species `0` invades `{1}` and species `1` cannot invade `{0}`. -/
theorem adj_one_zero : (lv.invasionGraph lvFlow).Adj ⟨{1}, mem_one⟩ ⟨{0}, mem_zero⟩ := by
  refine ⟨by decide, fun j hj => ?_, fun i hi => ?_⟩
  · have : j = 0 := (by simpa using hj : j = 0 ∧ ¬j = 1).1
    subst this
    change 0 < lv.invasionSign lvFlow 0 {1}
    rw [invasionSign_one_0]
    decide
  · have : i = 1 := (by simpa using hi : i = 1 ∧ ¬i = 0).1
    subst this
    change lv.invasionSign lvFlow 1 {0} < 0
    rw [invasionSign_zero_1]
    decide

/-- No edge `{0} → {1}`: the second condition fails, as `r₁({0}) < 0` (the third fails too, as
`r₀({1}) > 0`). -/
theorem not_adj_zero_one : ¬ (lv.invasionGraph lvFlow).Adj ⟨{0}, mem_zero⟩ ⟨{1}, mem_one⟩ := by
  rintro ⟨-, h2, -⟩
  have := h2 1 (by decide)
  change 0 < lv.invasionSign lvFlow 1 {0} at this
  rw [invasionSign_zero_1] at this
  exact absurd this (by decide)

/-- No edge `{0} → ∅`: the third condition fails, as `r₀(∅) > 0`. -/
theorem not_adj_zero_empty : ¬ (lv.invasionGraph lvFlow).Adj ⟨{0}, mem_zero⟩ ⟨∅, mem_empty⟩ := by
  rintro ⟨-, -, h3⟩
  have := h3 0 (by decide)
  change lv.invasionSign lvFlow 0 ∅ < 0 at this
  rw [invasionSign_empty] at this
  exact absurd this (by decide)

/-- No edge `{1} → ∅`: the third condition fails, as `r₁(∅) > 0`. -/
theorem not_adj_one_empty : ¬ (lv.invasionGraph lvFlow).Adj ⟨{1}, mem_one⟩ ⟨∅, mem_empty⟩ := by
  rintro ⟨-, -, h3⟩
  have := h3 1 (by decide)
  change lv.invasionSign lvFlow 1 ∅ < 0 at this
  rw [invasionSign_empty] at this
  exact absurd this (by decide)

/-- No loops: the first condition fails. -/
theorem not_adj_self (S : lv.subcommunities lvFlow) : ¬ (lv.invasionGraph lvFlow).Adj S S :=
  fun h => h.1 rfl

/-- **The invasion graph of the community**: its edges are exactly `∅ → {0}`, `∅ → {1}` and
`{1} → {0}`. -/
theorem invasionGraph_adj_iff' (S T : lv.subcommunities lvFlow) :
    (lv.invasionGraph lvFlow).Adj S T ↔
      ((S : Finset (Fin 2)) = ∅ ∧ (T : Finset (Fin 2)) = {0}) ∨
        ((S : Finset (Fin 2)) = ∅ ∧ (T : Finset (Fin 2)) = {1}) ∨
        ((S : Finset (Fin 2)) = {1} ∧ (T : Finset (Fin 2)) = {0}) := by
  obtain ⟨S, hS⟩ := S
  obtain ⟨T, hT⟩ := T
  have hS' := hS
  have hT' := hT
  rw [subcommunities_eq] at hS' hT'
  simp only [mem_insert_iff, mem_singleton_iff] at hS' hT'
  rcases hS' with rfl | rfl | rfl <;> rcases hT' with rfl | rfl | rfl
  · exact iff_of_false (not_adj_self _) (by simp)
  · exact iff_of_true adj_empty_zero (Or.inl ⟨rfl, rfl⟩)
  · exact iff_of_true adj_empty_one (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact iff_of_false not_adj_zero_empty (by simp)
  · exact iff_of_false (not_adj_self _) (by simp)
  · exact iff_of_false not_adj_zero_one (by simp)
  · exact iff_of_false not_adj_one_empty (by simp)
  · exact iff_of_true adj_one_zero (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact iff_of_false (not_adj_self _) (by simp)

/-! ### Assumption (A2): the square `[0, 1]²` attracts every orbit -/

/-- The compact set `[0, 1]²` of states. -/
def square : Set lv.K :=
  range fun p : unitInterval × unitInterval => pt p.1 p.2 p.1.2.1 p.2.2.1

theorem isCompact_square : IsCompact square :=
  isCompact_range (Continuous.subtype_mk (continuous_prodMk.2 ⟨continuous_pi fun i => by
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd, continuous_const⟩) _)

theorem tendsto_exp_neg : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

theorem tendsto_X0 {x₀ : ℝ} (hx : 0 < x₀) : Tendsto (fun t => X0 x₀ t) atTop (𝓝 1) := by
  have h : Tendsto (fun t => x₀ / (exp (-t) + x₀ * (1 - exp (-t)))) atTop
      (𝓝 (x₀ / (0 + x₀ * (1 - 0)))) :=
    tendsto_const_nhds.div (tendsto_exp_neg.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub tendsto_exp_neg))) (by simp [hx.ne'])
  rw [show x₀ / (0 + x₀ * (1 - 0)) = 1 by simp [hx.ne']] at h
  refine h.congr fun t => ?_
  have he : exp t ≠ 0 := (exp_pos t).ne'
  unfold X0 D
  rw [exp_neg]
  field_simp

theorem tendsto_X1 {x₀ x₁ : ℝ} (hx : 0 < x₀) (hy : 0 ≤ x₁) :
    Tendsto (fun t => X1 x₀ x₁ t) atTop (𝓝 0) := by
  have h : Tendsto (fun t => x₁ * exp (-t) / ((exp (-t) + x₀ * (1 - exp (-t))) *
      (exp (-t) + x₀ * (1 - exp (-t)) + x₁ * (1 - exp (-t))))) atTop
      (𝓝 (x₁ * 0 / ((0 + x₀ * (1 - 0)) * (0 + x₀ * (1 - 0) + x₁ * (1 - 0))))) := by
    refine (tendsto_const_nhds.mul tendsto_exp_neg).div ?_ (by
      simp only [sub_zero, mul_one, zero_add]; positivity)
    exact (tendsto_exp_neg.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      tendsto_exp_neg))).mul ((tendsto_exp_neg.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub tendsto_exp_neg))).add (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub tendsto_exp_neg)))
  rw [show x₁ * 0 / ((0 + x₀ * (1 - 0)) * (0 + x₀ * (1 - 0) + x₁ * (1 - 0))) = 0 by simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have he : exp t ≠ 0 := (exp_pos t).ne'
  have h1 : 1 ≤ exp t := one_le_exp ht
  have hD : 1 + x₀ * (exp t - 1) ≠ 0 := by nlinarith
  have hQ : 1 + x₀ * (exp t - 1) + x₁ * (exp t - 1) ≠ 0 := by nlinarith
  unfold X1 D
  rw [exp_neg]
  field_simp

/-- Without species `0`, species `1` grows logistically to `1`. -/
theorem tendsto_X1_zero {x₁ : ℝ} (hy : 0 < x₁) : Tendsto (fun t => X1 0 x₁ t) atTop (𝓝 1) := by
  refine (tendsto_X0 hy).congr fun t => ?_
  simp [X0, X1, D]

theorem tendsto_pt {a b : ℝ≥0 → ℝ} {a₀ b₀ : ℝ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hat : Tendsto a atTop (𝓝 a₀))
    (hbt : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun t => pt (a t) (b t) (ha t) (hb t)) atTop (𝓝 (pt a₀ b₀ ha₀ hb₀)) := by
  refine tendsto_subtype_rng.2 (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_)
    tendsto_const_nhds)
  fin_cases i
  · exact hat
  · exact hbt

/-- Every orbit converges to one of the three equilibria. -/
theorem exists_tendsto_lvFlow (z : lv.K) :
    ∃ q ∈ square, Tendsto (fun t : ℝ≥0 => lvFlow t z) atTop (𝓝 q) := by
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hx := lv.density_nonneg 0 z
  have hy := lv.density_nonneg 1 z
  rcases hx.lt_or_eq with hx | hx
  · refine ⟨p10, ⟨(⟨1, zero_le_one, le_rfl⟩, ⟨0, le_rfl, zero_le_one⟩), rfl⟩,
      tendsto_pt (fun t => X0_nonneg (lv.density_nonneg 0 z) t.coe_nonneg)
        (fun t => X1_nonneg (lv.density_nonneg 0 z) (lv.density_nonneg 1 z) t.coe_nonneg)
        zero_le_one le_rfl ((tendsto_X0 hx).comp hcoe) ((tendsto_X1 hx hy).comp hcoe)⟩
  rcases hy.lt_or_eq with hy | hy
  · refine ⟨p01, ⟨(⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩), rfl⟩,
      tendsto_pt (fun t => X0_nonneg (lv.density_nonneg 0 z) t.coe_nonneg)
        (fun t => X1_nonneg (lv.density_nonneg 0 z) (lv.density_nonneg 1 z) t.coe_nonneg)
        le_rfl zero_le_one ?_ ?_⟩
    · refine tendsto_const_nhds.congr fun t => ?_
      simp [← hx, X0]
    · rw [← hx]
      exact (tendsto_X1_zero hy).comp hcoe
  · refine ⟨p00, ⟨(⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩), rfl⟩,
      tendsto_pt (fun t => X0_nonneg (lv.density_nonneg 0 z) t.coe_nonneg)
        (fun t => X1_nonneg (lv.density_nonneg 0 z) (lv.density_nonneg 1 z) t.coe_nonneg)
        le_rfl le_rfl ?_ ?_⟩
    · refine tendsto_const_nhds.congr fun t => ?_
      simp [← hx, X0]
    · refine tendsto_const_nhds.congr fun t => ?_
      simp [← hy, X1]

/-- **Non-vacuity witness for (A2)**: the compact square `[0, 1]²` attracts every orbit. -/
theorem hasCompactAttractor_square : lv.HasCompactAttractor lvFlow square := by
  refine ⟨isCompact_square, fun z U hU => ?_⟩
  obtain ⟨q, hq, hlim⟩ := exists_tendsto_lvFlow z
  exact hlim (mem_nhdsSet_iff_forall.1 hU q hq)

/-- The empty community is a subcommunity, as `empty_mem_subcommunities` says under (A2). -/
example : (∅ : Finset (Fin 2)) ∈ lv.subcommunities lvFlow :=
  lv.empty_mem_subcommunities (by norm_num) ⟨0, mem_univ _⟩ lvFlow_isSolutionSemiflow
    continuous_lv_f hasCompactAttractor_square

/-- **Lemma 1 on the community**: the resident species `0` of the ergodic measure at `(1, 0)`
has growth rate zero. -/
example : lv.growthRate (Measure.dirac p10) 0 = 0 :=
  lv.growthRate_eq_zero_of_mem_speciesSupport lvFlow_isSolutionSemiflow continuous_lv_f
    hasCompactAttractor_square isExtremeInvariant_p10 (by rw [speciesSupport_p10]; simp)

/-! ### Lemma 1 and the edge criterion on the community -/

/-- Species `0` is resident at `(1, 0)` and has zero growth rate there, as Lemma 1 says. -/
example : lv.growthRate (Measure.dirac p10) 0 = 0 :=
  lv.growthRate_eq_zero_of_ae_density_pos lvFlow_isSolutionSemiflow continuous_lv_f
    isExtremeInvariant_p10.measurePreserving
    (by rw [ae_dirac_eq, Filter.eventually_pure]; simp [p10, density_pt0])
    ((integrable_const ‖lv.f 0 p10‖).mono' (continuous_lv_f 0).aestronglyMeasurable
      (by rw [ae_dirac_eq, Filter.eventually_pure]))

/-- The logistic curve `σ(s) = eˢ / (1 + eˢ)`. -/
noncomputable def σ (s : ℝ) : ℝ := exp s / (1 + exp s)

theorem σ_nonneg (s : ℝ) : 0 ≤ σ s := div_nonneg (exp_pos s).le (by positivity)

theorem σ_le_one (s : ℝ) : σ s ≤ 1 := by
  rw [σ, div_le_one (by positivity)]
  linarith

/-- The heteroclinic trajectory along the `x₀`-axis from `(0, 0)` to `(1, 0)`. -/
noncomputable def γ (s : ℝ) : lv.K := pt (σ s) 0 (σ_nonneg s) le_rfl

theorem γ_trajectory (s : ℝ) (t : ℝ≥0) : γ (s + t) = lvFlow t (γ s) := by
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
  fin_cases i
  · change σ (s + t) = X0 (σ s) t
    have h1 : 0 < 1 + exp s := by positivity
    have h3 : 1 + exp s / (1 + exp s) * (exp t - 1) = (1 + exp s * exp t) / (1 + exp s) := by
      field_simp
      ring
    unfold X0 D σ
    rw [exp_add, h3, div_mul_eq_mul_div, div_div_div_cancel_right₀ h1.ne']
  · change (0 : ℝ) = X1 (σ s) 0 t
    simp [X1]

theorem eq_of_mapClusterPt_of_tendsto {F : Filter ℝ} {u : ℝ → lv.K} {p q : lv.K}
    (hp : MapClusterPt p F u) (hq : Tendsto u F (𝓝 q)) : p = q := by
  have : ClusterPt p (𝓝 q) := ClusterPt.mono hp hq
  by_contra hne
  exact (clusterPt_iff_not_disjoint.1 this) (disjoint_nhds_nhds.2 hne)

theorem tendsto_γ {F : Filter ℝ} {a : ℝ} (ha : 0 ≤ a) (h : Tendsto σ F (𝓝 a)) :
    Tendsto γ F (𝓝 (pt a 0 ha le_rfl)) := by
  refine tendsto_subtype_rng.2 (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_)
    tendsto_const_nhds)
  fin_cases i
  · exact h
  · exact tendsto_const_nhds

theorem tendsto_σ_atBot : Tendsto σ atBot (𝓝 0) := by
  have h := tendsto_exp_atBot.div ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_exp_atBot)
    (by norm_num : (1 : ℝ) + 0 ≠ 0)
  refine (by simpa using h : Tendsto (rexp / fun x => 1 + rexp x) atBot (𝓝 0)).congr
    fun s => ?_
  rfl

theorem tendsto_σ_atTop : Tendsto σ atTop (𝓝 1) := by
  have h : Tendsto (fun s => 1 / (exp (-s) + 1)) atTop (𝓝 (1 / (0 + 1))) :=
    tendsto_const_nhds.div ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add
      tendsto_const_nhds) (by norm_num)
  refine (by simpa using h : Tendsto (fun s => 1 / (exp (-s) + 1)) atTop (𝓝 1)).congr fun s => ?_
  rw [σ, exp_neg]
  field_simp

/-- **The edge criterion applies**: the trajectory from `(0, 0) ∈ F(∅)` to `(1, 0) ∈ F({0})`
gives the edge `∅ → {0}`, in agreement with `adj_empty_zero`. -/
example : ∃ (hS : (∅ : Finset (Fin 2)) ∈ lv.subcommunities lvFlow)
    (hT : ({0} : Finset (Fin 2)) ∈ lv.subcommunities lvFlow),
    (lv.invasionGraph lvFlow).Adj ⟨∅, hS⟩ ⟨{0}, hT⟩ := by
  refine lv.invasionGraph_adj_of_trajectory lvFlow_isSolutionSemiflow continuous_lv_f
    isCompact_square (invasionRatesNonzero square) invasionSignsAgree γ_trajectory
    (fun s => ⟨⟨(⟨σ s, σ_nonneg s, σ_le_one s⟩, ⟨0, le_rfl, zero_le_one⟩), rfl⟩, ?_⟩)
    (fun p hp => ?_) (fun p hp => ?_) (by decide)
  · simp [EcologicalModel.extinctionSet, Fin.prod_univ_two, γ, density_pt1]
  · rw [eq_of_mapClusterPt_of_tendsto hp (tendsto_γ le_rfl tendsto_σ_atBot)]
    intro j
    fin_cases j <;> simp [density_pt0, density_pt1]
  · rw [eq_of_mapClusterPt_of_tendsto hp (tendsto_γ zero_le_one tendsto_σ_atTop)]
    intro j
    fin_cases j <;> simp [density_pt0, density_pt1]

/-! ### A community without dynamics: the second condition alone fails -/

/-- A community in which nothing changes: `f₀ = f₁ = 0` and `g = 0`. -/
noncomputable def still : EcologicalModel 2 E0 where
  f _ _ := 0
  g _ := 0
  Y := univ

/-- The identity semiflow of the state space of `still`. -/
noncomputable abbrev stillFlow : Flow ℝ≥0 still.K := Flow.id ℝ≥0 still.K

/-- Every state of `still` is at rest, so the identity semiflow solves its equations. -/
theorem stillFlow_isSolutionSemiflow : still.IsSolutionSemiflow stillFlow := by
  intro z t _
  have hfield : still.field (stillFlow t.toNNReal z) = 0 := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp [EcologicalModel.field, still]
  rw [hfield]
  exact hasDerivWithinAt_const t (Ici 0) (z : (Fin 2 → ℝ) × E0)

/-- The state `(a, b)` of the state space of `still`. -/
def stillPt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : still.K :=
  ⟨(![a, b], 0), fun i _ => by fin_cases i <;> simpa, mem_univ _⟩

theorem still_speciesSupport_dirac {p : still.K} {S : Finset (Fin 2)} (hp : p ∈ still.face S) :
    still.speciesSupport (Measure.dirac p) = S :=
  still.speciesSupport_eq_of_measure_face_eq_one
    (by rw [Measure.dirac_apply' _ (still.measurableSet_face S), indicator_of_mem hp, Pi.one_apply])

theorem still_mem_empty : (∅ : Finset (Fin 2)) ∈ still.subcommunities stillFlow :=
  ⟨by decide, _, isExtremeInvariant_dirac (fun _ => measurable_id) fun _ => rfl,
    still_speciesSupport_dirac (p := stillPt 0 0 le_rfl le_rfl) fun j => by
      fin_cases j <;> simp [stillPt, EcologicalModel.density]⟩

theorem still_mem_zero : ({0} : Finset (Fin 2)) ∈ still.subcommunities stillFlow :=
  ⟨by decide, _, isExtremeInvariant_dirac (fun _ => measurable_id) fun _ => rfl,
    still_speciesSupport_dirac (p := stillPt 1 0 zero_le_one le_rfl) fun j => by
      fin_cases j <;> simp [stillPt, EcologicalModel.density]⟩

theorem still_growthRate (μ : Measure still.K) (i : Fin 2) : still.growthRate μ i = 0 :=
  integral_zero _ _

/-- Every invasion sign of `still` is `0`, as its growth rates vanish. -/
theorem still_invasionSign (i : Fin 2) (S : Finset (Fin 2)) :
    still.invasionSign stillFlow i S = 0 := by
  unfold EcologicalModel.invasionSign
  split_ifs <;> simp [still_growthRate]

/-- The pair `∅ → {0}` of `still` meets the first condition (`∅ ≠ {0}`) and the third (no species
is lost). -/
example : (∅ : Finset (Fin 2)) ≠ {0} ∧
    ∀ i ∈ (∅ : Finset (Fin 2)) \ {0}, still.invasionSign stillFlow i {0} < 0 :=
  ⟨by decide, fun i hi => by simp at hi⟩

/-- No edge `∅ → {0}` in `still`: the second condition fails, as `r₀(∅) = 0`. A definition without
the second condition, or with `0 ≤ r_j(S)` in place of `0 < r_j(S)`, would have this edge. -/
theorem still_not_adj_empty_zero :
    ¬ (still.invasionGraph stillFlow).Adj ⟨∅, still_mem_empty⟩ ⟨{0}, still_mem_zero⟩ := by
  rintro ⟨-, h2, -⟩
  have := h2 0 (by decide)
  rw [still_invasionSign] at this
  exact lt_irrefl _ this

end DomainsTest.Biology.Dynamics.InvasionGraph
