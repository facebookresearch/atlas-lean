/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Environment

import Mathlib.Tactic

/-!
# Homogenization of the equilibrium density

For almost every environment, the lattice averages of the one-site mean at a prescribed macroscopic
fugacity converge to the macroscopic density `macroDensity`.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real

variable {d : ℕ} {g : ℕ → ℝ} {gs g0 a b : ℝ}

private theorem coe_projIcc_of_mem (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) :
    (projIcc a b hab t : ℝ) = t := by rw [projIcc_of_mem hab ht]

private theorem continuous_siteMean_max (hg : IsRate g gs g0) :
    Continuous fun x : ℝ => siteMean g (max x 0) :=
  (continuousOn_siteMean hg).comp_continuous (continuous_id.max continuous_const)
    fun _ => le_max_right _ _

/-- Mean of the one-site marginal at the fugacity `i / M` divided by the projection of `j / M + r`
onto `[a, b]`. -/
private noncomputable def envMean (g : ℕ → ℝ) (hab : a ≤ b) (M i j : ℕ) (r : ℝ) : ℝ :=
  siteMean g ((i : ℝ) / M / projIcc a b hab ((j : ℝ) / M + r))

private theorem measurable_siteMean_projIcc (hg : IsRate g gs g0) (ha : 0 < a) (hab : a ≤ b)
    {X : Type*} [MeasurableSpace X] {α β : X → ℝ} (hα : Measurable α) (hα0 : ∀ x, 0 ≤ α x)
    (hβ : Measurable β) : Measurable fun x => siteMean g (α x / projIcc a b hab (β x)) := by
  have h1 : (fun x => siteMean g (α x / projIcc a b hab (β x))) =
      (fun x : ℝ => siteMean g (max x 0)) ∘ fun x => α x / projIcc a b hab (β x) := by
    funext x
    simp only [Function.comp_apply]
    rw [max_eq_left (div_nonneg (hα0 x) (ha.le.trans ((projIcc a b hab _).2).1))]
  rw [h1]
  exact (continuous_siteMean_max hg).measurable.comp
    (hα.div ((continuous_subtype_val.comp continuous_projIcc).measurable.comp hβ))

private theorem siteMean_div_mem (hg : IsRate g gs g0) (ha : 0 < a) {c t : ℝ} (hc : 0 ≤ c)
    (ht : t ∈ Icc a b) : siteMean g (c / t) ∈ Icc (c / (b * gs)) (c / (a * g0)) := by
  have ht0 : 0 < t := ha.trans_le ht.1
  have hg0 := hg.slope_pos
  have hgs := hg.lip_pos
  constructor
  · refine le_trans ?_ (le_siteMean hg (div_nonneg hc ht0.le))
    rw [div_div]
    exact div_le_div_of_nonneg_left hc (by positivity) (mul_le_mul_of_nonneg_right ht.2 hgs.le)
  · refine (siteMean_le hg (div_nonneg hc ht0.le)).trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left hc (by positivity) (mul_le_mul_of_nonneg_right ht.1 hg0.le)

section Env

variable {v : Torus d → ℝ} {m : Measure (Env d)} [IsProbabilityMeasure m]

omit [IsProbabilityMeasure m] in
/-- For almost every field `q`, `v u + q 0` lies in `[a, b]` at every point `u` of the torus. -/
theorem ae_env_mem (hv : Continuous v)
    (hm_stat : ∀ z : Fin d → ℤ, MeasurePreserving (fun q => envShift q z) m m)
    (hp_bdd : ∀ᵐ q ∂m, ∀ N : ℕ, ∀ x : Site d N, chemEnv v q x ∈ Icc a b) :
    ∀ᵐ q ∂m, ∀ u : Torus d, v u + q 0 ∈ Icc a b := by
  have h1 : ∀ (N : ℕ) (x : Site d N), ∀ᵐ q ∂m, v (siteEmbed x) + q 0 ∈ Icc a b := by
    intro N x
    have hset : MeasurableSet {q : Env d | v (siteEmbed x) + q 0 ∈ Icc a b} :=
      measurableSet_Icc.preimage ((measurable_pi_apply 0).const_add _)
    have h2 := (hm_stat (siteInt x)).measure_preimage hset.compl.nullMeasurableSet
    have h3 : m ((fun q => envShift q (siteInt x)) ⁻¹'
        {q : Env d | v (siteEmbed x) + q 0 ∈ Icc a b}ᶜ) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hp_bdd)
      intro q hq hall
      refine hq ?_
      have := hall N x
      simpa [chemEnv, envShift] using this
    rw [h3] at h2
    exact ae_iff.2 h2.symm
  have h2 : ∀ᵐ q ∂m, ∀ (N : ℕ) (x : Site d N), v (siteEmbed x) + q 0 ∈ Icc a b :=
    ae_all_iff.2 fun N => ae_all_iff.2 fun x => h1 N x
  filter_upwards [h2] with q hq u
  have h3 : Tendsto (fun n : ℕ => siteEmbed (cell (n + 1) u)) atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_siteEmbed_cell_le (N := n + 1) u) ?_
    exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  exact isClosed_Icc.mem_of_tendsto (((hv.tendsto u).comp h3).add_const (q 0))
    (Eventually.of_forall fun n => hq (n + 1) _)

omit [IsProbabilityMeasure m] in
private theorem macroDensity_eq (hab : a ≤ b)
    (hmem : ∀ᵐ q ∂m, ∀ u : Torus d, v u + q 0 ∈ Icc a b) (u : Torus d)
    (c : ℝ) :
    macroDensity v m g u c = ∫ q, siteMean g (c / projIcc a b hab (v u + q 0)) ∂m := by
  refine integral_congr_ae (hmem.mono fun q hq => ?_)
  simp only
  rw [coe_projIcc_of_mem hab (hq u)]

private theorem integrable_siteMean_projIcc (hg : IsRate g gs g0) (ha : 0 < a) (hab : a ≤ b) {c : ℝ}
    (hc : 0 ≤ c) (t : ℝ) : Integrable
      (fun q : Env d => siteMean g (c / projIcc a b hab (t + q 0))) m := by
  have h0 : Measurable fun q : Env d => q 0 := measurable_pi_apply 0
  refine Integrable.of_bound (measurable_siteMean_projIcc hg ha hab measurable_const (fun _ => hc)
    (h0.const_add t)).aestronglyMeasurable (c / (a * g0))
    (Eventually.of_forall fun q => ?_)
  have h1 := siteMean_div_mem hg ha hc ((projIcc a b hab (t + q 0)).2)
  have h2 : 0 ≤ c / (b * gs) :=
    div_nonneg hc (mul_nonneg (ha.le.trans hab) hg.lip_pos.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (h2.trans h1.1)]
  exact h1.2

/-- The macroscopic density at a fugacity `c ≥ 0` lies in `[c / (b * gs), c / (a * g0)]`. -/
theorem macroDensity_mem (hg : IsRate g gs g0) (ha : 0 < a) (hab : a ≤ b)
    (hmem : ∀ᵐ q ∂m, ∀ u : Torus d, v u + q 0 ∈ Icc a b) (u : Torus d) {c : ℝ} (hc : 0 ≤ c) :
    macroDensity v m g u c ∈ Icc (c / (b * gs)) (c / (a * g0)) := by
  rw [macroDensity_eq hab hmem]
  have hi := integrable_siteMean_projIcc (m := m) hg ha hab hc (v u)
  constructor
  · have h1 := integral_mono (integrable_const (c / (b * gs))) hi
      fun q => (siteMean_div_mem hg ha hc ((projIcc a b hab (v u + q 0)).2)).1
    simpa using h1
  · have h1 := integral_mono hi (integrable_const (c / (a * g0)))
      fun q => (siteMean_div_mem hg ha hc ((projIcc a b hab (v u + q 0)).2)).2
    simpa using h1

/-- The macroscopic density at a measurable fugacity `ψ ≥ 0` is measurable in space. -/
theorem measurable_macroDensity (hg : IsRate g gs g0) (ha : 0 < a) (hab : a ≤ b)
    (hv : Continuous v) (hmem : ∀ᵐ q ∂m, ∀ u : Torus d, v u + q 0 ∈ Icc a b)
    {ψ : Torus d → ℝ} (hψ : Measurable ψ) (hψ0 : ∀ u, 0 ≤ ψ u) :
    Measurable fun u => macroDensity v m g u (ψ u) := by
  simp only [macroDensity_eq hab hmem]
  have h1 : Measurable fun z : Torus d × Env d =>
      siteMean g (ψ z.1 / projIcc a b hab (v z.1 + z.2 0)) :=
    measurable_siteMean_projIcc hg ha hab (hψ.comp measurable_fst) (fun z => hψ0 z.1)
      ((hv.measurable.comp measurable_fst).add ((measurable_pi_apply 0).comp measurable_snd))
  exact (h1.stronglyMeasurable.integral_prod_right (ν := m)).measurable

-- Convergence, for almost every environment, of the averages of a countable family of functions of
-- the field against every Fourier mode.
private theorem ae_tendsto_envMean (hg : IsRate g gs g0) (ha : 0 < a) (hab : a ≤ b)
    (hm_stat : ∀ z : Fin d → ℤ, MeasurePreserving (fun q => envShift q z) m m)
    (hm_erg : IsErgodicField d m) :
    ∀ᵐ q ∂m, ∀ (M i j : ℕ) (k : Fin d → ℤ) (σ : Bool),
      Tendsto (fun n : ℕ => ∫ u, mode k σ u * envMean g hab M i j (q (siteInt (cell (n + 1) u)))
        ∂torusVolume d) atTop
        (𝓝 ((∫ u, mode k σ u ∂torusVolume d) * ∫ q, envMean g hab M i j (q 0) ∂m)) := by
  refine ae_all_iff.2 fun M => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
    ae_all_iff.2 fun σ => ?_
  have hc : (0 : ℝ) ≤ (i : ℝ) / M := by positivity
  refine ae_tendsto_mode_env hm_stat hm_erg k σ (F := envMean g hab M i j)
    (measurable_siteMean_projIcc hg ha hab measurable_const (fun _ => hc)
      (measurable_id.const_add _)) (CF := (i : ℝ) / M / (a * g0)) fun r => ?_
  have h1 := siteMean_div_mem hg ha hc ((projIcc a b hab ((j : ℝ) / M + r)).2)
  have h2 : 0 ≤ (i : ℝ) / M / (b * gs) :=
    div_nonneg hc (mul_nonneg (ha.le.trans hab) hg.lip_pos.le)
  rw [envMean, abs_of_nonneg (h2.trans h1.1)]
  exact h1.2

/-- Homogenization: for almost every field, `envDiff` to the macroscopic density tends to `0`. -/
theorem ae_tendsto_envDiff (hg : IsRate g gs g0) (ha : 0 < a) (hab : a ≤ b) (hv : Continuous v)
    (hv0 : ∀ u, 0 ≤ v u)
    (hm_stat : ∀ z : Fin d → ℤ, MeasurePreserving (fun q => envShift q z) m m)
    (hm_erg : IsErgodicField d m)
    (hp_bdd : ∀ᵐ q ∂m, ∀ N : ℕ, ∀ x : Site d N, chemEnv v q x ∈ Icc a b) :
    ∀ᵐ q ∂m, ∀ (ψ : Torus d → ℝ) (A0 : ℝ), Measurable ψ → (∀ u, 0 ≤ ψ u) → (∀ u, ψ u ≤ A0) →
      ∀ h : Torus d → ℝ, Measurable h → (∃ C, ∀ u, |h u| ≤ C) →
      Tendsto (fun n : ℕ => envDiff g (chemEnv v q : Site d (n + 1) → ℝ) ψ
        (fun u => macroDensity v m g u (ψ u)) h) atTop (𝓝 0) := by
  have hmem := ae_env_mem hv hm_stat hp_bdd
  have hg0 := hg.slope_pos
  have hgs := hg.lip_pos
  have hb : 0 < b := ha.trans_le hab
  filter_upwards [hp_bdd, ae_tendsto_envMean hg ha hab hm_stat hm_erg] with q hq hqF
  intro ψ A0 hψ hψ0 hψA h hh ⟨Ch, hCh⟩
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
  have hA0 : 0 ≤ A0 := (hψ0 0).trans (hψA 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε₁ : ℝ := ε / (8 * (Ch + 1))
  have hε₁ : 0 < ε₁ := by positivity
  -- uniform continuity of the one-site mean in the fugacity and the environment
  have hΘ : ContinuousOn (fun z : ℝ × ℝ => siteMean g (z.1 / z.2))
      (Icc (0 : ℝ) A0 ×ˢ Icc a b) := by
    refine (continuousOn_siteMean hg).comp (continuousOn_fst.div continuousOn_snd fun z hz =>
      (ha.trans_le hz.2.1).ne') fun z hz => ?_
    exact div_nonneg hz.1.1 (ha.le.trans hz.2.1)
  have hΘu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΘ
  obtain ⟨δ, hδ, hδΘ⟩ := Metric.uniformContinuousOn_iff.1 hΘu ε₁ hε₁
  have key : ∀ {α α' t t' : ℝ}, α ∈ Icc 0 A0 → α' ∈ Icc 0 A0 → t ∈ Icc a b → t' ∈ Icc a b →
      |α - α'| < δ → |t - t'| < δ → |siteMean g (α / t) - siteMean g (α' / t')| ≤ ε₁ := by
    intro α α' t t' h1 h2 h3 h4 h5 h6
    have := hδΘ (α, t) ⟨h1, h3⟩ (α', t') ⟨h2, h4⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h5 h6)
    rw [Real.dist_eq] at this
    exact this.le
  -- a fine scale
  obtain ⟨M', hM'⟩ := exists_nat_one_div_lt (half_pos hδ)
  set M : ℕ := M' + 1
  have hM : (0 : ℝ) < (M : ℝ) := by positivity
  have hM1 : 1 / (M : ℝ) < δ / 2 := by simpa only [M, Nat.cast_add, Nat.cast_one] using hM'
  have hfloor : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ t - (⌊t * M⌋₊ : ℝ) / M ∧ t - (⌊t * M⌋₊ : ℝ) / M ≤ 1 / M := by
    intro t ht
    have h1 := Nat.floor_le (mul_nonneg ht hM.le)
    have h2 := (Nat.lt_floor_add_one (t * M)).le
    have e : t - (⌊t * M⌋₊ : ℝ) / M = (t * M - ⌊t * M⌋₊) / M := by field_simp
    rw [e]
    exact ⟨div_nonneg (by linarith) hM.le, div_le_div_of_nonneg_right (by linarith) hM.le⟩
  -- the environment inside the cells
  obtain ⟨V, hV⟩ := isCompact_univ.exists_bound_of_continuousOn (s := univ) hv.continuousOn
  have hVu : ∀ u, v u ≤ V := fun u => (le_abs_self _).trans (hV u trivial)
  obtain ⟨δ', hδ', hδv⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hv) (δ / 2) (half_pos hδ)
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hδ'
  have hvcell : ∀ n ≥ n₁, ∀ u : Torus d, |v (siteEmbed (cell (n + 1) u)) - v u| < δ / 2 := by
    intro n hn u
    rw [← Real.dist_eq]
    refine hδv ((dist_siteEmbed_cell_le (N := n + 1) u).trans_lt (lt_of_le_of_lt ?_ hn₁))
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by
      have : (n₁ : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith)
  -- piecewise constant approximation
  set iu : Torus d → ℕ := fun u => ⌊ψ u * M⌋₊
  set ju : Torus d → ℕ := fun u => ⌊v u * M⌋₊
  have hium : Measurable iu := Nat.measurable_floor.comp (hψ.mul_const _)
  have hjum : Measurable ju := Nat.measurable_floor.comp (hv.measurable.mul_const _)
  set I : ℕ := ⌊A0 * M⌋₊ + 1
  set J : ℕ := ⌊V * M⌋₊ + 1
  have hiuI : ∀ u, iu u ∈ Finset.range I := fun u => Finset.mem_range.2
    (Nat.lt_succ_of_le (Nat.floor_le_floor (mul_le_mul_of_nonneg_right (hψA u) hM.le)))
  have hjuJ : ∀ u, ju u ∈ Finset.range J := fun u => Finset.mem_range.2
    (Nat.lt_succ_of_le (Nat.floor_le_floor (mul_le_mul_of_nonneg_right (hVu u) hM.le)))
  set E : ℕ → ℕ → ℝ := fun i j => ∫ q, envMean g hab M i j (q 0) ∂m
  have hiA : ∀ u, (iu u : ℝ) / M ∈ Icc 0 A0 := fun u => ⟨by positivity, by
    have := (hfloor (hψ0 u)).1
    simp only [iu]
    linarith [hψA u]⟩
  have hiψ : ∀ u, |ψ u - (iu u : ℝ) / M| < δ := fun u => by
    have := hfloor (hψ0 u)
    simp only [iu]
    rw [abs_of_nonneg this.1]
    linarith
  -- comparison on the lattice
  have hlat : ∀ n ≥ n₁, ∀ u, |siteMean g (ψ u / chemEnv v q (cell (n + 1) u)) -
      envMean g hab M (iu u) (ju u) (q (siteInt (cell (n + 1) u)))| ≤ ε₁ := by
    intro n hn u
    have h1 := hq (n + 1) (cell (n + 1) u)
    refine key ⟨hψ0 u, hψA u⟩ (hiA u) h1 ((projIcc a b hab _).2) (hiψ u) ?_
    conv_lhs => rw [← coe_projIcc_of_mem hab h1]
    refine (abs_projIcc_sub_projIcc hab).trans_lt ?_
    have h2 := hvcell n hn u
    have h3 := hfloor (hv0 u)
    have e : chemEnv v q (cell (n + 1) u) -
        ((ju u : ℝ) / M + q (siteInt (cell (n + 1) u))) =
        (v (siteEmbed (cell (n + 1) u)) - v u) + (v u - (ju u : ℝ) / M) := by
      simp only [chemEnv]; ring
    rw [e]
    refine (abs_add_le _ _).trans_lt ?_
    have h4 : |v u - (ju u : ℝ) / M| ≤ 1 / M := by
      simp only [ju]
      rw [abs_of_nonneg h3.1]
      exact h3.2
    linarith
  -- comparison of the means
  have hmac : ∀ u, |macroDensity v m g u (ψ u) - E (iu u) (ju u)| ≤ ε₁ := by
    intro u
    rw [macroDensity_eq hab hmem]
    have i1 := integrable_siteMean_projIcc (m := m) hg ha hab (hψ0 u) (v u)
    have i2 : Integrable (fun q : Env d => envMean g hab M (iu u) (ju u) (q 0)) m :=
      integrable_siteMean_projIcc hg ha hab (hiA u).1 _
    simp only [E]
    rw [← integral_sub i1 i2]
    refine abs_integral_le_integral_abs.trans ?_
    have h1 := integral_mono (i1.sub i2).abs (integrable_const ε₁) fun q' => by
      simp only [Pi.sub_apply]
      refine key ⟨hψ0 u, hψA u⟩ (hiA u) ((projIcc a b hab _).2) ((projIcc a b hab _).2) (hiψ u) ?_
      refine (abs_projIcc_sub_projIcc hab).trans_lt ?_
      have h3 := hfloor (hv0 u)
      have e : v u + q' 0 - ((ju u : ℝ) / M + q' 0) = v u - (ju u : ℝ) / M := by ring
      rw [e]
      simp only [ju]
      rw [abs_of_nonneg h3.1]
      linarith
    simpa using h1
  -- the piecewise constant part
  set ind : ℕ → ℕ → Torus d → ℝ := fun i j u => if iu u = i ∧ ju u = j then h u else 0
  have hindm : ∀ i j, Measurable (ind i j) := fun i j =>
    Measurable.ite ((hium (measurableSet_singleton i)).inter (hjum (measurableSet_singleton j)))
      hh measurable_const
  have hindi : ∀ i j, Integrable (ind i j) (torusVolume d) := fun i j =>
    integrable_of_bdd (hindm i j) (C := Ch) fun u => by
      simp only [ind]
      split_ifs
      · exact hCh u
      · simpa using hCh0
  have hFb : ∀ i j r, |envMean g hab M i j r| ≤ (i : ℝ) / M / (a * g0) := fun i j r => by
    have hc : (0 : ℝ) ≤ (i : ℝ) / M := by positivity
    have h1 := siteMean_div_mem hg ha hc ((projIcc a b hab ((j : ℝ) / M + r)).2)
    have h2 : 0 ≤ (i : ℝ) / M / (b * gs) := by positivity
    rw [envMean, abs_of_nonneg (h2.trans h1.1)]
    exact h1.2
  have hEb : ∀ i j, |E i j| ≤ (i : ℝ) / M / (a * g0) := fun i j => by
    refine abs_integral_le_integral_abs.trans ?_
    have h1 := integral_mono (μ := m) (f := fun q => |envMean g hab M i j (q 0)|)
      (integrable_siteMean_projIcc hg ha hab (show (0 : ℝ) ≤ (i : ℝ) / M by positivity) _).abs
      (integrable_const ((i : ℝ) / M / (a * g0))) fun q' => hFb i j _
    simpa using h1
  have hlim : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J,
      ∫ u, ind i j u * (envMean g hab M i j (q (siteInt (cell (n + 1) u))) - E i j)
        ∂torusVolume d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J,
        ∫ u, ind i j u * (envMean g hab M i j (q (siteInt (cell (n + 1) u))) - E i j)
          ∂torusVolume d) atTop
        (𝓝 (∑ _i ∈ Finset.range I, ∑ _j ∈ Finset.range J, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        tendsto_of_modes (C := (i : ℝ) / M / (a * g0))
          (w := fun n u => envMean g hab M i j (q (siteInt (cell (n + 1) u))))
          (fun n => (measurable_of_countable fun x : Site d (n + 1) =>
            envMean g hab M i j (q (siteInt x))).comp measurable_cell)
          (fun n u => hFb i j _) (hEb i j) (fun k σ => hqF M i j k σ) (hindi i j)
    simpa using h1
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have hn1 := (le_max_left _ _).trans hn
  have h2 := hn₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  -- decomposition
  set Dn : Torus d → ℝ := fun u => ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J,
    ind i j u * (envMean g hab M i j (q (siteInt (cell (n + 1) u))) - E i j)
  have hDn : ∀ u, Dn u = h u * (envMean g hab M (iu u) (ju u) (q (siteInt (cell (n + 1) u))) -
      E (iu u) (ju u)) := by
    intro u
    simp only [Dn]
    rw [Finset.sum_eq_single_of_mem (iu u) (hiuI u) fun i _ hi => Finset.sum_eq_zero fun j _ => by
      simp only [ind]
      rw [ite_eq_right fun hc => hi hc.1.symm, zero_mul],
      Finset.sum_eq_single_of_mem (ju u) (hjuJ u) fun j _ hj => by
        simp only [ind]
        rw [ite_eq_right fun hc => hj hc.2.symm, zero_mul]]
    simp only [ind, and_self, ite_true]
  have iterm : ∀ i j, Integrable (fun u => ind i j u *
      (envMean g hab M i j (q (siteInt (cell (n + 1) u))) - E i j)) (torusVolume d) := fun i j =>
    (hindi i j).mul_bdd (c := 2 * ((i : ℝ) / M / (a * g0)))
      (((measurable_of_countable fun x : Site d (n + 1) =>
        envMean g hab M i j (q (siteInt x))).comp measurable_cell).sub
          measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun u => (abs_sub _ _).trans (by
        have h3 := hFb i j (q (siteInt (cell (n + 1) u)))
        have h4 := hEb i j
        linarith))
  have iDn : Integrable Dn (torusVolume d) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iterm i j
  have hDnint : ∫ u, Dn u ∂torusVolume d = ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J,
      ∫ u, ind i j u * (envMean g hab M i j (q (siteInt (cell (n + 1) u))) - E i j)
        ∂torusVolume d := by
    simp only [Dn]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iterm i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => iterm i j
  rw [← hDnint] at h2
  -- the full integrand
  have hpt : ∀ u, |(siteMean g (ψ u / chemEnv v q (cell (n + 1) u)) -
      macroDensity v m g u (ψ u)) * h u - Dn u| ≤ 2 * ε₁ * Ch := by
    intro u
    rw [hDn]
    have e : (siteMean g (ψ u / chemEnv v q (cell (n + 1) u)) - macroDensity v m g u (ψ u)) * h u -
        h u * (envMean g hab M (iu u) (ju u) (q (siteInt (cell (n + 1) u))) - E (iu u) (ju u)) =
        ((siteMean g (ψ u / chemEnv v q (cell (n + 1) u)) -
          envMean g hab M (iu u) (ju u) (q (siteInt (cell (n + 1) u)))) -
          (macroDensity v m g u (ψ u) - E (iu u) (ju u))) * h u := by ring
    rw [e, abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans ?_) (hCh u) (abs_nonneg _) (by positivity)
    linarith [hlat n hn1 u, hmac u]
  have hp0 : ∀ x : Site d (n + 1), 0 < chemEnv v q x := fun x => ha.trans_le (hq (n + 1) x).1
  have iF : Integrable (fun u => (siteMean g (ψ u / chemEnv v q (cell (n + 1) u)) -
      macroDensity v m g u (ψ u)) * h u) (torusVolume d) := by
    have h3 : Measurable fun u => (siteMean g (ψ u / chemEnv v q (cell (n + 1) u)) -
        macroDensity v m g u (ψ u)) * h u - Dn u :=
      (((measurable_siteMean_div hg hp0 hψ hψ0).sub
        (measurable_macroDensity hg ha hab hv hmem hψ hψ0)).mul hh).sub (by
          refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
          exact (hindm i j).mul (((measurable_of_countable fun x : Site d (n + 1) =>
            envMean g hab M i j (q (siteInt x))).comp measurable_cell).sub measurable_const))
    have h4 := (integrable_of_bdd h3 hpt).add iDn
    refine h4.congr (Eventually.of_forall fun u => ?_)
    simp
  have h5 : envDiff g (chemEnv v q : Site d (n + 1) → ℝ) ψ
      (fun u => macroDensity v m g u (ψ u)) h = (∫ u, ((siteMean g (ψ u /
        chemEnv v q (cell (n + 1) u)) - macroDensity v m g u (ψ u)) * h u - Dn u)
          ∂torusVolume d) + ∫ u, Dn u ∂torusVolume d := by
    rw [integral_sub iF iDn, sub_add_cancel]
    rfl
  rw [h5]
  have h6 : |∫ u, ((siteMean g (ψ u / chemEnv v q (cell (n + 1) u)) -
      macroDensity v m g u (ψ u)) * h u - Dn u) ∂torusVolume d| ≤ 2 * ε₁ * Ch := by
    have h7 := norm_integral_le_of_norm_le_const (μ := torusVolume d)
      (f := fun u => (siteMean g (ψ u / chemEnv v q (cell (n + 1) u)) -
        macroDensity v m g u (ψ u)) * h u - Dn u) (C := 2 * ε₁ * Ch)
      (Eventually.of_forall fun u => (Real.norm_eq_abs _).trans_le (hpt u))
    simpa using h7
  have h8 : 2 * ε₁ * Ch ≤ ε / 4 := by
    have e : 2 * ε₁ * Ch = ε / 4 * (Ch / (Ch + 1)) := by simp only [ε₁]; field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h9 := abs_add_le (∫ u, ((siteMean g (ψ u / chemEnv v q (cell (n + 1) u)) -
      macroDensity v m g u (ψ u)) * h u - Dn u) ∂torusVolume d) (∫ u, Dn u ∂torusVolume d)
  linarith

end Env

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
