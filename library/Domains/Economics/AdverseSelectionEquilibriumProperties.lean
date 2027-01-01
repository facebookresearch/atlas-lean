/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.PerfectCompetitionWithAdverseSelection
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Sequences

/-!
# Properties of competitive equilibria with adverse selection

Prices converge uniformly on the finite menus. Testing zero profits against continuous
functions of the chosen contract gives cost balance in the limit. Behavioral buyers put
positive mass on every available contract, so a positive limiting price is supported by
an ordinary type that optimally chooses that contract and costs at least its price.
-/

@[expose] public section

open Filter MeasureTheory TopologicalSpace Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace WantedExt.Economics.AdverseSelectionEquilibriumProperties

open WantedExt.Economics.PerfectCompetitionWithAdverseSelection

section Prices

variable {X : Type*} [MetricSpace X] {s : ℕ → Finset X} {pn : ℕ → X → ℝ} {p : X → ℝ}

-- Splice a convergent subsequence of available contracts into a full approximating sequence.
private lemma price_subseq {x : X} {y : ℕ → X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hy : ∀ j, y j ∈ s (φ j)) (hyt : Tendsto y atTop (𝓝 x))
    (hd : ∃ u : ℕ → X, (∀ n, u n ∈ s n) ∧ Tendsto u atTop (𝓝 x))
    (hp : ∀ u : ℕ → X, (∀ n, u n ∈ s n) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => pn n (u n)) atTop (𝓝 (p x))) :
    Tendsto (fun j => pn (φ j) (y j)) atTop (𝓝 (p x)) := by
  classical
  obtain ⟨u, hu, hut⟩ := hd
  let v (n : ℕ) := if h : ∃ j, φ j = n then y h.choose else u n
  have hv (n : ℕ) : v n ∈ s n := by
    dsimp only [v]
    split_ifs with h
    · simpa only [h.choose_spec] using hy h.choose
    · exact hu n
  have hvt : Tendsto v atTop (𝓝 x) := by
    apply tendsto_def.2
    intro t ht
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hyt ht)
    change ∀ᶠ n in atTop, v n ∈ t
    have heu : ∀ᶠ n in atTop, u n ∈ t := hut ht
    filter_upwards [heu, eventually_ge_atTop (φ m)] with n hn hmn
    dsimp only [v]
    split_ifs with h
    · exact hm _ (hφ.le_iff_le.mp (h.choose_spec.symm ▸ hmn))
    · exact hn
  have hvφ (j : ℕ) : v (φ j) = y j := by
    have hex : ∃ i, φ i = φ j := ⟨j, rfl⟩
    simpa only [v, dite_eq_left hex] using congrArg y (hφ.injective hex.choose_spec)
  simpa only [Function.comp_def, hvφ] using (hp v hv hvt).comp hφ.tendsto_atTop

-- Convergence on every approximating sequence gives a uniform estimate near each point.
private lemma price_local (x : X)
    (hd : ∃ u : ℕ → X, (∀ n, u n ∈ s n) ∧ Tendsto u atTop (𝓝 x))
    (hp : ∀ u : ℕ → X, (∀ n, u n ∈ s n) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => pn n (u n)) atTop (𝓝 (p x))) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ s n, dist y x < δ → dist (pn n y) (p x) < ε := by
  by_contra! h
  have hbad (i : ℕ) := h (1 / ((i : ℝ) + 1)) (by positivity) i
  choose ns hns y hy hdist hfar using hbad
  obtain ⟨φ, hφ, hnsφ⟩ := strictMono_subseq_of_id_le hns
  have hnear : Tendsto y atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.2
    exact squeeze_zero (fun i => dist_nonneg) (fun i => (hdist i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := price_subseq hnsφ (fun j => hy (φ j)) (hnear.comp hφ.tendsto_atTop) hd hp
  obtain ⟨j, hj⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hlim) ε hε)
  exact (not_lt_of_ge (hfar (φ j))) (hj j le_rfl)

private lemma price_continuous
    (hd : ∀ x : X, ∃ u : ℕ → X, (∀ n, u n ∈ s n) ∧ Tendsto u atTop (𝓝 x))
    (hp : ∀ (x : X) (u : ℕ → X), (∀ n, u n ∈ s n) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => pn n (u n)) atTop (𝓝 (p x))) : Continuous p := by
  apply Metric.continuous_iff.2
  intro x ε hε
  obtain ⟨δ, hδ, N, hN⟩ := price_local x (hd x) (hp x) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {y} hxy => ?_⟩
  obtain ⟨u, hu, hut⟩ := hd y
  have hnear := hut.eventually (Metric.isOpen_ball.mem_nhds hxy)
  have hbound : ∀ᶠ n in atTop, dist (pn n (u n)) (p x) ≤ ε / 2 := by
    filter_upwards [hnear, eventually_ge_atTop N] with n hn hnN
    exact (hN n hnN _ (hu n) hn).le
  exact (le_of_tendsto ((hp y u hu hut).dist tendsto_const_nhds) hbound).trans_lt
    (half_lt_self hε)

-- Compactness upgrades convergence on the finite menus to uniform approximation there.
private lemma price_uniform [CompactSpace X] (hc : Continuous p)
    (hd : ∀ x : X, ∃ u : ℕ → X, (∀ n, u n ∈ s n) ∧ Tendsto u atTop (𝓝 x))
    (hp : ∀ (x : X) (u : ℕ → X), (∀ n, u n ∈ s n) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => pn n (u n)) atTop (𝓝 (p x))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ s n, dist (pn n y) (p y) < ε := by
  by_contra! h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop h
  choose y hy hfar using hbad
  obtain ⟨x, ψ, hψ, hyt⟩ := CompactSpace.tendsto_subseq y
  have hlim := price_subseq (hφ.comp hψ) (fun i => hy (ψ i)) hyt (hd x) (hp x)
  have hzero := hlim.dist ((hc.tendsto x).comp hyt)
  rw [dist_self] at hzero
  obtain ⟨i, hi⟩ := (hzero.eventually_lt_const hε).exists
  exact (not_lt_of_ge (hfar (ψ i))) hi

end Prices

-- Weak convergence preserves eventual concentration on a fixed closed set.
private lemma ae_closed_limit {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [HasOuterApproxClosed Z] {a : FiniteMeasure Z}
    {b : ℕ → FiniteMeasure Z} (hb : Tendsto b atTop (𝓝 a)) {F : Set Z} (hF : IsClosed F)
    (he : ∀ᶠ n in atTop, F ∈ ae (b n : Measure Z)) : F ∈ ae (a : Measure Z) := by
  have heq : (fun n => (b n : Measure Z) F) =ᶠ[atTop] fun n => (b n : Measure Z) univ := by
    filter_upwards [he] with n hn
    exact measure_congr ((show ∀ᵐ z ∂(b n : Measure Z), z ∈ F from hn).mono
      fun z hz => iff_of_true hz trivial)
  have hmass : Tendsto (fun n => (b n : Measure Z) univ) atTop (𝓝 ((a : Measure Z) univ)) := by
    simpa only [← FiniteMeasure.ennreal_mass] using (ENNReal.tendsto_coe.2 hb.mass)
  have hle := FiniteMeasure.limsup_measure_closed_le_of_tendsto hb hF
  rw [(hmass.congr' heq.symm).limsup_eq] at hle
  change (a : Measure Z) Fᶜ = 0
  rw [measure_compl hF.measurableSet (measure_ne_top _ _), tsub_eq_zero_of_le hle]

-- Any support point in the ordinary population is approximated by good ordinary buyers.
private lemma support_subseq {Y Z : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [HasOuterApproxClosed Z] {a : FiniteMeasure Y} {b : ℕ → FiniteMeasure Z}
    {j : Y → Z} (hj : Topology.IsOpenEmbedding j) {G : ℕ → Y → Prop}
    (hm : Measurable j) (hb : Tendsto b atTop (𝓝 (a.map j)))
    (hG : ∀ n, ∀ᵐ t ∂(b n : Measure Z), ∀ w, j w = t → G n w)
    {z : Y} (hz : z ∈ (a : Measure Y).support) :
    ∃ (φ : ℕ → ℕ) (v : ℕ → Y), StrictMono φ ∧ Tendsto v atTop (𝓝 z) ∧ ∀ i, G (φ i) (v i) := by
  have hchoose (i : ℕ) : ∃ n ≥ i, ∃ w ∈ Metric.ball z (1 / ((i : ℝ) + 1)), G n w := by
    by_contra! h
    let S := j '' Metric.ball z (1 / ((i : ℝ) + 1))
    have hS : IsOpen S := hj.isOpenMap _ Metric.isOpen_ball
    have hev : ∀ᶠ n in atTop, Sᶜ ∈ ae (b n : Measure Z) := by
      filter_upwards [eventually_ge_atTop i] with n hn
      filter_upwards [hG n] with t ht
      rintro ⟨w, hw, rfl⟩
      exact h n hn w hw (ht w rfl)
    have hnull := ae_closed_limit hb hS.isClosed_compl hev
    change ((a.map j : FiniteMeasure Z) : Measure Z) Sᶜᶜ = 0 at hnull
    rw [compl_compl, FiniteMeasure.toMeasure_map, Measure.map_apply hm hS.measurableSet,
      Set.preimage_image_eq _ hj.injective] at hnull
    exact (Measure.mem_support_iff_forall _ |>.1 hz _ (Metric.ball_mem_nhds z (by positivity))).ne'
      hnull
  choose ns hns w hw hG' using hchoose
  obtain ⟨ψ, hψ, hnsψ⟩ := strictMono_subseq_of_id_le hns
  have hwt : Tendsto w atTop (𝓝 z) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun i => dist_nonneg) (fun i => (hw i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨ns ∘ ψ, w ∘ ψ, hnsψ, hwt.comp hψ.tendsto_atTop, fun i => hG' (ψ i)⟩

section Ordinary

variable {Θ X : Type*} [MetricSpace Θ] [CompactSpace Θ] [SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MetricSpace X] [CompactSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]

-- Every ordinary purchase made in a finite-menu equilibrium is optimal on its menu.
private lemma buyer_optimal {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {ν : FiniteMeasure (Θ ⊕ X)} {U : X → ℝ → Θ → ℝ} {c : X → Θ → ℝ}
    {s : Finset X} {q : X → ℝ} {b : FiniteMeasure ((Θ ⊕ X) × X)}
    (hw : WeakEquilibrium (Θ ⊕ X) X ν (extendedUtility Θ X U) (extendedCost Θ X c) s q b) :
    ∀ᵐ z ∂(b : Measure ((Θ ⊕ X) × X)), ∀ w : Θ × X, (Sum.inl w.1, w.2) = z →
      w.2 ∈ s ∧ ∀ y ∈ s, U y (q y) w.1 ≤ U w.2 (q w.2) w.1 := by
  filter_upwards [hw.2.2.1, hw.2.2.2.2] with z hz ho
  rintro w rfl
  refine ⟨hz, fun y hy => ?_⟩
  exact EReal.coe_le_coe_iff.mp ((le_iSup (fun v : (s : Set X) =>
    extendedUtility Θ X U v (q v) (.inl w.1)) ⟨y, hy⟩).trans ho.ge)

private lemma support_optimal {s : ℕ → Finset X} {pn : ℕ → X → ℝ} {p : X → ℝ}
    {α : FiniteMeasure (Θ × X)} {b : ℕ → FiniteMeasure ((Θ ⊕ X) × X)} {U : X → ℝ → Θ → ℝ}
    (hU : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hb : Tendsto b atTop (𝓝 (α.map (fun z => (Sum.inl z.1, z.2)))))
    (hG : ∀ n, ∀ᵐ z ∂(b n : Measure ((Θ ⊕ X) × X)),
      ∀ w : Θ × X, (Sum.inl w.1, w.2) = z → w.2 ∈ s n ∧
        ∀ y ∈ s n, U y (pn n y) w.1 ≤ U w.2 (pn n w.2) w.1)
    (hd : ∀ x : X, ∃ u : ℕ → X, (∀ n, u n ∈ s n) ∧ Tendsto u atTop (𝓝 x))
    (hp : ∀ {x : X} {u : ℕ → X} {φ : ℕ → ℕ}, StrictMono φ → (∀ n, u n ∈ s (φ n)) →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n => pn (φ n) (u n)) atTop (𝓝 (p x)))
    {z : Θ × X} (hz : z ∈ (α : Measure (Θ × X)).support) (y : X) :
    U y (p y) z.1 ≤ U z.2 (p z.2) z.1 := by
  obtain ⟨φ, v, hφ, hv, hGv⟩ := support_subseq
    (Topology.IsOpenEmbedding.prodMap .inl .id) (measurable_inl.prodMap measurable_id)
    hb hG hz
  obtain ⟨u, hu, hut⟩ := hd y
  have hyt := hut.comp hφ.tendsto_atTop
  have hθ := (continuous_fst.tendsto z).comp hv
  have hx := (continuous_snd.tendsto z).comp hv
  have hq := hp hφ (fun n => (hGv n).1) hx
  have hr := hp hφ (fun n => hu (φ n)) hyt
  exact le_of_tendsto_of_tendsto'
    ((hU.tendsto _).comp ((hyt.prodMk_nhds hr).prodMk_nhds hθ))
    ((hU.tendsto _).comp ((hx.prodMk_nhds hq).prodMk_nhds hθ))
    (fun n => (hGv n).2 _ (hu (φ n)))

end Ordinary

-- Weight by the integrable cost before looking at the contract marginal.
private lemma density_test {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {μ : Measure Z} {Y : Z → X} (hY : Measurable Y) {f : Z → ℝ} (hf : Measurable f)
    (hpos : ∀ z, 0 ≤ f z) {g : X → ℝ} (hg : Measurable g) :
    (∫ x, g x ∂((μ.withDensity (fun z => ENNReal.ofReal (f z))).map Y)) =
      ∫ z, f z * g (Y z) ∂μ := by
  rw [integral_map hY.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]

-- Equality against continuous contract tests determines all conditional cost integrals.
private lemma conditional_of_tests {Z X : Type*} [MeasurableSpace Z] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure Z} [IsFiniteMeasure μ]
    {Y : Z → X} (hY : Measurable Y) {f : Z → ℝ} (hf : Measurable f) (hfi : Integrable f μ)
    (hf0 : ∀ z, 0 ≤ f z) {p : X → ℝ} (hp : Measurable p) (hpi : Integrable (p ∘ Y) μ)
    (hp0 : ∀ x, 0 ≤ p x) (ht : ∀ g : X →ᵇ ℝ,
      ∫ z, (p ∘ Y) z * g (Y z) ∂μ = ∫ z, f z * g (Y z) ∂μ) :
    (p ∘ Y) =ᵐ[μ] condExp (MeasurableSpace.comap Y inferInstance) μ f := by
  let mass (u : Z → ℝ) := (μ.withDensity (fun z => ENNReal.ofReal (u z))).map Y
  have finiteMass {u : Z → ℝ} (hi : Integrable u μ) (h0 : ∀ z, 0 ≤ u z) :
      IsFiniteMeasure (mass u) := by
    have hfin : IsFiniteMeasure (μ.withDensity (fun z => ENNReal.ofReal (u z))) :=
      isFiniteMeasure_withDensity
        ((lintegral_ofReal_ne_top_iff_integrable hi.1 (.of_forall h0)).2 hi)
    dsimp [mass]
    infer_instance
  have hpf := finiteMass hpi (fun z => hp0 (Y z))
  have hff := finiteMass hfi hf0
  have hmass : mass (p ∘ Y) = mass f := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    exact (density_test hY (hp.comp hY) (fun z => hp0 (Y z)) g.continuous.measurable).trans
      ((ht g).trans (density_test hY hf hf0 g.continuous.measurable).symm)
  refine ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hfi (fun _ _ _ => hpi.integrableOn) ?_
    ((hp.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable)
  rintro _ ⟨t, htm, rfl⟩ _
  let g := t.indicator (fun _ : X => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator htm
  have he := (density_test (μ := μ) hY (hp.comp hY) (fun z => hp0 (Y z)) hg).symm.trans
    ((congrArg (fun ν : Measure X => ∫ x, g x ∂ν) hmass).trans (density_test hY hf hf0 hg))
  have hi (v : Z → ℝ) : (fun z => v z * g (Y z)) = (Y ⁻¹' t).indicator v := by
    funext z
    by_cases hz : Y z ∈ t <;> simp [g, Set.indicator, hz]
  simpa only [hi, integral_indicator (hY htm)] using he

-- The cost is continuous separately on each (open and closed) summand of the type space.
private lemma extendedCost_continuous {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    {c : X → Θ → ℝ} (hc : Continuous (fun z : X × Θ => c z.1 z.2)) :
    Continuous (fun z : (Θ ⊕ X) × X => extendedCost Θ X c z.2 z.1) := by
  apply (Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff).2
  apply continuous_sum_dom.2
  exact ⟨hc.comp (continuous_snd.prodMk continuous_fst), continuous_const⟩

-- The error on each finite menu is measured in the nonnegative reals, including the empty menu.
private lemma menu_error {X : Type*} {s : ℕ → Finset X} {pn : ℕ → X → ℝ} {p : X → ℝ}
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ s n, dist (pn n y) (p y) < ε) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n, ∀ x ∈ s n, |pn n x - p x| ≤ r n := by
  let r (n : ℕ) := (s n).sup (fun x => nndist (pn n x) (p x))
  refine ⟨fun n => r n, Metric.tendsto_nhds.2 fun ε hε => ?_, fun n x hx => ?_⟩
  · filter_upwards [hu ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (r n).coe_nonneg]
    change r n < (⟨ε, hε.le⟩ : NNReal)
    exact (Finset.sup_lt_iff (show (0 : NNReal) < ⟨ε, hε.le⟩ from hε)).2 hn
  · exact_mod_cast (Finset.le_sup (f := fun x => nndist (pn n x) (p x)) hx)

-- The finite-menu conditional-expectation identity tested against a contract function.
private lemma conditional_test {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {μ : Measure Z} [IsFiniteMeasure μ] {Y : Z → X} (hY : Measurable Y)
    {f : Z → ℝ} (hfi : Integrable f μ) {q : X → ℝ}
    (hq : (q ∘ Y) =ᵐ[μ] condExp (MeasurableSpace.comap Y inferInstance) μ f)
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable ((g ∘ Y) * f) μ) :
    ∫ z, g (Y z) * q (Y z) ∂μ = ∫ z, g (Y z) * f z ∂μ := by
  have hpull := condExp_mul_of_stronglyMeasurable_left
    ((hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hgi hfi
  calc
    _ = ∫ z, condExp (MeasurableSpace.comap Y inferInstance) μ ((g ∘ Y) * f) z ∂μ :=
      integral_congr_ae <| by
        filter_upwards [hpull, hq] with z hz hqz using
          (congrArg (g (Y z) * ·) hqz).trans hz.symm
    _ = _ := integral_condExp hY.comap_le

-- Pass the cost identity to a weak limit, using uniform convergence only on the menus.
private lemma balance_test_limit {Z X : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Y : Z → X} (hY : Continuous Y) (hYm : Measurable Y)
    {a : FiniteMeasure Z} {b : ℕ → FiniteMeasure Z} (hb : Tendsto b atTop (𝓝 a))
    {s : ℕ → Finset X} {pn : ℕ → X → ℝ} {p : X → ℝ} {f : Z → ℝ} (hp : Continuous p)
    (hf : Continuous f) (hs : ∀ n, ∀ᵐ z ∂(b n : Measure Z), Y z ∈ s n)
    (hq : ∀ n, (pn n ∘ Y) =ᵐ[(b n : Measure Z)] condExp (MeasurableSpace.comap Y inferInstance)
      (b n : Measure Z) f) (hu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ s n, dist (pn n y) (p y) < ε)
    (g : X →ᵇ ℝ) :
    ∫ z, g (Y z) * p (Y z) ∂(a : Measure Z) = ∫ z, g (Y z) * f z ∂(a : Measure Z) := by
  obtain ⟨r, hr, herr⟩ := menu_error hu
  let gp : C(Z, ℝ) := ⟨fun z => g (Y z) * p (Y z), (g.continuous.comp hY).mul (hp.comp hY)⟩
  let gc : C(Z, ℝ) := ⟨fun z => g (Y z) * f z, (g.continuous.comp hY).mul hf⟩
  have hgc (n : ℕ) : Integrable gc (b n : Measure Z) :=
    gc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (n : ℕ) := conditional_test hYm
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hq n)
    g.continuous.measurable (hgc n)
  have hbnd (n : ℕ) : |(∫ z, gp z ∂(b n : Measure Z)) - ∫ z, gc z ∂(b n : Measure Z)| ≤
      ‖g‖ * r n * (b n).mass := by
    change |(∫ z, gp z ∂(b n : Measure Z)) - ∫ z, g (Y z) * f z ∂(b n : Measure Z)| ≤ _
    rw [← hn n, ← integral_sub]
    · have hnorm := norm_integral_le_of_norm_le_const (μ := (b n : Measure Z))
          (f := fun z => gp z - g (Y z) * pn n (Y z)) (C := ‖g‖ * r n) (by
            filter_upwards [hs n] with z hz
            dsimp [gp]
            rw [← mul_sub, abs_mul, abs_sub_comm]
            exact mul_le_mul (g.norm_coe_le_norm _) (herr n _ hz) (abs_nonneg _) (norm_nonneg _))
      simpa only [Real.norm_eq_abs, measureReal_def, ← FiniteMeasure.ennreal_mass,
        ENNReal.coe_toReal] using hnorm
    · exact gp.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (integrable_condExp.congr (hq n).symm).bdd_mul
        (g.continuous.measurable.comp hYm).aestronglyMeasurable
        (.of_forall fun z => g.norm_coe_le_norm (Y z))
  have hzero := (tendsto_const_nhds (x := ‖g‖)).mul hr |>.mul (NNReal.tendsto_coe.2 hb.mass)
  rw [mul_zero, zero_mul] at hzero
  have hlim := ((FiniteMeasure.continuous_integral_continuousMap gp).continuousAt.tendsto.comp
    hb).sub ((FiniteMeasure.continuous_integral_continuousMap gc).continuousAt.tendsto.comp hb)
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hlim.abs
    (squeeze_zero (fun _ => abs_nonneg _) hbnd hzero)))

-- Each available contract has an atom: its behavioral type must buy it.
private lemma contract_atom {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : FiniteMeasure Θ} {η : FiniteMeasure X} {s : Finset X}
    {U : X → ℝ → Θ → ℝ} {c : X → Θ → ℝ} {q : X → ℝ} {b : FiniteMeasure ((Θ ⊕ X) × X)}
    (hη : IsPerturbation X s η) (hw : WeakEquilibrium (Θ ⊕ X) X (μ.map Sum.inl + η.map Sum.inr)
      (extendedUtility Θ X U) (extendedCost Θ X c) s q b) {x : X} (hx : x ∈ s) :
    0 < (b : Measure ((Θ ⊕ X) × X)) (Prod.snd ⁻¹' {x}) := by
  classical
  let T : Set (Θ ⊕ X) := Sum.inr '' {x}
  have hT : MeasurableSet T := (measurableSet_singleton x).inr_image
  have hpos : 0 < (b : Measure ((Θ ⊕ X) × X)) (Prod.fst ⁻¹' T) := by
    rw [← Measure.map_apply measurable_fst hT, hw.2.1, FiniteMeasure.toMeasure_add,
      add_apply, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
      Measure.map_apply measurable_inr hT, show Sum.inr ⁻¹' T = {x} from
        preimage_image_eq _ Sum.inr_injective]
    exact (hη.2 x hx).trans_le le_add_self
  apply hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hw.2.2.2.2] with z hz hzt
  rcases hzt with ⟨y, hy, htype⟩
  obtain rfl : y = x := hy
  change z.2 = y
  by_contra hn
  have hmax := (le_iSup (fun v : (s : Set X) => extendedUtility Θ X U v (q v) z.1)
    ⟨y, hx⟩).trans hz.ge
  rw [← htype] at hmax
  change (if y = y then ⊤ else 0 : EReal) ≤ (if z.2 = y then ⊤ else 0) at hmax
  simp [hn] at hmax

-- On a positive-mass fiber the conditional cost is the mean cost, and some good buyer there
-- costs at least that mean.
private lemma fiber_buyer {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] {b : Measure Z} [IsFiniteMeasure b] {Y : Z → X}
    (hY : Measurable Y) {f : Z → ℝ} (hf : Integrable f b) {q : X → ℝ}
    (hq : (q ∘ Y) =ᵐ[b] condExp (MeasurableSpace.comap Y inferInstance) b f)
    {x : X} (hx : 0 < b (Y ⁻¹' {x})) {G : Z → Prop} (hG : ∀ᵐ z ∂b, G z) :
    ∃ z, Y z = x ∧ G z ∧ q x ≤ f z := by
  let F := Y ⁻¹' {x}
  have hFm : MeasurableSet F := hY (measurableSet_singleton x)
  have hFc : MeasurableSet[MeasurableSpace.comap Y inferInstance] F :=
    ⟨{x}, measurableSet_singleton x, rfl⟩
  have hbalance : (∫ z in F, f z ∂b) = ∫ _ in F, q x ∂b := by
    rw [← setIntegral_condExp hY.comap_le hf hFc]
    refine setIntegral_congr_ae hFm ?_
    filter_upwards [hq] with z hz hzx
    exact hz.symm.trans (congrArg q (show Y z = x from hzx))
  have havg : (⨍ z in F, f z ∂b) = q x := by
    rw [setAverage_eq, hbalance, setIntegral_const, smul_smul, inv_mul_cancel₀, one_smul]
    exact (ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)).ne'
  obtain ⟨z, ⟨hz, hfz⟩, hgz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_setAverage_le_pos hx.ne' (measure_ne_top _ _) hf.integrableOn).ne'
    (ae_restrict_of_ae hG)
  exact ⟨z, hz, hgz, havg ▸ hfz⟩

-- At almost every perturbed purchase, an ordinary buyer's type occurs in the projection of
-- the support of the limiting allocation: the ordinary type marginal never changed.
private lemma buyer_type {Θ X : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [SeparableSpace Θ]
    {μ : FiniteMeasure Θ} {α : FiniteMeasure (Θ × X)} {b : FiniteMeasure ((Θ ⊕ X) × X)}
    {η : FiniteMeasure X} (hα : (α : Measure (Θ × X)).map Prod.fst = (μ : Measure Θ))
    (hb : (b : Measure ((Θ ⊕ X) × X)).map Prod.fst =
      (μ.map Sum.inl + η.map Sum.inr : FiniteMeasure (Θ ⊕ X))) :
    ∀ᵐ z ∂(b : Measure ((Θ ⊕ X) × X)), ∀ θ : Θ, Sum.inl θ = z.1 →
      ∃ w : X, (θ, w) ∈ (α : Measure (Θ × X)).support := by
  let D := Prod.fst '' (α : Measure (Θ × X)).support
  have hD : IsClosed D := isClosedMap_fst_of_compactSpace _ Measure.isClosed_support
  let T : Set (Θ ⊕ X) := Sum.inl '' D ∪ Set.range Sum.inr
  have hT : MeasurableSet T := hD.measurableSet.inl_image.union
    (Set.image_univ ▸ (MeasurableSet.univ : MeasurableSet (univ : Set X)).inr_image)
  have hμD : D ∈ ae (μ : Measure Θ) := by
    rw [← hα, mem_ae_map_iff measurable_fst.aemeasurable hD.measurableSet]
    exact Filter.mem_of_superset Measure.support_mem_ae (fun z hz => mem_image_of_mem _ hz)
  have hgood : T ∈ ae ((b : Measure ((Θ ⊕ X) × X)).map Prod.fst) := by
    rw [hb, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map]
    apply ae_add_measure_iff.2
    constructor
    · apply (mem_ae_map_iff measurable_inl.aemeasurable hT).2
      exact Filter.mem_of_superset hμD (fun θ hθ => Or.inl (mem_image_of_mem _ hθ))
    · apply (mem_ae_map_iff measurable_inr.aemeasurable hT).2
      exact ae_of_all _ fun x => Or.inr ⟨x, rfl⟩
  filter_upwards [mem_ae_of_mem_ae_map measurable_fst.aemeasurable hgood] with z hz
  rintro θ he
  change z.1 ∈ T at hz
  rw [← he] at hz
  rcases hz with ⟨θ', ⟨⟨t, w⟩, htw, rfl⟩, heq⟩ | ⟨x, heq⟩
  · cases heq
    exact ⟨w, htw⟩
  · cases heq

section Perturbed

variable {Θ X : Type*} [MetricSpace Θ] [CompactSpace Θ] [SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [MetricSpace X] [CompactSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]

-- A positive price is supported by an ordinary type, since behavioral buyers cost zero.
private lemma menu_price {μ : FiniteMeasure Θ} {α : FiniteMeasure (Θ × X)} {η : FiniteMeasure X}
    {s : Finset X} {U : X → ℝ → Θ → ℝ} {c : X → Θ → ℝ} {q : X → ℝ}
    {b : FiniteMeasure ((Θ ⊕ X) × X)} (hα : (α : Measure (Θ × X)).map Prod.fst = (μ : Measure Θ))
    (hc : Continuous (fun z : X × Θ => c z.1 z.2)) (hc0 : ∀ x θ, 0 ≤ c x θ)
    (hη : IsPerturbation X s η) (hw : WeakEquilibrium (Θ ⊕ X) X (μ.map Sum.inl + η.map Sum.inr)
      (extendedUtility Θ X U) (extendedCost Θ X c) s q b) {x : X} (hx : x ∈ s) :
    0 ≤ q x ∧ (0 < q x → ∃ w : Θ × X, w ∈ (α : Measure (Θ × X)).support ∧ q x ≤ c x w.1 ∧
      ∀ y ∈ s, U y (q y) w.1 ≤ U x (q x) w.1) := by
  have hm := contract_atom hη hw hx
  let f (z : (Θ ⊕ X) × X) := extendedCost Θ X c z.2 z.1
  have hf : ∀ z, 0 ≤ f z := by
    rintro ⟨θ | t, v⟩
    · exact hc0 _ _
    · exact le_rfl
  have hq : (q ∘ Prod.snd) =ᵐ[(b : Measure ((Θ ⊕ X) × X))]
      condExp (MeasurableSpace.comap Prod.snd inferInstance) b f := hw.2.2.2.1
  have hnonneg := (condExp_nonneg (m := MeasurableSpace.comap Prod.snd inferInstance)
    (μ := (b : Measure ((Θ ⊕ X) × X))) (.of_forall hf))
  obtain ⟨z, hz, hqz, hpos⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm.ne'
    (ae_restrict_of_ae (hq.and hnonneg))
  have hzx : z.2 = x := hz
  refine ⟨(show 0 ≤ q z.2 from le_trans hpos hqz.symm.le).trans (congrArg q hzx).le,
    fun hqx => ?_⟩
  have hfi : Integrable f b := (extendedCost_continuous hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨⟨θ | t, v⟩, hv, ⟨ht, ho⟩, hcost⟩ := fiber_buyer measurable_snd hfi hq hm
    ((buyer_type hα hw.2.1).and (buyer_optimal hw))
  · change v = x at hv
    subst v
    obtain ⟨w, hwθ⟩ := ht θ rfl
    exact ⟨(θ, w), hwθ, hcost, (ho (θ, x) rfl).2⟩
  · exact (not_lt_of_ge (show q x ≤ 0 from hcost) hqx).elim

-- A positive limiting price yields positive prices eventually on an approximating sequence.
-- Compactness lets the corresponding ordinary types and their support witnesses converge.
omit [SeparableSpace Θ] [BorelSpace Θ] [SeparableSpace X] [BorelSpace X] in
private lemma positive_price {s : ℕ → Finset X} {pn : ℕ → X → ℝ} {p : X → ℝ}
    {U : X → ℝ → Θ → ℝ} {c : X → Θ → ℝ} {α : FiniteMeasure (Θ × X)}
    (hU : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hc : Continuous (fun z : X × Θ => c z.1 z.2))
    (hd : ∀ x : X, ∃ u : ℕ → X, (∀ n, u n ∈ s n) ∧ Tendsto u atTop (𝓝 x))
    (hp : ∀ (x : X) (u : ℕ → X), (∀ n, u n ∈ s n) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => pn n (u n)) atTop (𝓝 (p x)))
    (hw : ∀ n, ∀ x ∈ s n, 0 < pn n x → ∃ w : Θ × X, w ∈ (α : Measure (Θ × X)).support ∧
      pn n x ≤ c x w.1 ∧ ∀ y ∈ s n, U y (pn n y) w.1 ≤ U x (pn n x) w.1)
    {x : X} (hx : 0 < p x) : ∃ w : Θ × X, w ∈ (α : Measure (Θ × X)).support ∧
      p x ≤ c x w.1 ∧ ∀ y, U y (p y) w.1 ≤ U x (p x) w.1 := by
  obtain ⟨u, hu, hut⟩ := hd x
  have hq := hp x u hu hut
  obtain ⟨φ, hφ, hpos⟩ := extraction_of_eventually_atTop (hq.eventually_const_lt hx)
  choose v hvs hvc hvu using fun n => hw (φ n) _ (hu _) (hpos n)
  obtain ⟨w, ψ, hψ, hv⟩ := CompactSpace.tendsto_subseq v
  have he := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have ht := (continuous_fst.tendsto w).comp hv
  have hux := hut.comp he
  have hqx := hq.comp he
  refine ⟨w, Measure.isClosed_support.mem_of_tendsto hv (.of_forall fun n => hvs (ψ n)),
    le_of_tendsto_of_tendsto' hqx ((hc.tendsto _).comp (hux.prodMk_nhds ht)) (fun n => hvc (ψ n)),
    fun y => ?_⟩
  obtain ⟨v', hv', hv't⟩ := hd y
  have huy := hv't.comp he
  have hqy := (hp y v' hv' hv't).comp he
  exact le_of_tendsto_of_tendsto'
    ((hU.tendsto _).comp ((huy.prodMk_nhds hqy).prodMk_nhds ht))
    ((hU.tendsto _).comp ((hux.prodMk_nhds hqx).prodMk_nhds ht))
    (fun n => hvu (ψ n) _ (hv' _))

end Perturbed

-- A higher-priced contract has an ordinary type willing to choose it. Use that type in the
-- strengthened substitution bound, rather than requiring prices to lie in the image of costs.
private lemma price_bound {Θ X : Type*} [Nonempty Θ] [MetricSpace X]
    {U : X → ℝ → Θ → ℝ} {c : X → Θ → ℝ} {p : X → ℝ} {L : ℝ}
    (hc0 : ∀ x θ, 0 ≤ c x θ) (hp0 : ∀ x, 0 ≤ p x)
    (hw : ∀ x, 0 < p x → ∃ θ, p x ≤ c x θ ∧ ∀ y, U y (p y) θ ≤ U x (p x) θ)
    (hL : ∀ q q' : ℝ, 0 ≤ q → q ≤ q' → (∃ z : X × Θ, q' ≤ c z.1 z.2) →
      ∀ x x' θ, U x q θ ≤ U x' q' θ → q' - q ≤ L * dist x x') :
    ∀ x y, |p x - p y| ≤ L * dist x y := by
  obtain ⟨θ⟩ := ‹Nonempty Θ›
  have hdiff (x y : X) : p y - p x ≤ L * dist x y := by
    by_cases hxy : p x < p y
    · obtain ⟨t, hct, hUt⟩ := hw y ((hp0 x).trans_lt hxy)
      exact hL _ _ (hp0 x) hxy.le ⟨(y, t), hct⟩ x y t (hUt x)
    apply (sub_nonpos.2 (le_of_not_gt hxy)).trans
    have hal := hL 0 0 le_rfl le_rfl ⟨(x, θ), hc0 x θ⟩
    rcases le_total (U x 0 θ) (U y 0 θ) with h | h
    · simpa only [sub_zero] using hal x y θ h
    · simpa only [sub_zero, dist_comm y x] using hal y x θ h
  intro x y
  exact abs_sub_le_iff.2 ⟨(dist_comm y x) ▸ hdiff y x, hdiff x y⟩

private lemma differentiable_on_image {X : Type*} [MetricSpace X] {p : X → ℝ} {L : ℝ}
    (h : ∀ x y, |p x - p y| ≤ L * dist x y) (k : ℕ) (e : X → EuclideanSpace ℝ (Fin k))
    (he : Isometry e) (f : EuclideanSpace ℝ (Fin k) → ℝ) (hf : ∀ x, f (e x) = p x) :
    ∀ᵐ y ∂volume, y ∈ range e → DifferentiableWithinAt ℝ f (range e) y := by
  have hLip : LipschitzOnWith L.toNNReal f (range e) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [he.dist_eq, Real.dist_eq, hf, hf]
    exact (h x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact hLip.ae_differentiableWithinAt_of_mem

/-- **Properties of competitive equilibria with adverse selection.** Let $E = [\Theta, X, \mu]$
be an economy satisfying the assumptions of perfect competition with adverse selection. That is,
$\Theta$ and $X$ are compact separable metric spaces, with their Borel $\sigma$-algebras and the
product $\sigma$-algebra on $\Theta \times X$, and $d$ is the metric of $X$; $\mu$ is a nonzero
finite measure on $\Theta$; a consumer of type $\theta$ who buys contract $x$ at price $p$ gets
real-valued utility $U(x, p, \theta)$, strictly decreasing in $p$, and costs a firm
$c(x, \theta) \ge 0$; $U$ is continuous in $(x, p, \theta)$ and $c$ in $(x, \theta)$; and $L$ is
a constant such that for all $p \le p'$ in the image of $c$, all $x, x' \in X$ and all
$\theta \in \Theta$, if $U(x, p, \theta) \le U(x', p', \theta)$ then $p' - p \le L\, d(x, x')$.
Let $(p^\ast, \alpha^\ast)$ be an equilibrium of $E$, as perfect competition with adverse
selection defines it: a pair of a measurable price vector $p^\ast : X \to \mathbb{R}$ and an
allocation $\alpha^\ast$, a finite measure on $\Theta \times X$ whose marginal on $\Theta$ is $\mu$,
such that some sequence of perturbations converging to $E$ has weak equilibria converging to
$(p^\ast, \alpha^\ast)$. Then:

1. $(p^\ast, \alpha^\ast)$ is a weak equilibrium of $E$, with every contract available and
   utilities compared in the extended real numbers: $p^\ast$ is measurable, the marginal of
   $\alpha^\ast$ on $\Theta$ is $\mu$, and for $\alpha^\ast$-almost every $(\theta, x)$ the price
   $p^\ast(x)$ is the conditional expectation of the cost given the contract and
   $U(x, p^\ast(x), \theta) = \sup_{x' \in X} U(x', p^\ast(x'), \theta)$;
2. for every contract $x'$ with $p^\ast(x') > 0$ there is $(\theta, x)$ in the support of
   $\alpha^\ast$ with $U(x, p^\ast(x), \theta) = U(x', p^\ast(x'), \theta)$ and
   $c(x', \theta) \ge p^\ast(x')$;
3. $p^\ast$ is continuous;
4. if moreover, for all $p \le p'$ with $p \ge 0$ and $p' \le c(x_0, \theta_0)$ for some
   $(x_0, \theta_0) \in X \times \Theta$, all $x, x' \in X$ and all $\theta \in \Theta$,
   $U(x, p, \theta) \le U(x', p', \theta)$ implies $p' - p \le L\, d(x, x')$, then
   $|p^\ast(x) - p^\ast(x')| \le L\, d(x, x')$ for all $x, x' \in X$, and for every natural
   number $k$ and every isometric embedding $e$ of $X$ into $\mathbb{R}^k$ with the Euclidean
   distance, every function $f : \mathbb{R}^k \to \mathbb{R}$ with $f(e(x)) = p^\ast(x)$ for all
   $x \in X$ is differentiable within $e(X)$ at Lebesgue-almost every point of $e(X)$.

Source: [E. M. Azevedo and D. Gottlieb, *Perfect competition in markets with adverse
selection* (Section 4.1, Proposition 1, with its proof in the Appendix, Lemmas 3, 4 and
5)][azevedo2016perfect], the authors' accepted version of August 31, 2016, whose numbering this
follows; the article was published in *Econometrica* 85(1) (2017), 67–105. The source states the
Lipschitz bound and the almost everywhere differentiability under its bound on marginal rates of
substitution for prices in the image of $c$ only. Its proofs of continuity and of item 1 use the
Lipschitz bound of its Lemma 2 on the prices of perturbations, which needs the bound for all
prices from $0$ to the largest cost, and its proof of item 2 (Lemma 5) uses that every point of
the support of $\alpha^\ast$ is optimal, which rests on item 1 and on continuity; the source does
not prove continuity, item 1 or item 2 under the bound for prices in the image of $c$ only. -/
public theorem properties_of_mem_equilibrium (Θ X : Type*)
    [MetricSpace Θ] [CompactSpace Θ] [SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : FiniteMeasure Θ) (hμ : (μ : Measure Θ) ≠ 0)
    (U : X → ℝ → Θ → ℝ) (c : X → Θ → ℝ)
    (hprice : ∀ (x : X) (θ : Θ), StrictAnti (fun p => U x p θ))
    (hcost : ∀ (x : X) (θ : Θ), 0 ≤ c x θ)
    (hU : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hc : Continuous (fun z : X × Θ => c z.1 z.2))
    (L : ℝ)
    (hL : ∀ (p p' : ℝ), p ≤ p' →
      p ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      p' ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      ∀ (x x' : X) (θ : Θ), U x p θ ≤ U x' p' θ → p' - p ≤ L * dist x x') :
    ∀ (p : X → ℝ) (α : FiniteMeasure (Θ × X)),
      (p, α) ∈ (equilibrium Θ X μ hμ U c hprice hcost hU hc L hL).1 →
      WeakEquilibrium Θ X μ (fun x q θ => (U x q θ : EReal)) c Set.univ p α ∧
        (∀ x' : X, 0 < p x' → ∃ (θ : Θ) (x : X), (θ, x) ∈ (α : Measure (Θ × X)).support ∧
          U x (p x) θ = U x' (p x') θ ∧ p x' ≤ c x' θ) ∧
        Continuous p ∧
        ((∀ (q q' : ℝ), 0 ≤ q → q ≤ q' → (∃ z : X × Θ, q' ≤ c z.1 z.2) →
            ∀ (x x' : X) (θ : Θ), U x q θ ≤ U x' q' θ → q' - q ≤ L * dist x x') →
          (∀ x x' : X, |p x - p x'| ≤ L * dist x x') ∧
          ∀ (k : ℕ) (e : X → EuclideanSpace ℝ (Fin k)), Isometry e →
            ∀ f : EuclideanSpace ℝ (Fin k) → ℝ, (∀ x, f (e x) = p x) →
              ∀ᵐ y ∂volume, y ∈ Set.range e → DifferentiableWithinAt ℝ f (Set.range e) y) := by
  intro p α heq
  obtain ⟨hpm, hα, s, η, pn, b, hη, hw, ⟨hd, _⟩, hb, hp⟩ :=
    ((equilibrium Θ X μ hμ U c hprice hcost hU hc L hL).2 p α).1 heq
  have hcont := price_continuous hd hp
  have hmenu (n : ℕ) (x : X) (hx : x ∈ s n) :=
    menu_price hα hc hcost (hη n) (hw n) hx
  have hp0 (x : X) : 0 ≤ p x := by
    obtain ⟨u, hu, hut⟩ := hd x
    exact ge_of_tendsto' (hp x u hu hut) fun n => (hmenu n _ (hu n)).1
  have hpos (x : X) (hx : 0 < p x) := positive_price hU hc hd hp
    (fun n v hv => (hmenu n v hv).2) hx
  have hopt {z : Θ × X} (hz : z ∈ (α : Measure (Θ × X)).support) :=
    support_optimal hU hb (fun n => buyer_optimal (hw n)) hd
      (fun hφ hy ht => price_subseq hφ hy ht (hd _) (hp _)) hz
  refine ⟨⟨hpm, hα, ae_of_all _ fun _ => trivial, ?_, ?_⟩, ?_, hcont, ?_⟩
  · have hc' := hc.comp (continuous_swap (X := Θ) (Y := X))
    have hp' := hcont.comp (continuous_snd (X := Θ))
    apply conditional_of_tests measurable_snd hc'.measurable
      (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun z => hcost z.2 z.1) hpm
      (hp'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hp0
    intro g
    let j (z : Θ × X) : (Θ ⊕ X) × X := (.inl z.1, z.2)
    have hj : Measurable j := (measurable_inl.comp measurable_fst).prodMk measurable_snd
    have hef := extendedCost_continuous hc
    have htest := balance_test_limit continuous_snd measurable_snd hb hcont hef
      (fun n => (hw n).2.2.1) (fun n => (hw n).2.2.2.1) (price_uniform hcont hd hp) g
    rw [FiniteMeasure.toMeasure_map, integral_map (f := fun z => g z.2 * p z.2)
        hj.aemeasurable (by fun_prop),
      integral_map (f := fun z => g z.2 * extendedCost Θ X c z.2 z.1) hj.aemeasurable
        (((g.continuous.comp continuous_snd).mul hef).aestronglyMeasurable)] at htest
    change (∫ z, g z.2 * p z.2 ∂(α : Measure (Θ × X))) =
      ∫ z, g z.2 * c z.2 z.1 ∂(α : Measure (Θ × X)) at htest
    simpa only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, mul_comm] using htest
  · filter_upwards [Measure.support_mem_ae (μ := (α : Measure (Θ × X)))] with z hz
    exact le_antisymm (le_iSup_of_le ⟨z.2, trivial⟩ le_rfl)
      (iSup_le fun v => EReal.coe_le_coe_iff.2 (hopt hz v))
  · intro x hx
    obtain ⟨w, hw', hcw, hUw⟩ := hpos x hx
    exact ⟨w.1, w.2, hw', le_antisymm (hUw w.2) (hopt hw' x), hcw⟩
  · intro hfull
    have hΘ : Nonempty Θ := by
      by_contra! hempty
      exact hμ (Subsingleton.elim _ _)
    have hbound := price_bound hcost hp0 (fun x hx => by
      obtain ⟨w, _, hcw, hUw⟩ := hpos x hx
      exact ⟨w.1, hcw, hUw⟩) hfull
    exact ⟨hbound, differentiable_on_image hbound⟩

end WantedExt.Economics.AdverseSelectionEquilibriumProperties
