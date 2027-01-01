/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.PerfectCompetitionWithAdverseSelection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Analysis.Convex.KakutaniFixedPoint
import MathlibExt.Topology.ContinuousMap.ArzelaAscoliSequences

/-!
# Existence of an adverse-selection equilibrium

For each finite menu we apply Kakutani's theorem to the vector of masses and total costs by
contract. Positive behavioral mass makes the break-even price a continuous function of that vector.
The maximizing allocations have closed graph, as their integrated nonnegative utility losses vanish.

The required compactness of prices does not require a Lipschitz estimate at averaged costs. On a
bounded price interval, strict price monotonicity and compactness give a uniform separation for
each positive price gap. At a positive break-even price there is an ordinary maximizing buyer, so
this separation gives equicontinuity on the menus. Continuous interpolation and Arzelà–Ascoli then
give convergence of prices along every convergent sequence of available contracts.
-/

open MeasureTheory TopologicalSpace Set Filter Topology Metric
open scoped NNReal ENNReal
namespace WantedExt.Economics.AdverseSelectionEquilibriumExists
open WantedExt.Economics.PerfectCompetitionWithAdverseSelection

section

variable {I T : Type*} [Fintype I] [Nonempty I] [MetricSpace T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T]

-- Break utility ties measurably by choosing the first maximizing contract in an enumeration.
omit [CompactSpace T] in
private theorem best_partition (μ : FiniteMeasure T) (v : I → T → ℝ) (hv : ∀ i, Continuous (v i)) :
    ∃ ν : I → FiniteMeasure T, (∑ i, ν i) = μ ∧
      ∀ i, ∀ᵐ θ ∂(ν i : Measure T), ∀ j, v j θ ≤ v i θ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let pred (θ : T) (k : ℕ) := ∀ j, v j θ ≤ v (e k) θ
  have hex (θ : T) : ∃ k, pred θ k := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => v j θ) Finset.univ_nonempty
    obtain ⟨k, hk⟩ := he i
    exact ⟨k, fun j => hk ▸ hi j (Finset.mem_univ _)⟩
  have hs (k : ℕ) : MeasurableSet {θ | pred θ k} := by
    simp only [pred, ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (hv j).measurable (hv (e k)).measurable
  let cell (i : I) := {θ : T | e (Nat.find (hex θ)) = i}
  have hcell (i : I) : MeasurableSet (cell i) := by
    have heq : cell i = ⋃ n : {n // e n = i}, (fun θ => Nat.find (hex θ)) ⁻¹' {n.val} := by
      ext θ
      simp only [cell, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_singleton_iff]
      constructor
      · exact fun h => ⟨⟨_, h⟩, rfl⟩
      · exact fun ⟨n, hn⟩ => hn ▸ n.property
    rw [heq]
    exact MeasurableSet.iUnion fun n => measurable_find hex hs (measurableSet_singleton _)
  refine ⟨fun i => μ.restrict (cell i), ?_, ?_⟩
  · have hdis : ((Finset.univ : Finset I) : Set I).Pairwise (fun i j => Disjoint (cell i)
        (cell j)) := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr fun θ hi hj => hij (hi.symm.trans hj)
    have hunion : (⋃ i ∈ (Finset.univ : Finset I), cell i) = univ := by
      ext θ
      simp [cell]
    rw [← FiniteMeasure.restrict_biUnion_finset hdis hcell, hunion, FiniteMeasure.restrict_univ]
  · intro i
    filter_upwards [ae_restrict_mem (μ := (μ : Measure T)) (hcell i)] with θ hθ
    exact (show e (Nat.find (hex θ)) = i from hθ) ▸ Nat.find_spec (hex θ)

private theorem int_cont (f : T → ℝ) (hf : Continuous f) (ν : FiniteMeasure T) :
    Integrable f (ν : Measure T) :=
        hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

-- Changing both the test function and the measure is continuous: split off the change of
-- function and bound that contribution by its uniform norm times the total mass.
private theorem joint_int {P : Type*} [TopologicalSpace P] (f : C(P × T, ℝ)) :
    Continuous (fun z : P × FiniteMeasure T => ∫ θ, f (z.1, θ) ∂(z.2 : Measure T)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let g (w : P × FiniteMeasure T) := ∫ θ, f (z.1, θ) ∂(w.2 : Measure T)
  have hg : Continuous g := (FiniteMeasure.continuous_integral_continuousMap
      (f.curry z.1)).comp continuous_snd
  have hb : Tendsto (fun w : P × FiniteMeasure T => dist (f.curry w.1) (f.curry z.1) *
      (w.2.mass : ℝ))
      (𝓝 z) (𝓝 0) := by
    have hc : Continuous (fun w : P × FiniteMeasure T => dist (f.curry w.1) (f.curry z.1) *
        (w.2.mass : ℝ)) :=
      ((f.curry.continuous.comp continuous_fst).dist continuous_const).mul (by fun_prop)
    simpa using hc.tendsto z
  have hd : Tendsto (fun w : P × FiniteMeasure T => (∫ θ, f (w.1, θ) ∂(w.2 : Measure T)) - g w)
      (𝓝 z) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) hb
    dsimp only [g]
    rw [dist_zero_right, ← integral_sub
      (int_cont (fun θ => f (w.1, θ)) (f.curry w.1).continuous w.2)
      (int_cont (fun θ => f (z.1, θ)) (f.curry z.1).continuous w.2)]
    apply norm_integral_le_of_norm_le_const
    refine ae_of_all _ fun θ => ?_
    simpa only [dist_eq_norm, ContinuousMap.curry_apply] using
      (ContinuousMap.dist_apply_le_dist (f := f.curry w.1) (g := f.curry z.1) θ)
  simpa [g, ContinuousAt] using hd.add (hg.tendsto z)

private abbrev Totals (I : Type*) := (I → ℝ) × (I → ℝ)
private def allocations (μ : FiniteMeasure T) : Set (I → FiniteMeasure T) := {ν | ∑ i, ν i = μ}
private noncomputable def totals (c : I → C(T, ℝ)) (ν : I → FiniteMeasure T) : Totals I :=
  (fun i => (ν i).mass, fun i => ∫ θ, c i θ ∂(ν i : Measure T))
private noncomputable def price (t : ℝ) (z : Totals I) (i : I) : ℝ := z.2 i / (max 0 (z.1 i) + t)

omit [Nonempty I] in
private theorem compact_allocations (μ : FiniteMeasure T) : IsCompact (allocations (I := I) μ) := by
  let C : Set (I → FiniteMeasure T) := univ.pi fun _ => {ν | ν.mass ≤ μ.mass}
  have hc : IsCompact C := isCompact_univ_pi fun _ =>
      isCompact_setOfPred_finiteMeasure_le_of_compactSpace T μ.mass
  have hclosed : IsClosed (allocations (I := I) μ) := isClosed_eq
    (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  apply hc.of_isClosed_subset hclosed
  intro ν hν i _
  change (ν i).mass ≤ μ.mass
  rw [← show ∑ j, ν j = μ from hν]
  simpa [FiniteMeasure.mass, sum_apply] using Finset.single_le_sum (f := fun j => (ν j).mass)
    (fun _ _ => zero_le) (Finset.mem_univ i)

omit [Fintype I] [Nonempty I] in
private theorem totals_cont (c : I → C(T, ℝ)) : Continuous (totals c) :=
  (continuous_pi fun i => NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
      (continuous_apply i))).prodMk
    (continuous_pi fun i => (FiniteMeasure.continuous_integral_continuousMap (c i)).comp
        (continuous_apply i))

omit [Fintype I] [Nonempty I] in
private theorem price_cont (t : ℝ) (ht : 0 < t) (i : I) : Continuous
    (fun z : Totals I => price t z i) := by
  have hfirst : Continuous (fun z : Totals I => z.1 i) := (continuous_apply i).comp continuous_fst
  have hsecond : Continuous (fun z : Totals I => z.2 i) := (continuous_apply i).comp continuous_snd
  have hden : Continuous (fun z : Totals I => max 0 (z.1 i) + t) :=
    ((continuous_const (y := (0 : ℝ))).max hfirst).add (continuous_const (y := t))
  exact hsecond.div hden (fun z => (add_pos_of_nonneg_of_pos (le_max_left 0 (z.1 i)) ht).ne')

private noncomputable def mix (a b : ℝ≥0) (ν ξ : I → FiniteMeasure T) (i : I) := a • ν i + b • ξ i

omit [Nonempty I] [MetricSpace T] [CompactSpace T] [BorelSpace T] in
private theorem mix_alloc (a b : ℝ≥0) (hab : a + b = 1) {ν ξ : I → FiniteMeasure T}
    {μ : FiniteMeasure T} (hν : ν ∈ allocations μ) (hξ : ξ ∈ allocations μ) :
    mix a b ν ξ ∈ allocations μ := by
  change ∑ i, (a • ν i + b • ξ i) = μ
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    show ∑ i, ν i = μ from hν, show ∑ i, ξ i = μ from hξ, ← add_smul, hab, one_smul]

omit [Fintype I] [Nonempty I] in
private theorem mix_totals (c : I → C(T, ℝ)) (a b : ℝ≥0) (ν ξ : I → FiniteMeasure T) :
    totals c (mix a b ν ξ) = (a : ℝ) • totals c ν + (b : ℝ) • totals c ξ := by
  apply Prod.ext
  · funext i
    simp [totals, mix, FiniteMeasure.mass, add_apply, smul_apply]
  · funext i
    change (∫ θ, c i θ ∂((mix a b ν ξ i : FiniteMeasure T) : Measure T)) = _
    rw [mix, FiniteMeasure.toMeasure_add, integral_add_measure (int_cont _ (c i).continuous
        (a • ν i))
      (int_cont _ (c i).continuous (b • ξ i))]
    change _ = (a : ℝ) * (∫ θ, c i θ ∂(ν i : Measure T)) + (b : ℝ) * (∫ θ, c i θ ∂(ξ i : Measure T))
    rw [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul, ENNReal.smul_def,
        ENNReal.smul_def b,
      integral_smul_measure, integral_smul_measure]
    rfl

private def best (v : I → Totals I → T → ℝ) (z : Totals I) (ν : I → FiniteMeasure T) :=
  ∀ i, ∀ᵐ θ ∂(ν i : Measure T), ∀ j, v j z θ ≤ v i z θ

-- Support on maximizers is equivalent to zero integrated positive regret for each deviation.
omit [Nonempty I] [Fintype I] in
private theorem best_closed [Countable I] (v : I → Totals I → T → ℝ)
    (hv : ∀ i, Continuous (fun z : Totals I × T => v i z.1 z.2)) :
    IsClosed {z : Totals I × (I → FiniteMeasure T) | best v z.1 z.2} := by
  let gap (i j : I) : C(Totals I × T, ℝ) :=
    ⟨fun z => max (v j z.1 z.2 - v i z.1 z.2) 0, ((hv j).sub (hv i)).max continuous_const⟩
  let loss (i j : I) (z : Totals I × (I → FiniteMeasure T)) :=
      ∫ θ, gap i j (z.1, θ) ∂(z.2 i : Measure T)
  have hcont (i j : I) : Continuous (loss i j) := (joint_int (gap i j)).comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hiff (z : Totals I × (I → FiniteMeasure T)) : best v z.1 z.2 ↔ ∀ i j, loss i j z = 0 := by
    constructor
    · intro hz i j
      apply integral_eq_zero_of_ae
      filter_upwards [hz i] with θ hθ
      exact max_eq_right (sub_nonpos.mpr (hθ j))
    · intro h i
      apply ae_all_iff.mpr
      intro j
      have hzero := (integral_eq_zero_iff_of_nonneg (μ := (z.2 i : Measure T))
        (f := fun θ => gap i j (z.1, θ)) (fun _ => le_max_right _ _)
        (int_cont _ ((gap i j).curry z.1).continuous _)).mp (h i j)
      filter_upwards [hzero] with θ hθ
      exact sub_nonpos.mp (le_trans (le_max_left _ _) hθ.le)
  simp only [hiff, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) continuous_const

omit [Fintype I] [Nonempty I] [MetricSpace T] [CompactSpace T] [BorelSpace T] in
private theorem best_mix (v : I → Totals I → T → ℝ) (z : Totals I) {ν ξ : I → FiniteMeasure T}
    (hν : best v z ν) (hξ : best v z ξ) (a b : ℝ≥0) : best v z (mix a b ν ξ) := by
  intro i
  rw [mix, FiniteMeasure.toMeasure_add, ae_add_measure_iff, FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_smul, ENNReal.smul_def, ENNReal.smul_def b]
  exact ⟨Measure.ae_smul_measure (hν i) _, Measure.ae_smul_measure (hξ i) _⟩

private theorem finite_menu (μ : FiniteMeasure T) (c : I → C(T, ℝ)) (u : I → C(ℝ × T, ℝ))
    (t : ℝ) (ht : 0 < t) : ∃ ν : I → FiniteMeasure T, (∑ i, ν i) = μ ∧
      ∀ i, ∀ᵐ θ ∂(ν i : Measure T), ∀ j,
        u j (price t (totals c ν) j, θ) ≤ u i (price t (totals c ν) i, θ) := by
  classical
  let A := allocations (I := I) μ
  let M := totals c
  let K := M '' A
  let v (i : I) (z : Totals I) (θ : T) := u i (price t z i, θ)
  have hv (i : I) : Continuous (fun z : Totals I × T => v i z.1 z.2) :=
    (u i).continuous.comp (((price_cont t ht i).comp continuous_fst).prodMk continuous_snd)
  let Φ (z : Totals I) := M '' {ν | ν ∈ A ∧ best v z ν}
  have ha := compact_allocations (I := I) μ
  have hK : IsCompact K := ha.image (totals_cont c)
  have hne (z : Totals I) : (Φ z).Nonempty := by
    obtain ⟨ν, hν, hb⟩ := best_partition μ (fun i => v i z) (fun i =>
        (hv i).comp (continuous_const.prodMk continuous_id))
    exact ⟨_, ν, ⟨hν, hb⟩, rfl⟩
  have hsub (z : Totals I) : Φ z ⊆ K := image_mono fun _ h => h.1
  have hconv : Convex ℝ K := by
    rintro _ ⟨ν, hν, rfl⟩ _ ⟨ξ, hξ, rfl⟩ a b ha' hb hab
    let a' : ℝ≥0 := ⟨a, ha'⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    exact ⟨_, mix_alloc a' b' (NNReal.eq hab) hν hξ, mix_totals c a' b' ν ξ⟩
  have hcv (z : Totals I) : Convex ℝ (Φ z) := by
    rintro _ ⟨ν, hν, rfl⟩ _ ⟨ξ, hξ, rfl⟩ a b ha' hb hab
    let a' : ℝ≥0 := ⟨a, ha'⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    exact ⟨_, ⟨mix_alloc a' b' (NNReal.eq hab) hν.1 hξ.1, best_mix v z hν.2 hξ.2 a' b'⟩,
      mix_totals c a' b' ν ξ⟩
  let D := (K ×ˢ A) ∩ {z | best v z.1 z.2}
  let F (z : Totals I × (I → FiniteMeasure T)) := (z.1, M z.2)
  have hD : IsCompact D := (hK.prod ha).inter_right (best_closed v hv)
  have hF : Continuous F := continuous_fst.prodMk ((totals_cont c).comp continuous_snd)
  have heq : {w : Totals I × Totals I | w.1 ∈ K ∧ w.2 ∈ Φ w.1} = F '' D := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, ν, ⟨hν, hb⟩, rfl⟩
      exact ⟨(x, ν), ⟨⟨hx, hν⟩, hb⟩, rfl⟩
    · rintro ⟨⟨x', ν⟩, ⟨⟨hx, hν⟩, hb⟩, he⟩
      cases he
      exact ⟨hx, ν, ⟨hν, hb⟩, rfl⟩
  obtain ⟨z, _, ν, ⟨hν, hb⟩, hz⟩ := MathlibExt.Analysis.Convex.KakutaniFixedPoint.exists_mem_self
    hK hconv ((hne 0).mono (hsub 0)) (fun z _ => hne z) (fun z _ => hcv z)
    (fun z _ => hsub z) (heq ▸ (hD.image hF).isClosed)
  subst z
  exact ⟨ν, hν, hb⟩

end

section

variable {I A X : Type*} [Fintype I] [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSingletonClass X]

private noncomputable def columns (x : I → X) (ν : I → FiniteMeasure A) : FiniteMeasure (A × X) :=
  ∑ i, (ν i).map (fun a => (a, x i))

omit [MeasurableSingletonClass X] in
private theorem map_cols_fst (x : I → X) (ν : I → FiniteMeasure A) :
    (columns x ν : Measure (A × X)).map Prod.fst = ∑ i, (ν i : Measure A) := by
  simp only [columns, FiniteMeasure.toMeasure_sum, FiniteMeasure.toMeasure_map,
      ← Measure.sum_fintype,
    Measure.map_sum measurable_fst.aemeasurable]
  congr 1
  funext i
  rw [Measure.map_map measurable_fst (show Measurable (fun a : A =>
      (a, x i)) from measurable_id.prodMk measurable_const)]
  exact Measure.map_id

private theorem push_col (x : X) : MeasurableEmbedding (fun a : A => (a, x)) := by
  exact measurableEmbedding_prod_mk_right x

private theorem cols_ae (x : I → X) (ν : I → FiniteMeasure A) {P : A × X → Prop}
    (h : ∀ i, ∀ᵐ a ∂(ν i : Measure A), P (a, x i)) : ∀ᵐ z ∂(columns x ν : Measure _), P z := by
  simp only [columns, FiniteMeasure.toMeasure_sum, ← Measure.sum_fintype, Measure.ae_sum_iff,
    FiniteMeasure.toMeasure_map, (push_col _).ae_map_iff]
  exact h

-- The conditioning sigma algebra consists of unions of contract fibers. On each fiber the
-- integral identity is precisely the break-even equation.
private theorem cols_price (x : I → X) (ν : I → FiniteMeasure A) (p : X → ℝ) (c : X → A → ℝ)
    (hp : Measurable p) (hc : ∀ i, Integrable (c (x i)) (ν i : Measure A))
    (hbal : ∀ i, (ν i).mass * p (x i) = ∫ a, c (x i) a ∂(ν i : Measure A)) :
    (fun z : A × X => p z.2) =ᵐ[(columns x ν : Measure _)] condExp (MeasurableSpace.comap
      (Prod.snd : A × X → X) inferInstance) (columns x ν : Measure _) (fun z => c z.2 z.1) := by
  classical
  let ρ (i : I) : Measure (A × X) := (ν i : Measure A).map (fun a => (a, x i))
  have hsum : (columns x ν : Measure _) = ∑ i, ρ i := FiniteMeasure.toMeasure_sum
  let g (z : A × X) := p z.2
  let f (z : A × X) := c z.2 z.1
  have hgi (i : I) : Integrable g (ρ i) :=
      (push_col (x i)).integrable_map_iff.mpr (integrable_const (μ := (ν i : Measure A)) (p (x i)))
  have hfi (i : I) : Integrable f (ρ i) := (push_col (x i)).integrable_map_iff.mpr (hc i)
  have hsumi {k : A × X → ℝ} (hk : ∀ i,
      Integrable k (ρ i)) : Integrable k (columns x ν : Measure _) := by
    rw [hsum]
    exact integrable_finsetSum_measure.mpr (fun i _ => hk i)
  apply ae_eq_condExp_of_forall_setIntegral_eq measurable_snd.comap_le (hsumi hfi)
    (fun _ _ _ => (hsumi hgi).integrableOn)
  · rintro _ ⟨S, hS, rfl⟩ _
    let D := (Prod.snd : A × X → X) ⁻¹' S
    have hD : MeasurableSet D := measurable_snd hS
    have splitInt {k : A × X → ℝ} (hk : ∀ i, Integrable k (ρ i)) :
        ∫ z in D, k z ∂(columns x ν : Measure _) = ∑ i, ∫ z in D, k z ∂ρ i := by
      rw [hsum, ← Measure.sum_fintype, Measure.restrict_sum _ hD, Measure.sum_fintype]
      exact integral_finsetSum_measure (fun i _ => (hk i).integrableOn)
    change ∫ z in D, g z ∂_ = ∫ z in D, f z ∂_
    rw [splitInt hgi, splitInt hfi]
    apply Finset.sum_congr rfl
    intro i _
    rw [(push_col (x i)).setIntegral_map g D, (push_col (x i)).setIntegral_map f D]
    by_cases hi : x i ∈ S
    · have hpre : (fun a : A => (a, x i)) ⁻¹' D = univ := Set.eq_univ_of_forall (fun _ => hi)
      rw [hpre, Measure.restrict_univ]
      dsimp only [g, f]
      rw [integral_const]
      exact hbal i
    · have hpre : (fun a : A => (a, x i)) ⁻¹' D = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr (fun _ => hi)
      simp only [hpre, Measure.restrict_empty, integral_zero_measure]
  · exact (hp.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable

end

section

variable {X Θ : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Θ] [CompactSpace Θ]

-- Minimize contract distance over the compact set of violations. No violation is on the diagonal.
private theorem uniform_separation (U : X → ℝ → Θ → ℝ)
    (hu : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hm : ∀ x θ, StrictAnti fun r => U x r θ) (B ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y r s θ, r ∈ Icc 0 B → s ∈ Icc 0 B → dist x y < δ →
      ε ≤ s - r → U y s θ < U x r θ := by
  let D := (X × Icc (0 : ℝ) B) × (X × Icc (0 : ℝ) B) × Θ
  let K : Set D := {z | ε ≤ (z.2.1.2 : ℝ) - z.1.2 ∧
    U z.1.1 z.1.2 z.2.2 ≤ U z.2.1.1 z.2.1.2 z.2.2}
  have hleft : Continuous (fun z : D => U z.1.1 z.1.2 z.2.2) :=
    hu.comp (f := fun z : D => ((z.1.1, (z.1.2 : ℝ)), z.2.2)) (by fun_prop)
  have hright : Continuous (fun z : D => U z.2.1.1 z.2.1.2 z.2.2) :=
    hu.comp (f := fun z : D => ((z.2.1.1, (z.2.1.2 : ℝ)), z.2.2)) (by fun_prop)
  have hgap : Continuous (fun z : D => (z.2.1.2 : ℝ) - z.1.2) := by fun_prop
  have hc : IsClosed K := (isClosed_le (continuous_const (y :=
      ε)) hgap).inter (isClosed_le hleft hright)
  let f (z : D) := dist z.1.1 z.2.1.1
  have hpos (z : D) (hz : z ∈ K) : 0 < f z := by
    apply dist_pos.mpr
    intro heq
    have hlt : (z.1.2 : ℝ) < (z.2.1.2 : ℝ) := by linarith [hz.1]
    exact (hm z.2.1.1 z.2.2 hlt).not_ge (heq ▸ hz.2)
  by_cases hne : K.Nonempty
  · have hf : Continuous f := (continuous_fst.comp continuous_fst).dist
      (continuous_fst.comp (continuous_fst.comp continuous_snd))
    obtain ⟨w, hw, hmin⟩ := hc.isCompact.exists_isMinOn hne hf.continuousOn
    refine ⟨f w, hpos w hw, ?_⟩
    intro x y r s θ hr hs hxy hsr
    by_contra! hbad
    exact hxy.not_ge (hmin (a := ((x, ⟨r, hr⟩), (y, ⟨s, hs⟩), θ)) ⟨hsr, hbad⟩)
  · refine ⟨1, one_pos, ?_⟩
    intro x y r s θ hr hs _ hsr
    by_contra! hbad
    exact hne ⟨((x, ⟨r, hr⟩), (y, ⟨s, hs⟩), θ), hsr, hbad⟩

private theorem menu_modulus (U : X → ℝ → Θ → ℝ)
    (hu : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hm : ∀ x θ, StrictAnti fun r => U x r θ) (B : ℝ)
    (s : ℕ → Set X) (q : ℕ → X → ℝ)
    (hb : ∀ n x, x ∈ s n → q n x ∈ Icc 0 B)
    (hd : ∀ n x, x ∈ s n → 0 < q n x → ∃ θ, ∀ y ∈ s n, U y (q n y) θ ≤ U x (q n x) θ) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x ∈ s n, ∀ y ∈ s n, dist x y < δ → dist (q n x) (q n y) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, key⟩ := uniform_separation U hu hm B ε hε
  have hdir (n : ℕ) (x y : X) (hx : x ∈ s n) (hy : y ∈ s n) (hxy : dist x y < δ) :
      q n y - q n x < ε := by
    by_contra! hge
    obtain ⟨θ, hθ⟩ := hd n y hy (by linarith [(hb n x hx).1])
    exact (key x y _ _ θ (hb n x hx) (hb n y hy) hxy hge).not_ge (hθ x hx)
  refine ⟨δ, hδ, fun n x hx y hy hxy => ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨hdir n y x hy hx (dist_comm x y ▸ hxy), hdir n x y hx hy hxy⟩

section Interpolation
omit [CompactSpace X]

private noncomputable def weight (r : ℝ) (x a : X) := max (r - dist x a) 0

private noncomputable def interpolate (s : Finset X) (q : X → ℝ) (r : ℝ) (x : X) : ℝ :=
  (∑ a ∈ s, weight r x a * q a) / ∑ a ∈ s, weight r x a

private theorem weight_pos_sum {s : Finset X} {r : ℝ} {x : X} (hc : ∃ a ∈ s, dist x a < r) :
    0 < ∑ a ∈ s, weight r x a := by
  obtain ⟨a, ha, hxa⟩ := hc
  exact Finset.sum_pos' (fun b _ => le_max_right _ _) ⟨a, ha,
      (sub_pos.mpr hxa).trans_le (le_max_left _ _)⟩

private theorem interpolate_continuous (s : Finset X) (q : X → ℝ) (r : ℝ)
    (hc : ∀ x, ∃ a ∈ s, dist x a < r) : Continuous (interpolate s q r) := by
  unfold interpolate weight
  refine Continuous.div (continuous_finsetSum _ fun a _ => ?_)
      (continuous_finsetSum _ fun a _ => ?_)
    (fun x => (weight_pos_sum (hc x)).ne') <;> fun_prop

private theorem interpolate_bound {s : Finset X} {q : X → ℝ} {r d t : ℝ} {x : X}
    (hc : ∃ a ∈ s, dist x a < r)
    (hd : ∀ a ∈ s, dist x a < r → |q a - t| ≤ d) : |interpolate s q r x - t| ≤ d := by
  have hpos := weight_pos_sum hc
  rw [abs_sub_le_iff]
  have hhi : (∑ a ∈ s, weight r x a * q a) ≤ (∑ a ∈ s, weight r x a) * (t + d) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    by_cases hxa : dist x a < r
    · exact mul_le_mul_of_nonneg_left (by linarith [(abs_sub_le_iff.mp (hd a ha hxa)).1])
          (le_max_right _ _)
    · simp [weight, max_eq_right (sub_nonpos.mpr (le_of_not_gt hxa))]
  have hlo : (∑ a ∈ s, weight r x a) * (t - d) ≤ ∑ a ∈ s, weight r x a * q a := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    by_cases hxa : dist x a < r
    · exact mul_le_mul_of_nonneg_left (by linarith [(abs_sub_le_iff.mp (hd a ha hxa)).2])
          (le_max_right _ _)
    · simp [weight, max_eq_right (sub_nonpos.mpr (le_of_not_gt hxa))]
  rw [mul_comm] at hhi hlo
  have hup := (div_le_iff₀ hpos).2 hhi
  have hdown := (le_div_iff₀ hpos).2 hlo
  unfold interpolate
  constructor <;> linarith

end Interpolation

-- Extend a menu price by local weighted averages. On fine nets the common modulus controls
-- these averages; the finitely many coarser interpolants are uniformly continuous.
private theorem price_subsequence (U : X → ℝ → Θ → ℝ)
    (hu : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hm : ∀ x θ, StrictAnti fun r => U x r θ) (B : ℝ)
    (s : ℕ → Finset X) (q : ℕ → X → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hc : ∀ n x, ∃ a ∈ s n, dist x a < r n)
    (hb : ∀ n x, x ∈ s n → q n x ∈ Icc 0 B)
    (hd : ∀ n x, x ∈ s n → 0 < q n x → ∃ θ, ∀ y ∈ s n, U y (q n y) θ ≤ U x (q n x) θ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : X → ℝ, Continuous p ∧
      ∀ x xs, (∀ n, xs n ∈ s (φ n)) → Tendsto xs atTop (𝓝 x) →
        Tendsto (fun n => q (φ n) (xs n)) atTop (𝓝 (p x)) := by
  let F n := interpolate (s n) (q n) (r n)
  have hmod := menu_modulus U hu hm B (fun n => (s n : Set X)) q hb hd
  have hcont (n : ℕ) : Continuous (F n) := interpolate_continuous _ _ _ (hc n)
  have hnear (ε δ : ℝ) (n : ℕ) (y a : X) (hsmall : r n + dist y a ≤ δ)
      (hs : ∀ b ∈ s n, dist b a < δ → dist (q n b) (q n a) < ε) :
      dist (F n y) (q n a) ≤ ε := by
    apply interpolate_bound (hc n y)
    intro b hbs hyb
    exact (hs b hbs ((dist_triangle b y a).trans_lt (by linarith [dist_comm b y]))).le
  have hEqui : UniformEquicontinuous F := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, key⟩ := hmod (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually_lt_const (show 0 < δ / 4 by positivity))
    have hfinite : UniformEquicontinuous (fun k : Fin N => F k) :=
      CompactSpace.uniformEquicontinuous_of_equicontinuous
          (equicontinuous_finite.mpr fun k => hcont k)
    obtain ⟨γ, hγ, hf⟩ := Metric.uniformEquicontinuous_iff.mp hfinite ε hε
    refine ⟨min γ (δ / 4), lt_min hγ (by positivity), ?_⟩
    intro x y hxy n
    rcases lt_or_ge n N with hn | hn
    · exact hf x y (lt_of_lt_of_le hxy (min_le_left _ _)) ⟨n, hn⟩
    · obtain ⟨a, ha, hxa⟩ := hc n x
      have h1 := hnear _ δ n x a (by linarith [hN n hn]) (fun b hb' => key n b hb' a ha)
      have hxy' := lt_of_lt_of_le hxy (min_le_right _ _)
      have hclose : r n + dist y a ≤ δ := by
        linarith [hN n hn, dist_triangle y x a, dist_comm x y]
      have h2 := hnear _ δ n y a hclose (fun b hb' => key n b hb' a ha)
      linarith [dist_triangle (F n x) (q n a) (F n y), dist_comm (F n y) (q n a)]
  have hB (x : X) : ∃ M : ℝ, ∀ n, ‖F n x‖ ≤ M := by
    refine ⟨B, fun n => ?_⟩
    simpa only [sub_zero, Real.norm_eq_abs] using interpolate_bound (hc n x) (q := q n) (t := 0)
      (d := B) (fun a ha _ => by
        simpa only [sub_zero, abs_of_nonneg (hb n a ha).1] using (hb n a ha).2)
  obtain ⟨_, φ, hφ, p, hp⟩ := MathlibExt.ArzelaAscoliSequences.arzela_ascoli_seq F hB hEqui
  have hcp := hp.continuous (Frequently.of_forall (fun k => hcont (φ k)))
  refine ⟨φ, hφ, p, hcp, ?_⟩
  intro x xs hxs hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, key⟩ := hmod (ε / 4) (by positivity)
  filter_upwards [(hr.comp hφ.tendsto_atTop).eventually_lt_const hδ,
    Metric.tendstoUniformly_iff.mp hp (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp ((hcp.tendsto x).comp hlim) (ε / 4) (by positivity)] with k hk hp' hpx
  have h1 := hnear _ δ (φ k) (xs k) (xs k) (by rw [dist_self, add_zero]; exact hk.le)
    (fun b hb' => key _ b hb' _ (hxs k))
  have h2 := hp' (xs k)
  change dist (p (xs k)) (p x) < ε / 4 at hpx
  linarith [dist_triangle4 (q (φ k) (xs k)) (F (φ k) (xs k)) (p (xs k)) (p x),
    dist_comm (q (φ k) (xs k)) (F (φ k) (xs k)), dist_comm (F (φ k) (xs k)) (p (xs k))]

end

section Build

variable {T X : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def point {Y : Type*} [MeasurableSpace Y] (y : Y) : FiniteMeasure Y :=
  (diracProba y).toFiniteMeasure
private theorem point_coe {Y : Type*} [MeasurableSpace Y] (y : Y) :
    (point y : Measure Y) = Measure.dirac y := rfl
private theorem point_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (y : Y)
    {f : Y → Z} (hf : Measurable f) : (point y).map f = point (f y) := by
  apply FiniteMeasure.toMeasure_injective
  exact Measure.map_dirac' hf _

private theorem map_sum_fin {I A B : Type*} [Fintype I] [MeasurableSpace A] [MeasurableSpace B]
    (ν : I → FiniteMeasure A) {f : A → B} (hf : Measurable f) :
    (∑ i, ν i).map f = ∑ i, (ν i).map f := map_sum (FiniteMeasure.mapHom hf) _ _
private theorem map_twice {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C]
    {f : A → B} {g : B → C} (hf : Measurable f) (hg : Measurable g) (ν : FiniteMeasure A) :
    (ν.map f).map g = ν.map (g ∘ f) := FiniteMeasure.toMeasure_injective (Measure.map_map hg hf)

private def embedOrd (z : T × X) : (T ⊕ X) × X := (Sum.inl z.1, z.2)
private def embedBeh (x : X) : (T ⊕ X) × X := (Sum.inr x, x)


private noncomputable def behavior {X : Type*} [MeasurableSpace X] (s : Finset X) (t : ℝ≥0) :=
  ∑ i : s, t • point (i : X)

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem behavior_mass (s : Finset X) (t : ℝ≥0) : (behavior s t).mass = s.card * t := by
  simp [behavior, FiniteMeasure.mass, sum_apply, smul_apply, point, nsmul_eq_mul]

omit [CompactSpace X] in
private theorem behavior_pert (s : Finset X) (t : ℝ≥0) (ht : 0 < t) : IsPerturbation X s
    (behavior s t) := by
  classical
  constructor
  · simp only [behavior, FiniteMeasure.toMeasure_sum, ← Measure.sum_fintype, Measure.ae_sum_iff]
    intro i
    rw [FiniteMeasure.toMeasure_smul, point_coe, ENNReal.smul_def]
    exact Measure.ae_smul_measure (by simpa only [ae_dirac_eq, eventually_pure] using i.property) _
  · intro x hx
    let w (i : s) := ((t • point (i : X) : FiniteMeasure X) : Measure X) {x}
    change 0 < ((∑ i : s, t • point (i : X) : FiniteMeasure X) : Measure X) {x}
    rw [FiniteMeasure.toMeasure_sum, sum_apply]
    change 0 < ∑ i, w i
    have hterm : w ⟨x, hx⟩ = (t : ℝ≥0∞) := by
      dsimp only [w]
      rw [FiniteMeasure.toMeasure_smul, point_coe, ENNReal.smul_def, smul_apply,
        Measure.dirac_apply_of_mem (mem_singleton _), smul_eq_mul, mul_one]
    have hle : w ⟨x, hx⟩ ≤ ∑ i, w i := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
    rw [hterm] at hle
    exact (ENNReal.coe_pos.mpr ht).trans_le hle

-- Attach the behavioral atom in each contract column; it buys that contract at cost zero.
private theorem make_pert (μ : FiniteMeasure T) (s : Finset X) (hs : s.Nonempty)
    (t : ℝ≥0) (ht : 0 < t) (U : X → ℝ → T → ℝ) (c : X → T → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc : Continuous (fun z : X × T => c z.1 z.2))
    (hu : Continuous (fun z : (X × ℝ) × T => U z.1.1 z.1.2 z.2))
    (hb : ∀ x θ, c x θ ∈ Icc 0 B) :
    ∃ (η : FiniteMeasure X) (p : X → ℝ) (α : FiniteMeasure (T × X)),
      IsPerturbation X s η ∧ η.mass = s.card * t ∧ α.map Prod.fst = μ ∧
      WeakEquilibrium (T ⊕ X) X (μ.map Sum.inl + η.map Sum.inr)
        (extendedUtility T X U) (extendedCost T X c) (s : Set X) p
            (α.map embedOrd + η.map embedBeh) ∧
      (∀ x ∈ s, p x ∈ Icc 0 B) ∧
      ∀ x ∈ s, 0 < p x → ∃ θ, ∀ y ∈ s, U y (p y) θ ≤ U x (p x) θ := by
  classical
  have hI : Nonempty s := hs.to_subtype
  let C (i : s) : C(T, ℝ) := ⟨c i, hc.comp (f :=
      fun θ => ((i : X), θ)) (continuous_const.prodMk continuous_id)⟩
  let V (i : s) : C(ℝ × T, ℝ) := ⟨fun z => U i z.1 z.2, hu.comp
    (f := fun z : ℝ × T => (((i : X), z.1),
        z.2)) ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨ν, hν, hbest⟩ := finite_menu μ C V (t : ℝ) ht
  let q := price (t : ℝ) (totals C ν)
  let p (x : X) := ∑ i : s, ({(i : X)} : Set X).indicator (fun _ => q i) x
  have hq (i : s) : p i = q i := by
    change (∑ j : s, _) = q i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      apply indicator_of_notMem
      intro he
      exact hji (Subtype.ext (Eq.symm (show (i : X) = j from he)))
    · simp
  have hmp : Measurable p := Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator
      (measurableSet_singleton _)
  let β (i : s) : FiniteMeasure (T ⊕ X) := (ν i).map Sum.inl + t • point (Sum.inr (i : X))
  let η : FiniteMeasure X := ∑ i : s, t • point (i : X)
  let α := columns (fun i : s => (i : X)) ν
  let γ := columns (fun i : s => (i : X)) β
  have hbal (i : s) : ((ν i).mass + t : ℝ) * q i = ∫ θ, C i θ ∂(ν i : Measure T) := by
    dsimp only [q, price, totals]
    rw [max_eq_right (NNReal.coe_nonneg _), mul_comm]
    exact div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg (ν i).mass) (show 0 <
        (t : ℝ) from ht)).ne'
  have hOrd : Measurable (embedOrd : T × X → (T ⊕ X) × X) :=
      (measurable_inl.comp measurable_fst).prodMk measurable_snd
  have hBeh : Measurable (embedBeh : X → (T ⊕ X) × X) := measurable_inr.prodMk measurable_id
  have hmcol (i : s) : Measurable (fun a : T ⊕ X => (a, (i : X))) :=
      measurable_id.prodMk measurable_const
  have hdecomp : γ = α.map embedOrd + η.map embedBeh := by
    dsimp only [γ, α, η, columns, β]
    rw [map_sum_fin _ hOrd, map_sum_fin _ hBeh, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [FiniteMeasure.map_add (hmcol i), FiniteMeasure.map_smul _ (hmcol i).aemeasurable,
      FiniteMeasure.map_smul _ hBeh.aemeasurable, point_map _ (hmcol i), point_map _ hBeh,
      map_twice measurable_inl (hmcol i), map_twice (f :=
          fun θ : T => (θ, (i : X))) (measurable_id.prodMk measurable_const) hOrd]
    rfl
  have hηmass : η.mass = s.card * t := behavior_mass s t
  have hηpert : IsPerturbation X s η := behavior_pert s t ht
  have hα : α.map Prod.fst = μ := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_map, map_cols_fst, ← FiniteMeasure.toMeasure_sum, hν]
  have hβ : ∑ i, β i = μ.map Sum.inl + η.map Sum.inr := by
    rw [← hν, map_sum_fin _ measurable_inl, show η.map Sum.inr = ∑ i : s,
        (t • point (i : X)).map Sum.inr from map_sum_fin _ measurable_inr,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [FiniteMeasure.map_smul _ measurable_inr.aemeasurable, point_map _ measurable_inr]
  have hminl : MeasurableEmbedding (Sum.inl : T → T ⊕ X) := by
    refine ⟨Sum.inl_injective, measurable_inl, fun S hS => measurableSet_sum_iff.mpr ?_⟩
    simpa [Set.preimage_image_eq _ Sum.inl_injective] using hS
  have hbi (i : s) : Integrable (extendedCost T X c (i : X)) (((ν i).map Sum.inl : FiniteMeasure
      (T ⊕ X)) : Measure _) :=
    hminl.integrable_map_iff.mpr (int_cont (c i) (C i).continuous (ν i))
  have hdi (i : s) : Integrable (extendedCost T X c (i : X)) ((t • point (Sum.inr
      (i : X)) : FiniteMeasure (T ⊕ X)) : Measure _) := by
    rw [FiniteMeasure.toMeasure_smul, ENNReal.smul_def, point_coe]
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have hβcost (i : s) : Integrable (extendedCost T X c (i : X)) (β i : Measure (T ⊕ X)) :=
    (hbi i).add_measure (hdi i)
  have hbprice (i : s) : (β i).mass * p i = ∫ a,
      extendedCost T X c (i : X) a ∂(β i : Measure (T ⊕ X)) := by
    dsimp only [β]
    rw [hq, FiniteMeasure.toMeasure_add, integral_add_measure (hbi i) (hdi i)]
    rw [FiniteMeasure.toMeasure_map, hminl.integral_map, FiniteMeasure.toMeasure_smul,
      point_coe, integral_smul_nnreal_measure, integral_dirac]
    change _ = (∫ θ, C i θ ∂(ν i : Measure T)) + t • (0 : ℝ)
    simpa [FiniteMeasure.mass, add_apply, smul_apply,
      FiniteMeasure.map_apply _ measurable_inl MeasurableSet.univ, point] using hbal i
  have hweak : WeakEquilibrium (T ⊕ X) X (μ.map Sum.inl + η.map Sum.inr)
      (extendedUtility T X U) (extendedCost T X c) (s : Set X) p γ := by
    refine ⟨hmp, ?_, cols_ae _ _ (fun i => ae_of_all _ fun _ => i.property),
        cols_price _ _ _ _ hmp hβcost hbprice, ?_⟩
    · rw [← hβ, FiniteMeasure.toMeasure_sum]
      exact map_cols_fst _ _
    · apply cols_ae
      intro i
      dsimp only [β]
      rw [FiniteMeasure.toMeasure_add, ae_add_measure_iff]
      constructor
      · rw [FiniteMeasure.toMeasure_map, hminl.ae_map_iff]
        filter_upwards [hbest i] with θ hθ
        refine le_antisymm (le_iSup_of_le (⟨i.val,
            i.property⟩ : (s : Set X)) le_rfl) (iSup_le fun j => ?_)
        apply EReal.coe_le_coe_iff.mpr
        rw [hq, hq]
        exact hθ j
      · rw [FiniteMeasure.toMeasure_smul, ENNReal.smul_def, point_coe]
        apply Measure.ae_smul_measure
        rw [ae_dirac_eq, eventually_pure]
        refine le_antisymm (le_iSup_of_le (⟨i.val, i.property⟩ : (s : Set X)) le_rfl) ?_
        change _ ≤ (if (i : X) = (i : X) then (⊤ : EReal) else 0)
        simp
  refine ⟨η, p, α, hηpert, hηmass, hα, hdecomp ▸ hweak, ?_, ?_⟩
  · intro x hx
    let i : s := ⟨x, hx⟩
    rw [show p x = q i from hq i]
    have hden : 0 < ((ν i).mass : ℝ) + t := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) ht
    have hle := integral_mono (int_cont _ (C i).continuous (ν i)) (integrable_const B)
      (fun θ => (hb x θ).2)
    rw [integral_const] at hle
    change _ ≤ (↑(ν i).mass : ℝ) * B at hle
    have hlo := integral_nonneg (μ := (ν i : Measure T)) (f := fun θ => C i θ) (fun θ => (hb x θ).1)
    rw [← hbal] at hle hlo
    exact ⟨nonneg_of_mul_nonneg_right hlo hden,
        (mul_le_mul_iff_right₀ hden).mp (by nlinarith [mul_nonneg (NNReal.coe_nonneg t) hB])⟩
  · intro x hx hpos
    let i : s := ⟨x, hx⟩
    have hn : (ν i : Measure T) ≠ 0 := by
      intro hzero
      have hcostzero : (∫ θ, C i θ ∂(ν i : Measure T)) = 0 :=
          by rw [hzero]; exact integral_zero_measure _
      have hqpos : 0 < q i := (hq i) ▸ hpos
      exact (mul_pos (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg (ν i).mass) ht) hqpos).ne'
          ((hbal i).trans hcostzero)
    have hnonzero : NeZero (ν i : Measure T) := ⟨hn⟩
    obtain ⟨θ, hθ⟩ := (hbest i).exists
    refine ⟨θ, fun y hy => ?_⟩
    rw [show p x = q i from hq i, show p y = q ⟨y, hy⟩ from hq ⟨y, hy⟩]
    exact hθ ⟨y, hy⟩

end Build

private theorem push_limit {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [OpensMeasurableSpace A] [OpensMeasurableSpace B]
    {ν : ℕ → FiniteMeasure A} {ξ : FiniteMeasure A} (h : Tendsto ν atTop (𝓝 ξ))
    {f : A → B} (hc : Continuous f) (hm : Measurable f) :
    Tendsto (fun n => (ν n).map f) atTop (𝓝 (ξ.map f)) := by
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro g
  have he (μ : FiniteMeasure A) : (∫ y, g y ∂(μ.map f : Measure B)) = ∫ x,
      g (f x) ∂(μ : Measure A) := by
    rw [FiniteMeasure.toMeasure_map,
        integral_map hm.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  simp only [he]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h (g.compContinuous ⟨f, hc⟩)

private theorem net_exists {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] (r : ℝ)
    (hr : 0 < r) :
    ∃ s : Finset X, s.Nonempty ∧ ∀ x, ∃ a ∈ s, dist x a < r := by
  classical
  obtain ⟨S, _, hS, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hr
  have h (x : X) : ∃ a ∈ hS.toFinset, dist x a < r := by
    obtain ⟨a, ha, hab⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
    exact ⟨a, hS.mem_toFinset.mpr ha, hab⟩
  obtain ⟨a, ha, _⟩ := h (Classical.arbitrary X)
  exact ⟨_, ⟨a, ha⟩, h⟩

-- Extract weak convergence of the ordinary allocations first, then compactness of prices.
-- The behavioral component disappears because its total mass tends to zero.
private theorem full_exists {T X : Type*}
    [MetricSpace T] [CompactSpace T] [SeparableSpace T] [MeasurableSpace T] [BorelSpace T]
    [MetricSpace X] [CompactSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
        [Nonempty X]
    (μ : FiniteMeasure T) (hμ : (μ : Measure T) ≠ 0) (U : X → ℝ → T → ℝ) (c : X → T → ℝ)
    (hm : ∀ x θ, StrictAnti fun p => U x p θ) (h0 : ∀ x θ, 0 ≤ c x θ)
    (hu : Continuous (fun z : (X × ℝ) × T => U z.1.1 z.1.2 z.2))
    (hc : Continuous (fun z : X × T => c z.1 z.2)) : (equilibriumSet T X μ U c).Nonempty := by
  classical
  obtain ⟨B, hB, hbound⟩ := (isCompact_univ.bddAbove_image hc.continuousOn).exists_ge 0
  have hcost (x : X) (θ : T) : c x θ ∈ Icc 0 B := ⟨h0 x θ, hbound _ ⟨(x, θ), mem_univ _, rfl⟩⟩
  let r (n : ℕ) : ℝ≥0 := 1 / (n + 1)
  have hrn : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr hrn
  have hrpos (n : ℕ) : 0 < r n := Nat.one_div_pos_of_nat
  choose s hne hcov using (fun n => net_exists (X := X) (r n) (hrpos n))
  let t (n : ℕ) := r n / ((s n).card : ℝ≥0)
  have hcard (n : ℕ) : 0 < ((s n).card : ℝ≥0) := by exact_mod_cast (hne n).card_pos
  have ht (n : ℕ) : 0 < t n := div_pos (hrpos n) (hcard n)
  choose η p α hpert hmass hmarg hweak hprices hbuyers using
    fun n => make_pert μ (s n) (hne n) (t n) (ht n) U c B hB hc hu hcost
  have hη (n : ℕ) : (η n).mass = r n := by
    rw [hmass, mul_comm]
    exact div_mul_cancel₀ _ (hcard n).ne'
  have hαmass (n : ℕ) : (α n).mass = μ.mass := by
    rw [← hmarg n]
    exact (FiniteMeasure.map_apply _ measurable_fst MeasurableSet.univ).symm
  have hnT : Nonempty T := by
    by_contra! hempty
    exact hμ (Subsingleton.elim _ _)
  obtain ⟨π, _, ψ, hψ, hπ⟩ := (isCompact_univ (X := ProbabilityMeasure (T × X))).tendsto_subseq
    (fun n => mem_univ (α n).normalize)
  let ξ := μ.mass • π.toFiniteMeasure
  have hlim : Tendsto (α ∘ ψ) atTop (𝓝 ξ) := by
    have hfm := (ProbabilityMeasure.toFiniteMeasure_isEmbedding
        (T × X)).continuous.continuousAt.tendsto.comp hπ
    apply (hfm.const_smul μ.mass).congr
    intro n
    exact (hαmass (ψ n)) ▸ (α (ψ n)).self_eq_mass_smul_normalize.symm
  have hξ : ξ.map Prod.fst = μ := tendsto_nhds_unique
    (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst)
    ((tendsto_const_nhds (x := μ)).congr (fun n => (hmarg (ψ n)).symm))
  obtain ⟨φ, hφ, q, hq, hconv⟩ := price_subsequence U hu hm B (s ∘ ψ) (p ∘ ψ)
    ((fun n => (r n : ℝ)) ∘ ψ) (hr.comp hψ.tendsto_atTop) (fun n => hcov (ψ n))
    (fun n => hprices (ψ n)) (fun n => hbuyers (ψ n))
  let k := ψ ∘ φ
  have hk : Tendsto k atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  refine ⟨(q, ξ), hq.measurable, ?_, s ∘ k, η ∘ k, p ∘ k,
    fun n => (α (k n)).map embedOrd + (η (k n)).map embedBeh, fun n => hpert (k n),
    fun n => hweak (k n), ⟨?_, ?_⟩, ⟨?_, hconv⟩⟩
  · exact congrArg FiniteMeasure.toMeasure hξ
  · intro x
    choose a ha hax using fun n => hcov (k n) x
    refine ⟨a, ha, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm x (a n) ▸ hax n).le) (hr.comp hk)
  · simp only [Function.comp_apply, hη]
    exact hr.comp hk
  · have hordinary := push_limit (hlim.comp hφ.tendsto_atTop) (f := embedOrd (T := T) (X := X))
        ((continuous_inl.comp continuous_fst).prodMk continuous_snd)
            ((measurable_inl.comp measurable_fst).prodMk measurable_snd)
    have hbeh : Tendsto (fun n => (η (k n)).map (embedBeh (T := T))) atTop (𝓝 0) := by
      apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
      apply NNReal.tendsto_coe.mp
      apply squeeze_zero (fun _ => NNReal.coe_nonneg _)
        (fun n => NNReal.coe_mono (FiniteMeasure.mass_map_le
            (measurable_inr.prodMk measurable_id).aemeasurable))
      simp only [hη]
      exact hr.comp hk
    have hboth := hordinary.add hbeh
    rw [add_zero] at hboth
    exact hboth

/-- **Equilibria exist in markets with adverse selection.** Let $E = [\Theta, X, \mu]$ be an
economy satisfying the assumptions of perfect competition with adverse selection, with a
nonempty set of contracts $X$. That is, $\Theta$ and $X$ are compact separable metric spaces,
with their Borel $\sigma$-algebras and the product $\sigma$-algebra on $\Theta \times X$, $d$ is
the metric of $X$, and $X$ is nonempty; $\mu$ is a nonzero finite measure on $\Theta$; a
consumer of type $\theta$ who buys contract $x$ at price $p$ gets real-valued utility
$U(x, p, \theta)$, strictly decreasing in $p$, and a firm serving them bears the cost
$c(x, \theta) \ge 0$; $U$ is continuous in $(x, p, \theta)$ and $c$ in $(x, \theta)$; and the
marginal rates of substitution have a bound: there is a constant $L$ such that for all
$p \le p'$ in the image of $c$, all $x, x' \in X$ and all $\theta \in \Theta$, if
$U(x, p, \theta) \le U(x', p', \theta)$ then $p' - p \le L\, d(x, x')$. Then $E$ has an
equilibrium: the set of equilibria of $E$, as perfect competition with adverse selection defines
them, is nonempty. An equilibrium is a pair
$(p^\ast, \alpha^\ast)$ of a measurable price vector $p^\ast : X \to \mathbb{R}$ and an
allocation $\alpha^\ast$, a finite measure on $\Theta \times X$ whose marginal on $\Theta$ is
$\mu$, such that some sequence of perturbations converging to $E$ has weak equilibria
converging to $(p^\ast, \alpha^\ast)$.

The source does not state that $X$ is nonempty, but its model presupposes it: every consumer
buys exactly one contract and the consumers have positive total mass (Section 2.1), and the
proof of its Lemma 1 takes, for every type, a maximum over the finitely many contracts of a
perturbation.

Source: [E. M. Azevedo and D. Gottlieb, *Perfect competition in markets with adverse
selection* (Section 3.3, Theorem 1, with its proof in the Appendix, Lemmas 1, 2 and
3)][azevedo2016perfect], the authors' accepted version of August 31, 2016, whose numbering this
follows; the article was published in *Econometrica* 85(1) (2017), 67–105. -/
public theorem equilibrium_nonempty (Θ X : Type*)
    [MetricSpace Θ] [CompactSpace Θ] [SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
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
    (equilibrium Θ X μ hμ U c hprice hcost hU hc L hL).1.Nonempty :=
  full_exists μ hμ U c hprice hcost hU hc

end WantedExt.Economics.AdverseSelectionEquilibriumExists
