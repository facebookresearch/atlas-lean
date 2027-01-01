/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Ergodic.HopfArgument
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SmoothedLeafMeasures
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.PeriodicReturns

/-!
# Exceptions to Littlewood's conjecture: typical parallelograms

Let `i, j, k` be distinct. If `U_{ij}` and `U_{jk}` are nontrivial for an ergodic diagonal-invariant
probability measure carried by a compact diagonal-invariant set, every conull set contains `x`,
`u x`, `v x`, `v u x`, `u v x` for some nonidentity `u ∈ U_{ij}` and `v ∈ U_{jk}`
(`exists_typical_parallelogram`). On a suitable conull set, the averaged leaf measures with `L = 1`
for either subgroup agree at points related by the other; the proof applies Fubini's theorem to
their product.
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal Matrix
open MathlibExt.Dynamics.Ergodic.HopfArgument SmoothedLeafMeasures

/-- The flow of a root subgroup on the space of lattices: at time `r`, the action of `rootG hij r`.
-/
noncomputable def rootFlow {i j : Fin 3} (hij : i ≠ j) (r : ℝ) (x : X) : X := rootG hij r • x

/-- The flow of a root subgroup is jointly measurable. -/
theorem measurable_rootFlow {i j : Fin 3} (hij : i ≠ j) :
    Measurable fun p : X × ℝ ↦ rootFlow hij p.2 p.1 :=
  (((continuous_rootG hij).comp continuous_snd).smul continuous_fst).measurable

/-- The flow property: moving by the time `r'` and then by `r` is moving by `r + r'`. -/
theorem rootFlow_add {i j : Fin 3} (hij : i ≠ j) (r r' : ℝ) (x : X) :
    rootFlow hij r (rootFlow hij r' x) = rootFlow hij (r + r') x := by
  rw [rootFlow, rootFlow, rootFlow, smul_smul, ← Matrix.SpecialLinearGroup.transvection_add]

/-- A diagonal element multiplies the time of the flow of `U_{ij}` by the exponential of the
difference of its exponents at `i` and at `j`. -/
theorem aG_smul_rootG {i j : Fin 3} (hij : i ≠ j) (s t r : ℝ) (x : X) :
    aG s t • rootG hij r • x =
      rootG hij (Real.exp (ex s t i - ex s t j) * r) • aG s t • x := by
  rw [smul_smul, aG_mul_rootG, mul_smul]

private theorem measurable_diag : Measurable fun q : X × (ℝ × ℝ) ↦ aG q.2.1 q.2.2 • q.1 :=
  ((continuous_aG.comp continuous_snd).smul continuous_fst).measurable

/-- For a probability measure satisfying `AErg`, every measurable set invariant up to null sets
under each diagonal element is null or conull. -/
private theorem null_or_conull_of_ae_invariant (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : AErg μ) {N : Set X} (hN : MeasurableSet N)
    (h : ∀ s t : ℝ, ∀ᵐ x ∂μ, aG s t • x ∈ N ↔ x ∈ N) : μ N = 0 ∨ μ Nᶜ = 0 := by
  set N' : Set X := {x | (volume : Measure (ℝ × ℝ)) {p | aG p.1 p.2 • x ∉ N} = 0} with hN'
  have hBm : MeasurableSet {q : X × (ℝ × ℝ) | aG q.2.1 q.2.2 • q.1 ∉ N} :=
    (measurable_diag hN).compl
  have hN'm : MeasurableSet N' :=
    (measurable_measure_prodMk_left hBm) (measurableSet_singleton 0)
  have hinv' : ∀ s t : ℝ, (fun x : X ↦ aG s t • x) ⁻¹' N' = N' := by
    intro s t
    ext x
    have hset : {p : ℝ × ℝ | aG p.1 p.2 • aG s t • x ∉ N} =
        (fun p : ℝ × ℝ ↦ p + (s, t)) ⁻¹' {p | aG p.1 p.2 • x ∉ N} := by
      ext p
      simp only [mem_ofPred_eq, mem_preimage]
      rw [smul_smul, aG_mul_aG, Prod.fst_add, Prod.snd_add]
    simp only [hN', mem_preimage, mem_ofPred_eq, hset, measure_preimage_add_right]
  have hae : ∀ᵐ x ∂μ, x ∈ N' ↔ x ∈ N := by
    have hm : MeasurableSet {q : X × (ℝ × ℝ) | aG q.2.1 q.2.2 • q.1 ∈ N ↔ q.1 ∈ N} := by
      have h1 := measurable_diag hN
      have h2 : MeasurableSet {q : X × (ℝ × ℝ) | q.1 ∈ N} := measurable_fst hN
      have : {q : X × (ℝ × ℝ) | aG q.2.1 q.2.2 • q.1 ∈ N ↔ q.1 ∈ N} =
          ((fun q : X × (ℝ × ℝ) ↦ aG q.2.1 q.2.2 • q.1) ⁻¹' N ∩ {q | q.1 ∈ N}) ∪
            (((fun q : X × (ℝ × ℝ) ↦ aG q.2.1 q.2.2 • q.1) ⁻¹' N)ᶜ ∩ {q | q.1 ∈ N}ᶜ) := by
        ext q
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
        tauto
      rw [this]
      exact (h1.inter h2).union (h1.compl.inter h2.compl)
    have h3 : ∀ᵐ x ∂μ, ∀ᵐ p : ℝ × ℝ, aG p.1 p.2 • x ∈ N ↔ x ∈ N :=
      (Measure.ae_ae_comm hm).2 (Eventually.of_forall fun p ↦ h p.1 p.2)
    filter_upwards [h3] with x hx
    by_cases hxN : x ∈ N
    · refine iff_of_true (ae_iff.1 (hx.mono fun p hp ↦ hp.2 hxN)) hxN
    · refine iff_of_false (fun hx' ↦ ?_) hxN
      have h4 : ∀ᵐ p : ℝ × ℝ, aG p.1 p.2 • x ∈ N := ae_iff.2 hx'
      obtain ⟨p, hp1, hp2⟩ := (h4.and hx).exists
      exact hxN (hp2.1 hp1)
  have hset : N' =ᵐ[μ] N := Filter.eventuallyEqSet_iff.2 hae
  rcases herg N' hN'm hinv' with h0 | h0
  · exact Or.inl ((measure_congr hset).symm.trans h0)
  · exact Or.inr ((measure_congr hset.compl).symm.trans h0)

/-- Let `μ` be an ergodic diagonal-invariant probability measure. The root subgroup `U_{ij}` is
trivial for `μ` as soon as, for some conull set `Z` and some measurable set `X₁` of positive
measure, no nonzero time of its flow carries a point of `X₁ ∩ Z` into `Z`: almost every point is
carried into `X₁ ∩ Z` by many diagonal elements. -/
theorem isTrivialRoot_of_alone (μ : Measure X) [IsProbabilityMeasure μ] (hinv : AInv μ)
    (herg : AErg μ) {i j : Fin 3} (hij : i ≠ j) {X₁ Z : Set X} (hX₁m : MeasurableSet X₁)
    (hX₁ : μ X₁ ≠ 0) (hZ : μ Zᶜ = 0)
    (h : ∀ x ∈ X₁, x ∈ Z → ∀ s, rootFlow hij s x ∈ Z → s = 0) : IsTrivialRoot μ hij := by
  set B : Set X := toMeasurable μ Zᶜ with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : μ B = 0 := by rw [hB, measure_toMeasurable, hZ]
  have hBZ : ∀ x ∉ B, x ∈ Z := fun x hx ↦ by
    by_contra h'
    exact hx (subset_toMeasurable _ _ h')
  set Y : Set X := X₁ \ B with hY
  have hYm : MeasurableSet Y := hX₁m.diff hBm
  have hYμ : μ Y ≠ 0 := by
    intro h0
    refine hX₁ (measure_mono_null (t := Y ∪ B) (fun x hx ↦ ?_) (measure_union_null h0 hB0))
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · exact Or.inl ⟨hx, hxB⟩
  have hYm' : MeasurableSet {q : X × (ℝ × ℝ) | aG q.2.1 q.2.2 • q.1 ∈ Y} := measurable_diag hYm
  set N : Set X := {x | (volume : Measure (ℝ × ℝ)) {p | aG p.1 p.2 • x ∈ Y} ≠ 0} with hN
  have hNm : MeasurableSet N :=
    ((measurable_measure_prodMk_left hYm') (measurableSet_singleton 0)).compl
  have hNinv : ∀ s t : ℝ, (fun x : X ↦ aG s t • x) ⁻¹' N = N := by
    intro s t
    ext x
    have hset : {p : ℝ × ℝ | aG p.1 p.2 • aG s t • x ∈ Y} =
        (fun p : ℝ × ℝ ↦ p + (s, t)) ⁻¹' {p | aG p.1 p.2 • x ∈ Y} := by
      ext p
      simp only [mem_ofPred_eq, mem_preimage]
      rw [smul_smul, aG_mul_aG, Prod.fst_add, Prod.snd_add]
    simp only [hN, mem_preimage, mem_ofPred_eq, hset, measure_preimage_add_right]
  have hN0 : μ Nᶜ = 0 := by
    refine (herg N hNm hNinv).resolve_left fun h0 ↦ ?_
    have h1 : ∀ᵐ x ∂μ, ∀ᵐ p : ℝ × ℝ, aG p.1 p.2 • x ∉ Y := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      simp only [hN, mem_ofPred_eq, not_not] at hx
      exact measure_eq_zero_iff_ae_notMem.1 hx
    obtain ⟨p, hp⟩ := ((Measure.ae_ae_comm hYm'.compl).1 h1).exists
    refine hYμ ?_
    rw [← (hinv p.1 p.2).measure_preimage hYm.nullMeasurableSet]
    exact measure_eq_zero_iff_ae_notMem.2 hp
  have hB1 : ∀ᵐ x ∂μ, ∀ᵐ p : ℝ × ℝ, aG p.1 p.2 • x ∉ B :=
    (Measure.ae_ae_comm (measurable_diag hBm).compl).2 (Eventually.of_forall fun p ↦
      (hinv p.1 p.2).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 hB0))
  refine ⟨{x | x ∈ N ∧ ∀ᵐ p : ℝ × ℝ, aG p.1 p.2 • x ∉ B}, ?_, ?_⟩
  · exact ae_iff.1 ((measure_eq_zero_iff_ae_notMem.1 hN0).mono (fun x hx ↦ not_not.1 hx)
      |>.and hB1)
  · rintro x ⟨hxN, -⟩ r ⟨-, hr⟩
    obtain ⟨p, hp1, hp2⟩ : ∃ p : ℝ × ℝ, aG p.1 p.2 • x ∈ Y ∧ aG p.1 p.2 • rootG hij r • x ∉ B := by
      by_contra! hno
      exact hxN (measure_mono_null (fun p hp ↦ not_not.2 (hno p hp)) (ae_iff.1 hr))
    rw [aG_smul_rootG] at hp2
    have h0 := h _ hp1.1 (hBZ _ hp1.2) _ (hBZ _ hp2)
    exact (mul_eq_zero.1 h0).resolve_left (Real.exp_pos _).ne'

/-- For an ergodic diagonal-invariant probability measure and a nontrivial root subgroup, the
averaged leaf measure with `L = 1` charges nonzero times at almost every point. -/
private theorem ae_avgLeaf_ne_zero (μ : Measure X) [IsProbabilityMeasure μ] (hinv : AInv μ)
    (herg : AErg μ) {i j : Fin 3} (hij : i ≠ j) (h : ¬ IsTrivialRoot μ hij) :
    ∀ᵐ x ∂μ, avgLeaf μ (measurable_rootFlow hij) 1 x {0}ᶜ ≠ 0 := by
  have hI : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  set N : ℝ → Set X := fun L ↦ {x | avgLeaf μ (measurable_rootFlow hij) L x {0}ᶜ = 0} with hN
  have hNm : ∀ L, MeasurableSet (N L) := fun L ↦
    measurable_avgLeaf (measurable_rootFlow hij) L hI (measurableSet_singleton 0)
  -- scaling
  have hscale : ∀ (s t L : ℝ), ∀ᵐ x ∂μ,
      aG s t • x ∈ N (Real.exp (ex s t i - ex s t j) * L) ↔ x ∈ N L := fun s t L ↦
    ae_avgLeaf_map (measurable_rootFlow hij) (Real.exp_pos _) (hinv s t)
      (c := fun x ↦ aG (-s) (-t) • x) (hinv (-s) (-t)).measurable
      (fun x ↦ by rw [smul_smul, aG_neg_mul, one_smul]) fun r x ↦ aG_smul_rootG hij s t r x
  have hmeas : ∀ lam > 0, ∀ L, μ (N (lam * L)) = μ (N L) := by
    intro lam hlam L
    obtain ⟨s, t, hst⟩ := exists_ex_sub hij (Real.log lam)
    have h1 := hscale s t L
    rw [hst, Real.exp_log hlam] at h1
    rw [← (hinv s t).measure_preimage (hNm _).nullMeasurableSet]
    exact measure_congr (Filter.eventuallyEqSet_iff.2 h1)
  -- all the sets `N L`, `L > 0`, agree up to null sets
  have hle : ∀ L > 0, ∀ L', L ≤ L' → N L' =ᵐ[μ] N L := by
    intro L hL L' hLL'
    refine ae_eq_of_ae_subset_of_measure_ge
      (ae_avgLeaf_mono (measurable_rootFlow hij) hLL') ?_ (hNm _).nullMeasurableSet
      (measure_ne_top _ _)
    have := hmeas (L' / L) (div_pos (hL.trans_le hLL') hL) L
    rw [div_mul_cancel₀ _ hL.ne'] at this
    exact this.ge
  have hall : ∀ L > 0, N L =ᵐ[μ] N 1 := by
    intro L hL
    rcases le_total 1 L with h1 | h1
    · exact hle 1 one_pos L h1
    · exact (hle L hL 1 h1).symm
  have hinv1 : ∀ s t : ℝ, ∀ᵐ x ∂μ, aG s t • x ∈ N 1 ↔ x ∈ N 1 := by
    intro s t
    have hlam := Real.exp_pos (ex s t i - ex s t j)
    filter_upwards [hscale s t (Real.exp (ex s t i - ex s t j))⁻¹,
      Filter.eventuallyEqSet_iff.1 (hall _ (inv_pos.2 hlam))] with x h1 h2
    rw [mul_inv_cancel₀ hlam.ne'] at h1
    exact h1.trans h2
  rcases null_or_conull_of_ae_invariant μ herg (hNm 1) hinv1 with h0 | h0
  · exact measure_eq_zero_iff_ae_notMem.1 h0
  · exfalso
    apply h
    refine ⟨⋂ n : ℕ, N (n + 1), ?_, fun x hx r hy ↦ ?_⟩
    · rw [compl_iInter]
      refine measure_iUnion_null fun n ↦ ?_
      rw [measure_congr (hall (n + 1) (by positivity)).compl]
      exact h0
    · obtain ⟨n, hn⟩ := exists_nat_gt |r|
      exact eq_zero_of_avgLeaf (measurable_rootFlow hij)
        (rootFlow_add hij) (L := n + 1) (by linarith) (mem_iInter.1 hx n) (mem_iInter.1 hy n)

/-- **Hopf argument for averaged leaf measures.** Let a diagonal-invariant probability measure be
carried by a compact set mapped into itself by a diagonal element centralizing `U_{pq}` and
contracting `U_{cd}` and `U_{ik}`. Suppose that the commutator of `u_{pq}(r)` and `u_{cd}(s)` has
parameter `e r s` in `U_{ik}`, with `|e| ≤ 1`. On a suitable conull set the `U_{pq}` averaged leaf
measures for `L = 1` agree at points related by `U_{cd}`. -/
private theorem exists_conull_avgLeaf_eq (μ : Measure X) [IsProbabilityMeasure μ] (hinv : AInv μ)
    {K₀ : Set X} (hK₀ : IsCompact K₀) (hμK : μ K₀ = 1) {s₀ t₀ : ℝ}
    (hmaps : ∀ x ∈ K₀, aG s₀ t₀ • x ∈ K₀) {p q c d i k : Fin 3} (hpq : p ≠ q) (hcd : c ≠ d)
    (hik : i ≠ k) (hcent : ex s₀ t₀ p = ex s₀ t₀ q) (hc1 : ex s₀ t₀ c < ex s₀ t₀ d)
    (hc2 : ex s₀ t₀ i < ex s₀ t₀ k) {e : ℝ} (he : |e| ≤ 1)
    (hcomm : ∀ r s : ℝ, rootG hpq r * rootG hcd s =
      rootG hik (e * (r * s)) * (rootG hcd s * rootG hpq r)) :
    ∃ H : Set X, μ Hᶜ = 0 ∧ ∀ x ∈ H, ∀ s : ℝ, rootG hcd s • x ∈ H →
      avgLeaf μ (measurable_rootFlow hpq) 1 (rootG hcd s • x) =
        avgLeaf μ (measurable_rootFlow hpq) 1 x := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  set T : X → X := fun x ↦ aG s₀ t₀ • x with hT
  set φ : ℝ → X → X := rootFlow hpq with hφdef
  have hφ : Measurable fun z : X × ℝ ↦ φ z.2 z.1 := measurable_rootFlow hpq
  have hTφ : ∀ r x, T (φ r x) = φ r (T x) := by
    intro r x
    simp only [hT, hφdef, rootFlow]
    rw [aG_smul_rootG, hcent, sub_self, Real.exp_zero, one_mul]
  -- the smoothed measure and its compact carrier
  set ν : Measure X := (orbitMeasure μ φ 1).fst with hν
  have hνmap : ν = (μ.prod (volume.restrict (Icc (0 : ℝ) 1))).map fun z ↦ φ z.2 z.1 := by
    rw [hν, orbitMeasure, Measure.fst, Measure.map_map measurable_fst (hφ.prodMk measurable_snd)]
    rfl
  have hTν : MeasurePreserving T ν ν := by
    refine ⟨(hinv s₀ t₀).measurable, ?_⟩
    have hcomp : T ∘ (fun z : X × ℝ ↦ φ z.2 z.1) = (fun z : X × ℝ ↦ φ z.2 z.1) ∘ Prod.map T id := by
      funext z
      exact hTφ z.2 z.1
    conv_rhs => rw [hνmap]
    rw [hνmap, Measure.map_map (hinv s₀ t₀).measurable hφ, hcomp,
      ← Measure.map_map hφ ((hinv s₀ t₀).measurable.prodMap measurable_id),
      ← Measure.map_prod_map _ _ (hinv s₀ t₀).measurable measurable_id, Measure.map_id]
    congr 2
    exact (hinv s₀ t₀).map_eq
  set K₁ : Set X := (fun z : ℝ × X ↦ rootG hpq z.1 • z.2) '' (Icc 0 1 ×ˢ K₀) with hK₁
  have hK₁c : IsCompact K₁ := (isCompact_Icc.prod hK₀).image
    (((continuous_rootG hpq).comp continuous_fst).smul continuous_snd)
  have hTK₁ : ∀ x ∈ K₁, ∀ n : ℕ, T^[n] x ∈ K₁ := fun x hx n ↦ by
    refine Set.MapsTo.iterate (fun z hz ↦ ?_) n hx
    obtain ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ := hz
    exact ⟨(r, T y), ⟨hr, hmaps y hy⟩, (hTφ r y).symm⟩
  -- pairs that differ by elements of `U_{ik} U_{cd}` are contracted uniformly
  set l₁ := Real.exp (ex s₀ t₀ c - ex s₀ t₀ d) with hl₁
  set l₂ := Real.exp (ex s₀ t₀ i - ex s₀ t₀ k) with hl₂
  have h1pos : 0 < l₁ := Real.exp_pos _
  have h2pos : 0 < l₂ := Real.exp_pos _
  have h1lt : l₁ < 1 := (Real.exp_lt_exp.2 (sub_neg.2 hc1)).trans_eq Real.exp_zero
  have h2lt : l₂ < 1 := (Real.exp_lt_exp.2 (sub_neg.2 hc2)).trans_eq Real.exp_zero
  have hTn : ∀ (n : ℕ) (a b : ℝ) (x : X), T^[n] (rootG hik a • rootG hcd b • x) =
      (rootG hik (l₂ ^ n * a) * rootG hcd (l₁ ^ n * b)) • T^[n] x := fun n a b x ↦ by
    simp only [hT, smul_iterate_apply, aG_pow_smul_rootG, mul_smul, hl₁, hl₂]
  set S : ℕ → Set (X × X) := fun R ↦ {z | z.1 ∈ K₁ ∧ ∃ a b : ℝ, |a| ≤ R ∧ |b| ≤ R ∧
    z.2 = rootG hik a • rootG hcd b • z.1} with hS
  have hmono : Monotone S := by
    rintro R R' h ⟨x, y⟩ ⟨hx, a, b, ha, hb, hy⟩
    have h' : (R : ℝ) ≤ R' := by exact_mod_cast h
    exact ⟨hx, a, b, ha.trans h', hb.trans h', hy⟩
  have hcontr : ∀ R, ∀ δ > 0, ∃ n, ∀ z ∈ S R, dist (T^[n] z.1) (T^[n] z.2) < δ := by
    intro R δ hδ
    obtain ⟨V, hV, V', hV', hVV'⟩ :=
      exists_nhds_dist_smul_lt hK₁c (isCompact_singleton (x := (1 : G))) hδ
    have hcont : Continuous fun z : ℝ × ℝ ↦ rootG hik z.1 * rootG hcd z.2 :=
      ((continuous_rootG hik).comp continuous_fst).mul ((continuous_rootG hcd).comp continuous_snd)
    have hev : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), rootG hik z.1 * rootG hcd z.2 ∈ V :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hlim : ∀ l : ℝ, 0 < l → l < 1 → ∀ᶠ n : ℕ in atTop, l ^ n * (R : ℝ) < η := by
      intro l h0 h1
      have : Tendsto (fun n : ℕ ↦ l ^ n * (R : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const (R : ℝ)
      exact this.eventually (gt_mem_nhds hη)
    obtain ⟨n, hn1, hn2⟩ := ((hlim l₁ h1pos h1lt).and (hlim l₂ h2pos h2lt)).exists
    refine ⟨n, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, a, b, ha, hb, hy⟩
    simp only at hx hy ⊢
    subst hy
    have hmem : rootG hik (l₂ ^ n * a) * rootG hcd (l₁ ^ n * b) ∈ V :=
      hball (y := (l₂ ^ n * a, l₁ ^ n * b)) (by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul,
          abs_mul, abs_of_pos (pow_pos h1pos n), abs_of_pos (pow_pos h2pos n)]
        exact ⟨(mul_le_mul_of_nonneg_left ha (pow_pos h2pos n).le).trans_lt hn2,
          (mul_le_mul_of_nonneg_left hb (pow_pos h1pos n).le).trans_lt hn1⟩)
    have h := hVV' _ hmem 1 (mem_of_mem_nhds hV') 1 rfl _ (hTK₁ x hx n)
    rw [mul_one, mul_one, one_smul, ← hTn] at h
    rw [dist_comm]
    exact h
  -- the distribution functions of the leafwise measures are invariant under `T`
  set f : ℚ → X → ℝ := fun u z ↦ (leafKernel μ φ 1 z (Iic (u : ℝ))).toReal with hf
  have hfm : ∀ u, Measurable (f u) := fun u ↦
    (Kernel.measurable_coe _ measurableSet_Iic).ennreal_toReal
  have hfi : ∀ u, Integrable (f u) ν := fun u ↦ by
    refine Integrable.of_bound (hfm u).aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hkinv : ∀ᵐ z ∂ν, leafKernel μ φ 1 (T z) = leafKernel μ φ 1 z := by
    have h := ae_leafKernel_map (μ := μ) (φ := φ) hφ (L := 1) one_pos (hinv s₀ t₀)
      (c := fun x ↦ aG (-s₀) (-t₀) • x) (hinv (-s₀) (-t₀)).measurable
      (fun x ↦ by rw [smul_smul, aG_neg_mul, one_smul]) (fun r x ↦ by
        rw [one_mul]; exact hTφ r x)
    filter_upwards [h] with z hz
    rw [one_mul] at hz
    simpa using hz
  choose Z hZ0 hZ using fun u ↦ exists_conull_eq_of_contracted hTν (hfm u) (hfi u)
    (hkinv.mono fun z hz ↦ by simp only [hf, Function.comp_apply, hz]) hmono hcontr
  have hgood : ∀ᵐ z ∂ν, ∀ u, z ∈ Z u := ae_all_iff.2 fun u ↦ ae_iff.2 (hZ0 u)
  have hae := ae_of_ae_fst_orbitMeasure (μ := μ) hφ hgood
  have hK0 : ∀ᵐ x ∂μ, x ∈ K₀ :=
    ae_iff.2 ((prob_compl_eq_zero_iff hK₀.isClosed.measurableSet).2 hμK)
  refine ⟨{x | x ∈ K₀ ∧ ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), ∀ u, φ r x ∈ Z u},
    ae_iff.1 (hK0.and hae), ?_⟩
  rintro x ⟨hxK, hx⟩ s ⟨-, hy⟩
  refine avgLeaf_congr hφ 1 ?_
  filter_upwards [hx, hy, ae_restrict_mem measurableSet_Icc] with r hr hr' hrI
  -- `φ r (u x)` and `φ r x` differ by an element of `U_{ik} U_{cd}`
  have hrel : φ r (rootG hcd s • x) = rootG hik (e * (r * s)) • rootG hcd s • φ r x := by
    simp only [hφdef, rootFlow]
    rw [smul_smul, hcomm, mul_smul, mul_smul]
  obtain ⟨R, hR⟩ := exists_nat_ge |s|
  have hpair : (φ r x, φ r (rootG hcd s • x)) ∈ S R := by
    refine ⟨⟨(r, x), ⟨hrI, hxK⟩, rfl⟩, e * (r * s), s, ?_, hR, hrel⟩
    rw [abs_mul, abs_mul, abs_of_nonneg hrI.1]
    calc |e| * (r * |s|) ≤ 1 * (1 * |s|) :=
          mul_le_mul he (mul_le_mul_of_nonneg_right hrI.2 (abs_nonneg s))
            (mul_nonneg hrI.1 (abs_nonneg s)) zero_le_one
      _ ≤ R := by linarith
  have hval : ∀ u, f u (φ r x) = f u (φ r (rootG hcd s • x)) := fun u ↦
    hZ u R _ hpair (hr u) (hr' u)
  refine (Measure.ext_of_Iic _ _ fun w ↦ ?_).symm
  -- distribution functions that agree at rational points agree
  have hrat : ∀ u : ℚ, leafKernel μ φ 1 (φ r x) (Iic (u : ℝ)) =
      leafKernel μ φ 1 (φ r (rootG hcd s • x)) (Iic (u : ℝ)) := fun u ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (hval u)
  have hIic : Iic w = ⋂ u : {u : ℚ // w < u}, Iic ((u : ℚ) : ℝ) := by
    ext v
    simp only [mem_Iic, mem_iInter, Subtype.forall]
    refine ⟨fun h u hu ↦ h.trans hu.le, fun h ↦ le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_⟩
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn ha
    exact (h u hu1).trans hu2.le
  have : Nonempty {u : ℚ // w < u} := by
    obtain ⟨u, hu, -⟩ := exists_rat_btwn (lt_add_one w)
    exact ⟨⟨u, hu⟩⟩
  have hdir : Directed (· ⊇ ·) fun u : {u : ℚ // w < u} ↦ Iic ((u : ℚ) : ℝ) := by
    intro u v
    refine ⟨⟨min u v, by push_cast; exact lt_min u.2 v.2⟩, ?_, ?_⟩
    · exact Iic_subset_Iic.2 (by push_cast; exact min_le_left _ _)
    · exact Iic_subset_Iic.2 (by push_cast; exact min_le_right _ _)
  rw [hIic, hdir.measure_iInter (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
    ⟨Classical.arbitrary _, measure_ne_top _ _⟩,
    hdir.measure_iInter (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
    ⟨Classical.arbitrary _, measure_ne_top _ _⟩]
  exact iInf_congr fun u ↦ hrat u

/-- The commutator relation of root elements:
`u_{ij}(s) u_{jk}(t) = u_{ik}(s t) u_{jk}(t) u_{ij}(s)` for distinct `i, j, k`. -/
theorem rootG_comm {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s t : ℝ) :
    rootG hij s * rootG hjk t = rootG hik (s * t) * (rootG hjk t * rootG hij s) := by
  apply Subtype.ext
  change Matrix.transvection i j s * Matrix.transvection j k t =
    Matrix.transvection i k (s * t) * (Matrix.transvection j k t * Matrix.transvection i j s)
  simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm, add_zero]
  abel

/-- Every conull set contains a measurable conull set. -/
private theorem exists_measurable_conull_subset (μ : Measure X) {Z : Set X} (hZ : μ Zᶜ = 0) :
    ∃ Z' ⊆ Z, MeasurableSet Z' ∧ μ Z'ᶜ = 0 := by
  refine ⟨(toMeasurable μ Zᶜ)ᶜ, fun x hx ↦ ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
  · by_contra hc
    exact hx (subset_toMeasurable μ _ hc)
  · rw [compl_compl, measure_toMeasurable, hZ]

/-- **Typical parallelograms.** If `U_{ij}` and `U_{jk}` are nontrivial for an ergodic
diagonal-invariant probability measure carried by a compact diagonal-invariant set, every conull set
contains the vertices `x`, `u x`, `v x`, `v u x`, `u v x` for some nontrivial `u ∈ U_{ij}` and
`v ∈ U_{jk}`, the indices `i, j, k` being distinct. -/
theorem exists_typical_parallelogram (μ : Measure X) [IsProbabilityMeasure μ] (hinv : AInv μ)
    (herg : AErg μ) {K₀ : Set X} (hK₀ : IsCompact K₀) (hμK : μ K₀ = 1)
    (hmaps : ∀ s t, ∀ x ∈ K₀, aG s t • x ∈ K₀) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (h1 : ¬ IsTrivialRoot μ hij) (h2 : ¬ IsTrivialRoot μ hjk) {Z : Set X}
    (hZ : μ Zᶜ = 0) :
    ∃ x ∈ Z, ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ rootG hij s • x ∈ Z ∧ rootG hjk t • x ∈ Z ∧
      rootG hjk t • rootG hij s • x ∈ Z ∧ rootG hij s • rootG hjk t • x ∈ Z := by
  -- the leafwise measures along each root do not change along the other one
  obtain ⟨s₁, t₁, hi₁, hj₁, hk₁⟩ := exists_ex_eq hij hjk hik
    (show (-1 : ℝ) + -1 + 2 = 0 by norm_num)
  obtain ⟨s₂, t₂, hi₂, hj₂, hk₂⟩ := exists_ex_eq hij hjk hik
    (show (-2 : ℝ) + 1 + 1 = 0 by norm_num)
  obtain ⟨H₁, hH₁, hα⟩ := exists_conull_avgLeaf_eq μ hinv hK₀ hμK (hmaps s₁ t₁) hij hjk hik
    (by rw [hi₁, hj₁]) (by rw [hj₁, hk₁]; norm_num) (by rw [hi₁, hk₁]; norm_num) (e := 1)
    (by norm_num) (fun r s ↦ by rw [one_mul]; exact rootG_comm hij hjk hik r s)
  obtain ⟨H₂, hH₂, hβ⟩ := exists_conull_avgLeaf_eq μ hinv hK₀ hμK (hmaps s₂ t₂) hjk hij hik
    (by rw [hj₂, hk₂]) (by rw [hi₂, hj₂]; norm_num) (by rw [hi₂, hk₂]; norm_num) (e := -1)
    (by norm_num) (fun r s ↦ by
      rw [rootG_comm hij hjk hik, ← mul_assoc, ← Matrix.SpecialLinearGroup.transvection_add,
        show -1 * (r * s) + s * r = 0 by ring,
        Matrix.SpecialLinearGroup.transvection_coeff_zero, one_mul])
  have hUm := measurable_rootFlow hij
  have hVm := measurable_rootFlow hjk
  have hU0 : ∀ x : X, rootFlow hij 0 x = x := fun x ↦ by simp [rootFlow]
  have hV0 : ∀ x : X, rootFlow hjk 0 x = x := fun x ↦ by simp [rootFlow]
  -- nested conull sets of typical points
  have hint : μ (Z ∩ H₁ ∩ H₂)ᶜ = 0 := by
    rw [compl_inter, compl_inter]
    exact measure_union_null (measure_union_null hZ hH₁) hH₂
  obtain ⟨Z₀, hZ₀sub, hZ₀m, hZ₀⟩ := exists_measurable_conull_subset μ hint
  have hG₁ : μ {x | x ∈ Z₀ ∧ avgLeaf μ hUm 1 x {s | rootG hij s • x ∉ Z₀} = 0 ∧
      avgLeaf μ hVm 1 x {t | rootG hjk t • x ∉ Z₀} = 0}ᶜ = 0 :=
    ae_iff.1 ((ae_iff.2 hZ₀).and ((ae_avgLeaf_mem hUm hU0 (rootFlow_add hij) 1 hZ₀m hZ₀).and
      (ae_avgLeaf_mem hVm hV0 (rootFlow_add hjk) 1 hZ₀m hZ₀)))
  obtain ⟨Z₁, hZ₁sub, hZ₁m, hZ₁⟩ := exists_measurable_conull_subset μ hG₁
  obtain ⟨x, hx₁, hxU, hxV, hα0, hβ0⟩ := ((ae_iff.2 hZ₁ : ∀ᵐ x ∂μ, x ∈ Z₁).and
    ((ae_avgLeaf_mem hUm hU0 (rootFlow_add hij) 1 hZ₁m hZ₁).and
      ((ae_avgLeaf_mem hVm hV0 (rootFlow_add hjk) 1 hZ₁m hZ₁).and
        ((ae_avgLeaf_ne_zero μ hinv herg hij h1).and
          (ae_avgLeaf_ne_zero μ hinv herg hjk h2))))).exists
  set α := avgLeaf μ hUm 1 x with hαdef
  set β := avgLeaf μ hVm 1 x with hβdef
  have hUae : ∀ᵐ s ∂α, rootG hij s • x ∈ Z₁ := ae_iff.2 hxU
  have hVae : ∀ᵐ t ∂β, rootG hjk t • x ∈ Z₁ := ae_iff.2 hxV
  have hx₀ := hZ₀sub (hZ₁sub hx₁).1
  -- `v u x` is typical for almost every pair of times
  have hVU : ∀ᵐ s ∂α, ∀ᵐ t ∂β, rootG hjk t • rootG hij s • x ∈ Z₀ := by
    filter_upwards [hUae] with s hs
    have hs' := hZ₁sub hs
    have heq : avgLeaf μ hVm 1 (rootG hij s • x) = β := hβ x hx₀.2 s (hZ₀sub hs'.1).2
    have h3 := hs'.2.2
    rw [heq] at h3
    exact ae_iff.2 h3
  -- and so is `u v x`
  have hUV : ∀ᵐ s ∂α, ∀ᵐ t ∂β, rootG hij s • rootG hjk t • x ∈ Z₀ := by
    have hm : MeasurableSet {z : ℝ × ℝ | rootG hij z.1 • rootG hjk z.2 • x ∈ Z₀} := by
      have hc : Continuous fun z : ℝ × ℝ ↦ rootG hij z.1 • rootG hjk z.2 • x :=
        ((continuous_rootG hij).comp continuous_fst).smul
          (((continuous_rootG hjk).comp continuous_snd).smul continuous_const)
      exact hc.measurable hZ₀m
    refine (Measure.ae_ae_comm hm).2 ?_
    filter_upwards [hVae] with t ht
    have ht' := hZ₁sub ht
    have heq : avgLeaf μ hUm 1 (rootG hjk t • x) = α := hα x hx₀.1.2 t (hZ₀sub ht'.1).1.2
    have h3 := ht'.2.1
    rw [heq] at h3
    exact ae_iff.2 h3
  -- pick nonzero times
  have hpick : ∀ (m : Measure ℝ) (Q : ℝ → Prop), m {0}ᶜ ≠ 0 → (∀ᵐ r ∂m, Q r) → ∃ r ≠ 0, Q r := by
    intro m Q hm hQ
    by_contra! hno
    exact hm (measure_mono_null (fun r hr ↦ hno r hr) (ae_iff.1 hQ))
  obtain ⟨s, hs0, hsZ, hsVU, hsUV⟩ := hpick α _ hα0 (hUae.and (hVU.and hUV))
  obtain ⟨t, ht0, htZ, htVU, htUV⟩ := hpick β _ hβ0 (hVae.and (hsVU.and hsUV))
  exact ⟨x, hx₀.1.1, s, t, hs0, ht0, (hZ₀sub (hZ₁sub hsZ).1).1.1, (hZ₀sub (hZ₁sub htZ).1).1.1,
    (hZ₀sub htVU).1.1, (hZ₀sub htUV).1.1⟩

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
