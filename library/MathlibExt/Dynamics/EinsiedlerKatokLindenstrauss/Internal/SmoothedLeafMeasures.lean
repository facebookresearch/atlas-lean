/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Leafwise measures of a flow by smoothing

Let `φ` be a measurable flow on `α` and `μ` a finite measure. Smoothing `μ` along the flow over a
time interval `[0, L]` gives the image of the product of `μ` and Lebesgue measure restricted to
`[0, L]` under `(x, r) ↦ (φ r x, r)`, a finite measure on `α × ℝ`; its conditional measures
`leafKernel μ φ L z` describe the part of `μ` on the orbit of `z` at times in `[0, L]` before `z`.
For almost every `z` under the first marginal, the conditional measure gives zero mass to the times
`r` with `φ (-r) z` outside a fixed measurable conull set. For each measure-preserving map with a
measurable left inverse multiplying the time of the flow by `lam > 0`, equivariance holds almost
everywhere for this marginal when the interval length changes from `L` to `lam * L`
(`ae_leafKernel_map`).

Averaging them gives, for each point `x`, a finite measure `avgLeaf μ hφ L x` on the times of the
orbit of `x`. For almost every `x` it gives mass zero to the times at which the orbit is outside a
given measurable conull set (`ae_avgLeaf_mem`). Of the equivariance only this is shown: the property
that the averaged measure is concentrated at time zero is preserved, for almost every `x`, by the
maps above when the interval length is scaled by the same factor (`ae_avgLeaf_map`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SmoothedLeafMeasures

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- The image of `μ ⊗ Leb|[0, L]` under `(x, r) ↦ (φ r x, r)`. -/
noncomputable def orbitMeasure (μ : Measure α) (φ : ℝ → α → α) (L : ℝ) : Measure (α × ℝ) :=
  (μ.prod (volume.restrict (Icc 0 L))).map fun p ↦ (φ p.2 p.1, p.2)

/-- The smoothed measure is finite. -/
instance instIsFiniteMeasureOrbitMeasure (μ : Measure α) [IsFiniteMeasure μ] (φ : ℝ → α → α)
    (L : ℝ) : IsFiniteMeasure (orbitMeasure μ φ L) := by
  unfold orbitMeasure
  infer_instance

/-- The leafwise measures of the flow: the conditional measures of `orbitMeasure μ φ L` over the
first coordinate. -/
noncomputable def leafKernel (μ : Measure α) [IsFiniteMeasure μ] (φ : ℝ → α → α) (L : ℝ) :
    Kernel α ℝ := (orbitMeasure μ φ L).condKernel

/-- The leafwise measures are probability measures. -/
instance instIsMarkovKernelLeafKernel (μ : Measure α) [IsFiniteMeasure μ] (φ : ℝ → α → α)
    (L : ℝ) : IsMarkovKernel (leafKernel μ φ L) := by
  unfold leafKernel
  infer_instance

variable {μ : Measure α} [IsFiniteMeasure μ] {φ : ℝ → α → α}

private theorem measurable_flow_pair (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) :
    Measurable fun p : α × ℝ ↦ (φ p.2 p.1, p.2) := hφ.prodMk measurable_snd

omit [IsFiniteMeasure μ] in
/-- A property that holds almost everywhere for the first marginal of the smoothed measure holds at
`φ q x` for almost every `x` and almost every `q ∈ [0, L]`. -/
theorem ae_of_ae_fst_orbitMeasure (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) {L : ℝ}
    {P : α → Prop} (h : ∀ᵐ z ∂(orbitMeasure μ φ L).fst, P z) :
    ∀ᵐ x ∂μ, ∀ᵐ q ∂volume.restrict (Icc 0 L), P (φ q x) := by
  have h1 : ∀ᵐ p ∂orbitMeasure μ φ L, P p.1 := ae_of_ae_map measurable_fst.aemeasurable h
  have h2 := ae_of_ae_map (measurable_flow_pair hφ).aemeasurable h1
  exact Measure.ae_ae_of_ae_prod h2

/-- Let `Z` be a measurable conull set. For almost every `x` and almost every `q ∈ [0, L]`, the
leafwise measure at `φ q x` gives mass zero to the times `r` at which `φ (q - r) x` is not in
`Z`. -/
private theorem ae_leafKernel_mem (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) {L : ℝ} {Z : Set α} (hZm : MeasurableSet Z)
    (hZ : μ Zᶜ = 0) : ∀ᵐ x ∂μ, ∀ᵐ q ∂volume.restrict (Icc 0 L),
      leafKernel μ φ L (φ q x) {r | φ (q - r) x ∉ Z} = 0 := by
  have hm : Measurable fun p : α × ℝ ↦ φ (-p.2) p.1 :=
    hφ.comp (measurable_fst.prodMk measurable_snd.neg)
  set A : Set (α × ℝ) := {p | φ (-p.2) p.1 ∉ Z} with hA
  have hAm : MeasurableSet A := (hm hZm).compl
  have hA0 : orbitMeasure μ φ L A = 0 := by
    rw [orbitMeasure, Measure.map_apply (measurable_flow_pair hφ) hAm]
    have hset : (fun p : α × ℝ ↦ (φ p.2 p.1, p.2)) ⁻¹' A = Zᶜ ×ˢ univ := by
      ext p
      simp [hA, hadd, h0]
    rw [hset, Measure.prod_prod, hZ, zero_mul]
  rw [← (orbitMeasure μ φ L).disintegrate (orbitMeasure μ φ L).condKernel,
    Measure.compProd_apply hAm] at hA0
  have h1 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hAm)).1 hA0
  refine (ae_of_ae_fst_orbitMeasure hφ h1).mono fun x hx ↦ hx.mono fun q hq ↦ ?_
  have hset : {r | φ (q - r) x ∉ Z} = Prod.mk (φ q x) ⁻¹' A := by
    ext r
    simp [hA, hadd, sub_eq_neg_add]
  rw [hset]
  exact hq

/-- Multiplication by `lam > 0` maps Lebesgue measure on `[0, L]` to a multiple of that on
`[0, lam L]`. -/
private theorem map_mul_volume_restrict {lam : ℝ} (hlam : 0 < lam) (L : ℝ) :
    (volume.restrict (Icc 0 L)).map (fun r ↦ lam * r) =
      ENNReal.ofReal lam⁻¹ • volume.restrict (Icc 0 (lam * L)) := by
  have hpre : Icc 0 L = (fun r ↦ lam * r) ⁻¹' Icc 0 (lam * L) := by
    ext r
    simp only [mem_Icc, mem_preimage]
    constructor
    · exact fun h ↦ ⟨mul_nonneg hlam.le h.1, mul_le_mul_of_nonneg_left h.2 hlam.le⟩
    · exact fun h ↦ ⟨nonneg_of_mul_nonneg_right h.1 hlam, le_of_mul_le_mul_left h.2 hlam⟩
  rw [hpre, ← Measure.restrict_map (measurable_const_mul lam) measurableSet_Icc,
    Real.map_volume_mul_left hlam.ne', abs_of_pos (inv_pos.2 hlam), Measure.restrict_smul]

/-- Equivariance of the leafwise measures: if `a` preserves `μ`, has a measurable left inverse and
multiplies the time of the flow by `lam > 0`, then `leafKernel μ φ (lam L) (a z)` is the image of
`leafKernel μ φ L z` under multiplication by `lam`, for almost every `z` with respect to the first
marginal of the smoothed measure. -/
theorem ae_leafKernel_map (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) {L lam : ℝ} (hlam : 0 < lam)
    {a c : α → α} (ha : MeasurePreserving a μ μ) (hc : Measurable c) (hca : ∀ x, c (a x) = x)
    (haφ : ∀ r x, a (φ r x) = φ (lam * r) (a x)) :
    ∀ᵐ z ∂(orbitMeasure μ φ L).fst,
      (leafKernel μ φ (lam * L) (a z)).map (fun r ↦ lam⁻¹ * r) = leafKernel μ φ L z := by
  set Θ := orbitMeasure μ φ L with hΘ
  set Θ' := orbitMeasure μ φ (lam * L) with hΘ'
  set g : α × ℝ → α × ℝ := fun p ↦ (a p.1, lam * p.2) with hg
  have hgm : Measurable g := (ha.measurable.comp measurable_fst).prodMk (measurable_snd.const_mul _)
  -- the image of `Θ` under `g` is a multiple of `Θ'`
  have hmap : Θ.map g = ENNReal.ofReal lam⁻¹ • Θ' := by
    have hcomp : g ∘ (fun p : α × ℝ ↦ (φ p.2 p.1, p.2)) =
        (fun p : α × ℝ ↦ (φ p.2 p.1, p.2)) ∘ Prod.map a (fun r ↦ lam * r) := by
      funext p
      simp [hg, haφ]
    rw [hΘ, hΘ', orbitMeasure, orbitMeasure, Measure.map_map hgm (measurable_flow_pair hφ), hcomp,
      ← Measure.map_map (measurable_flow_pair hφ)
        (ha.measurable.prodMap (measurable_const_mul lam)),
      ← Measure.map_prod_map _ _ ha.measurable (measurable_const_mul lam), ha.map_eq,
      map_mul_volume_restrict hlam L, Measure.prod_smul_right, Measure.map_smul]
    exact (measurable_flow_pair hφ).aemeasurable
  have hinvm : Measurable fun r : ℝ ↦ lam⁻¹ * r := measurable_const_mul _
  set κ' : Kernel α ℝ := ((leafKernel μ φ (lam * L)).comap a ha.measurable).map
    (fun r ↦ lam⁻¹ * r) with hκ'
  have hκ'apply : ∀ z, κ' z = (leafKernel μ φ (lam * L) (a z)).map (fun r ↦ lam⁻¹ * r) := fun z ↦ by
    rw [hκ', Kernel.map_apply _ hinvm, Kernel.comap_apply]
  have : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map _ hinvm
  have hdis : Θ = Θ.fst ⊗ₘ κ' := by
    ext A hA
    set B : Set (α × ℝ) := {p | (c p.1, lam⁻¹ * p.2) ∈ A} with hB
    have hBm : MeasurableSet B :=
      ((hc.comp measurable_fst).prodMk (measurable_snd.const_mul lam⁻¹)) hA
    have hgB : g ⁻¹' B = A := by
      ext p
      simp [hB, hg, hca, inv_mul_cancel_left₀ hlam.ne']
    set F : α → ℝ≥0∞ := fun w ↦ leafKernel μ φ (lam * L) w (Prod.mk w ⁻¹' B) with hF
    have hFm : Measurable F := Kernel.measurable_kernel_prodMk_left hBm
    have hfst : Θ.fst.map a = ENNReal.ofReal lam⁻¹ • Θ'.fst := by
      rw [Measure.fst, Measure.map_map ha.measurable measurable_fst,
        show a ∘ Prod.fst = Prod.fst ∘ g from rfl, ← Measure.map_map measurable_fst hgm, hmap,
        Measure.map_smul, Measure.fst]
      exact measurable_fst.aemeasurable
    calc Θ A = Θ.map g B := by rw [Measure.map_apply hgm hBm, hgB]
      _ = ENNReal.ofReal lam⁻¹ * Θ' B := by rw [hmap]; rfl
      _ = ENNReal.ofReal lam⁻¹ * ∫⁻ w, F w ∂Θ'.fst := by
          congr 1
          conv_lhs => rw [← Θ'.disintegrate Θ'.condKernel]
          exact Measure.compProd_apply hBm
      _ = ∫⁻ w, F w ∂(Θ.fst.map a) := by rw [hfst, lintegral_smul_measure]; rfl
      _ = ∫⁻ z, F (a z) ∂Θ.fst := lintegral_map hFm ha.measurable
      _ = (Θ.fst ⊗ₘ κ') A := by
          rw [Measure.compProd_apply hA]
          refine lintegral_congr fun z ↦ ?_
          rw [hκ'apply, Measure.map_apply hinvm (measurable_prodMk_left hA)]
          simp only [hF]
          congr 1
          ext r
          simp [hB, hca]
  exact (eq_condKernel_of_measure_eq_compProd κ' hdis).mono fun z hz ↦ by rw [← hκ'apply, hz]; rfl

/-! ### Averaged leaf measures -/

/-- The integral over `q ∈ [0, L]` of the law of `q - r`, where `r` has law
`leafKernel μ φ L (φ q x)`: a finite measure on the times of the orbit of `x`, not normalized. -/
noncomputable def avgLeaf (μ : Measure α) [IsFiniteMeasure μ] {φ : ℝ → α → α}
    (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (L : ℝ) (x : α) : Measure ℝ :=
  ((volume.restrict (Icc 0 L)) ⊗ₘ ((leafKernel μ φ L).comap (fun q ↦ φ q x)
    (hφ.comp measurable_prodMk_left))).map fun p ↦ p.1 - p.2

/-- The averaged leaf measures are finite. -/
instance instIsFiniteMeasureAvgLeaf (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (L : ℝ) (x : α) :
    IsFiniteMeasure (avgLeaf μ hφ L x) := by
  unfold avgLeaf
  infer_instance

/-- The averaged leaf measure of a set. -/
private theorem avgLeaf_apply (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (L : ℝ) (x : α)
    {I : Set ℝ} (hI : MeasurableSet I) : avgLeaf μ hφ L x I =
      ∫⁻ q in Icc 0 L, leafKernel μ φ L (φ q x) {r | q - r ∈ I} := by
  have hm : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2 := measurable_fst.sub measurable_snd
  rw [avgLeaf, Measure.map_apply hm hI, Measure.compProd_apply (hm hI)]
  rfl

private theorem measurable_leaf_slice (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (L : ℝ)
    {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable fun p : α × ℝ ↦ leafKernel μ φ L (φ p.2 p.1) {r | p.2 - r ∈ I} := by
  have hA : MeasurableSet {z : (α × ℝ) × ℝ | z.1.2 - z.2 ∈ I} :=
    (measurable_fst.snd.sub measurable_snd) hI
  exact Kernel.measurable_kernel_prodMk_left (κ := (leafKernel μ φ L).comap
    (fun p : α × ℝ ↦ φ p.2 p.1) hφ) hA

/-- The mass that the averaged leaf measure at `x` gives to a fixed measurable set is a measurable
function of `x`. -/
theorem measurable_avgLeaf (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (L : ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) : Measurable fun x ↦ avgLeaf μ hφ L x I := by
  simp only [avgLeaf_apply hφ L _ hI]
  exact (measurable_leaf_slice hφ L hI).lintegral_prod_right'

/-- For measurable `I`, the averaged leaf measure at `x` gives `I` mass zero if and only if, for
Lebesgue-almost every `q ∈ [0, L]`, `leafKernel μ φ L (φ q x)` gives `{r | q - r ∈ I}` mass zero. -/
private theorem avgLeaf_eq_zero_iff (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (L : ℝ) (x : α)
    {I : Set ℝ} (hI : MeasurableSet I) : avgLeaf μ hφ L x I = 0 ↔
      ∀ᵐ q ∂volume.restrict (Icc 0 L), leafKernel μ φ L (φ q x) {r | q - r ∈ I} = 0 := by
  rw [avgLeaf_apply hφ L x hI]
  exact lintegral_eq_zero_iff ((measurable_leaf_slice hφ L hI).comp measurable_prodMk_left)

/-- Let `Z` be a measurable conull set. For almost every `x`, the averaged leaf measure at `x` gives
mass zero to the times `s` at which `φ s x` is not in `Z`. -/
theorem ae_avgLeaf_mem (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) (L : ℝ) {Z : Set α} (hZm : MeasurableSet Z)
    (hZ : μ Zᶜ = 0) : ∀ᵐ x ∂μ, avgLeaf μ hφ L x {s | φ s x ∉ Z} = 0 := by
  filter_upwards [ae_leafKernel_mem hφ h0 hadd hZm hZ (L := L)] with x hx
  exact (avgLeaf_eq_zero_iff hφ L x ((hφ.comp measurable_prodMk_left) hZm).compl).2 hx

/-- If the leafwise measures at `φ q x` and at `φ q y` agree for almost every `q ∈ [0, L]`, then `x`
and `y` have the same averaged leaf measure. -/
theorem avgLeaf_congr (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (L : ℝ) {x y : α}
    (h : ∀ᵐ q ∂volume.restrict (Icc 0 L), leafKernel μ φ L (φ q x) = leafKernel μ φ L (φ q y)) :
    avgLeaf μ hφ L x = avgLeaf μ hφ L y :=
  congrArg (Measure.map fun p : ℝ × ℝ ↦ p.1 - p.2) (Measure.compProd_congr h)

/-- If the averaged leaf measures at `x` and at `φ s x`, where `|s| < L`, both charge only the time
`0`, then `s = 0`. -/
theorem eq_zero_of_avgLeaf (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1)
    (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) {L : ℝ} {x : α} {s : ℝ} (hs : |s| < L)
    (hx : avgLeaf μ hφ L x {0}ᶜ = 0) (hy : avgLeaf μ hφ L (φ s x) {0}ᶜ = 0) : s = 0 := by
  have hI : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  rw [avgLeaf_eq_zero_iff hφ L _ hI, ae_restrict_iff' measurableSet_Icc] at hx hy
  -- shift the second condition by `s`
  have hy' := (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae hy
  have hpos : 0 < volume (Icc (max 0 s) (min L (L + s))) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos, sub_pos]
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    exact max_lt (lt_min (by linarith) (by linarith)) (lt_min h2 (by linarith))
  obtain ⟨q, hq, h1, h2⟩ : ∃ q ∈ Icc (max 0 s) (min L (L + s)),
      (q ∈ Icc 0 L → leafKernel μ φ L (φ q x) {r | q - r ∈ ({0}ᶜ : Set ℝ)} = 0) ∧
      (q - s ∈ Icc 0 L →
        leafKernel μ φ L (φ (q - s) (φ s x)) {r | q - s - r ∈ ({0}ᶜ : Set ℝ)} = 0) := by
    by_contra! hno
    refine hpos.ne' (measure_mono_null (fun q hq ↦ ?_) (ae_iff.1 (hx.and hy')))
    intro hc
    exact absurd (hc.2 (hno q hq hc.1).1) (hno q hq hc.1).2
  obtain ⟨hq1, hq2⟩ := hq
  have e1 := h1 ⟨(le_max_left _ _).trans hq1, hq2.trans (min_le_left _ _)⟩
  have e2 := h2 ⟨by linarith [(le_max_right 0 s).trans hq1],
    by linarith [hq2.trans (min_le_right _ _)]⟩
  rw [hadd, sub_add_cancel] at e2
  by_contra hne
  have huniv : (univ : Set ℝ) ⊆
      {r | q - r ∈ ({0}ᶜ : Set ℝ)} ∪ {r | q - s - r ∈ ({0}ᶜ : Set ℝ)} := by
    intro r _
    by_cases h : q - r = 0
    · refine Or.inr fun h' ↦ hne ?_
      have h'' : q - s - r = 0 := h'
      linarith
    · exact Or.inl h
  have := measure_mono_null huniv (measure_union_null e1 e2)
  rw [measure_univ] at this
  exact one_ne_zero this

/-- Let `a` preserve `μ`, have a measurable left inverse and multiply the time of the flow by
`lam > 0`. For almost every `x`, the averaged leaf measure at `a x` over the interval `[0, lam L]`
charges only the time `0` if and only if that at `x` over `[0, L]` does. -/
theorem ae_avgLeaf_map (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) {L lam : ℝ} (hlam : 0 < lam)
    {a c : α → α} (ha : MeasurePreserving a μ μ) (hc : Measurable c) (hca : ∀ x, c (a x) = x)
    (haφ : ∀ r x, a (φ r x) = φ (lam * r) (a x)) :
    ∀ᵐ x ∂μ, avgLeaf μ hφ (lam * L) (a x) {0}ᶜ = 0 ↔ avgLeaf μ hφ L x {0}ᶜ = 0 := by
  have hI : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  filter_upwards [ae_of_ae_fst_orbitMeasure hφ (ae_leafKernel_map hφ hlam ha hc hca haφ (L := L))]
    with x hx
  rw [avgLeaf_eq_zero_iff hφ _ _ hI, avgLeaf_eq_zero_iff hφ _ _ hI]
  have hm : Measurable fun q : ℝ ↦ lam * q := measurable_const_mul lam
  have hPm : MeasurableSet {q : ℝ | leafKernel μ φ (lam * L) (φ q (a x))
      {r | q - r ∈ ({0}ᶜ : Set ℝ)} = 0} :=
    ((measurable_leaf_slice hφ (lam * L) hI).comp measurable_prodMk_left)
      (measurableSet_singleton 0)
  have hiff : (∀ᵐ q ∂volume.restrict (Icc 0 (lam * L)), leafKernel μ φ (lam * L) (φ q (a x))
      {r | q - r ∈ ({0}ᶜ : Set ℝ)} = 0) ↔ ∀ᵐ q ∂volume.restrict (Icc 0 L),
      leafKernel μ φ (lam * L) (φ (lam * q) (a x)) {r | lam * q - r ∈ ({0}ᶜ : Set ℝ)} = 0 := by
    rw [← ae_map_iff hm.aemeasurable hPm, map_mul_volume_restrict hlam L,
      Measure.ae_ennreal_smul_measure_iff (by simpa using hlam)]
  rw [hiff]
  refine eventually_congr (hx.mono fun q hq ↦ ?_)
  have hJ : MeasurableSet {r : ℝ | q - r ∈ ({0}ᶜ : Set ℝ)} :=
    (measurable_const.sub measurable_id) hI
  rw [← hq, haφ, Measure.map_apply (measurable_const_mul _) hJ]
  have hset : {r | lam * q - r ∈ ({0}ᶜ : Set ℝ)} =
      (fun r ↦ lam⁻¹ * r) ⁻¹' {r | q - r ∈ ({0}ᶜ : Set ℝ)} := by
    ext r
    simp only [mem_compl_iff, mem_singleton_iff, mem_ofPred_eq, mem_preimage, sub_eq_zero]
    rw [eq_inv_mul_iff_mul_eq₀ hlam.ne']
  rw [hset]

/-- A point mass charges only points `r` with `κ {r}ᶜ = 0`. -/
private theorem measure_compl_singleton_ne_zero {κ : Measure ℝ} [IsProbabilityMeasure κ] {q : ℝ}
    (hq : κ {q}ᶜ = 0) : κ {r | κ {r}ᶜ ≠ 0} = 0 := by
  refine measure_mono_null (t := {q}ᶜ) (fun r hr hrq ↦ ?_) hq
  have h : r = q := hrq
  exact hr (h ▸ hq)

/-- Let `L ≤ L'`. For almost every `x`, if the averaged leaf measure at `x` over `[0, L']` charges
only the time `0`, so does that over `[0, L]`. -/
theorem ae_avgLeaf_mono (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) {L L' : ℝ} (hL : L ≤ L') :
    ∀ᵐ x ∂μ, avgLeaf μ hφ L' x {0}ᶜ = 0 → avgLeaf μ hφ L x {0}ᶜ = 0 := by
  have hI : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  set κ := leafKernel μ φ L' with hκ
  -- the points `(z, r)` where `κ z` is a point mass, but not at `r`
  have hm1 : Measurable fun p : α × ℝ ↦ κ p.1 {p.2}ᶜ := by
    have hA : MeasurableSet {w : (α × ℝ) × ℝ | w.2 ∈ ({w.1.2}ᶜ : Set ℝ)} :=
      (measurableSet_eq_fun measurable_snd measurable_fst.snd).compl
    exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) hA
  have hA1 : MeasurableSet {p : α × ℝ | κ p.1 {p.2}ᶜ ≠ 0} :=
    (hm1 (measurableSet_singleton 0)).compl
  have hm2 : Measurable fun z ↦ κ z {r | κ z {r}ᶜ ≠ 0} :=
    Kernel.measurable_kernel_prodMk_left hA1
  set C : Set (α × ℝ) := {p | κ p.1 {r | κ p.1 {r}ᶜ ≠ 0} = 0 ∧ κ p.1 {p.2}ᶜ ≠ 0} with hC
  have hCm : MeasurableSet C := ((hm2.comp measurable_fst) (measurableSet_singleton 0)).inter hA1
  have hC' : orbitMeasure μ φ L' C = 0 := by
    rw [← (orbitMeasure μ φ L').disintegrate (orbitMeasure μ φ L').condKernel,
      Measure.compProd_apply hCm]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : κ z {r | κ z {r}ᶜ ≠ 0} = 0
    · exact measure_mono_null (fun r hr ↦ hr.2) hz
    · have : Prod.mk z ⁻¹' C = ∅ := Set.eq_empty_of_forall_notMem fun r hr ↦ hz hr.1
      simp only [this, measure_empty, Pi.zero_apply]
  have hC0 : orbitMeasure μ φ L C = 0 := by
    have hle : orbitMeasure μ φ L ≤ orbitMeasure μ φ L' := by
      unfold orbitMeasure
      exact Measure.map_mono (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Icc_subset_Icc_right hL) le_rfl)) (measurable_flow_pair hφ)
    exact le_antisymm ((hle C).trans hC'.le) zero_le
  rw [← (orbitMeasure μ φ L).disintegrate (orbitMeasure μ φ L).condKernel,
    Measure.compProd_apply hCm] at hC0
  have h1 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hCm)).1 hC0
  filter_upwards [ae_of_ae_fst_orbitMeasure hφ h1] with x hx hx'
  rw [avgLeaf_eq_zero_iff hφ _ _ hI] at hx' ⊢
  have hx'' := ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hL) le_rfl) hx'
  filter_upwards [hx, hx''] with q hq hq'
  have hset : ∀ q : ℝ, {r | q - r ∈ ({0}ᶜ : Set ℝ)} = {q}ᶜ := by
    intro q
    ext r
    simp only [mem_compl_iff, mem_singleton_iff, mem_ofPred_eq, sub_eq_zero]
    exact not_congr eq_comm
  rw [hset] at hq' ⊢
  -- `κ (φ q x)` is the point mass at `q`
  refine measure_mono_null (fun r hr ↦ ?_) (show leafKernel μ φ L (φ q x)
    (Prod.mk (φ q x) ⁻¹' C) = 0 from hq)
  refine ⟨measure_compl_singleton_ne_zero hq', fun h0 ↦ ?_⟩
  have huniv : (univ : Set ℝ) ⊆ {q}ᶜ ∪ {r}ᶜ := by
    intro u _
    by_cases hu : u = q
    · exact Or.inr fun h ↦ hr ((show u = r from h).symm.trans hu)
    · exact Or.inl hu
  have h2 := measure_mono_null huniv (measure_union_null hq' h0)
  rw [measure_univ] at h2
  exact one_ne_zero h2

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SmoothedLeafMeasures
