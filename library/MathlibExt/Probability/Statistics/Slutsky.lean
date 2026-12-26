/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Slutsky's theorem: product, ratio and scalar-multiple forms

Mathlib proves the joint form of Slutsky's theorem,
`MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const`, its continuous-mapping
corollary `TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const`, and the sum
form `TendstoInDistribution.add_of_tendstoInMeasure_const`. This file adds the product, ratio and
scalar-multiple forms.

Throughout, `X n →ᵈ Z` where the `X n` live on one probability space `(Ω'', μ'')` and `Z` may
live on another space `(Ω', μ')`, and `Y n → c` in probability on the same space as the `X n`.
The second limit must be a **constant**: for a nonconstant limit of `Y n`, the marginal
convergences `X n →ᵈ Z`, `Y n →ᵈ W` do not determine the law of `(X n, Y n)`, and none of these
conclusions follow without joint convergence.

## Main statements

* `MeasureTheory.tendstoInMeasure_of_tendstoInDistribution_const`: convergence in distribution
  to a constant implies convergence in probability to it.
* `MeasureTheory.TendstoInMeasure.comp_const_of_continuousAt`: convergence in probability to a
  constant is preserved by a function continuous at that constant.
* `MeasureTheory.TendstoInMeasure.inv_const`: if `Y n → c ≠ 0` in probability then
  `(Y n)⁻¹ → c⁻¹` in probability.
* `MeasureTheory.TendstoInDistribution.mul_of_tendstoInMeasure_const`: `X n * Y n →ᵈ c * Z`.
* `MeasureTheory.TendstoInDistribution.div_of_tendstoInMeasure_const`: `X n / Y n →ᵈ Z / c`
  for `c ≠ 0`.
* `MeasureTheory.TendstoInDistribution.smul_of_tendstoInMeasure_const`: `Y n • X n →ᵈ c • Z`
  for vector-valued `X n` and real `Y n`.
* `MeasureTheory.TendstoInDistribution.congr_hasLaw`: the limit may be replaced by any random
  variable with the same law (a utility shared by the asymptotic-test files).
* `MeasureTheory.TendstoInDistribution.comp_tendsto`, `TendstoInDistribution.congr_eventually`
  and `TendstoInDistribution.congr_map`: convergence in distribution survives reindexing along a
  map tending to the filter, changing the terms almost everywhere for all but eventually many
  indices, and replacing each term by one with the same law on another space.
* `MeasureTheory.TendstoInDistribution.comp_fst` and `TendstoInDistribution.comp_snd`:
  convergence in distribution on one factor of a product of probability spaces.
* `MeasureTheory.tendstoInMeasure_const_of_tendsto`, `TendstoInMeasure.prodMk` and
  `TendstoInMeasure.prodMk_of_tendsto`: a convergent deterministic sequence converges in
  probability, and limits in probability to constants combine into a limit of the pairs.
* `MeasureTheory.TendstoInDistribution.tendstoInMeasure_of_smul_sub`: if `r n → ∞` and
  `r n • (X n - θ)` converges in distribution, then `X n → θ` in probability.

Since a sequence converging in distribution to a constant converges to it in probability, these
theorems also apply when `Y n →ᵈ c` is given.
`TendstoInDistribution.mul_tendstoInMeasure_zero` in
`MathlibExt.Probability.Statistics.MLEAsymptoticNormality` is the `c = 0` case of
`mul_of_tendstoInMeasure_const` composed with that fact.

## References

* A. W. van der Vaart, *Asymptotic Statistics* (1998), Lemma 2.8.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

section ConstLimit

variable {ι Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {l : Filter ι}

/-- **Convergence in distribution to a constant implies convergence in probability.** If the
random variables `X i` on one probability space converge in distribution to the constant `c`,
then they converge to `c` in probability. -/
theorem tendstoInMeasure_of_tendstoInDistribution_const [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ι → Ω → E} {c : E} (h : TendstoInDistribution X l (fun _ : Ω' => c) (fun _ => P) P') :
    TendstoInMeasure P X l (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set F : Set E := {y | ε ≤ dist y c}
  have hF : IsClosed F := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  have hc : (P'.map fun _ : Ω' => c) F = 0 := by
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ hF.measurableSet]
    simp [F, hε.not_ge]
  change (l.limsup fun i ↦ (P.map (X i)) F) ≤ (P'.map fun _ : Ω' => c) F at hlim
  rw [hc] at hlim
  have heq : ∀ i, P {ω | ε ≤ dist (X i ω) c} = (P.map (X i)) F := fun i => by
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hF.measurableSet]
    rfl
  simp_rw [heq]
  refine tendsto_order.2 ⟨fun a ha => absurd ha ENNReal.not_lt_zero, fun a ha => ?_⟩
  exact eventually_lt_of_limsup_lt (hlim.trans_lt ha)

end ConstLimit

variable {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {μ : Measure Ω} {μ' : Measure Ω'} {l : Filter ι}

/-- Convergence in probability to a constant is preserved by a function continuous at that
constant. -/
theorem TendstoInMeasure.comp_const_of_continuousAt {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {Y : ι → Ω → E} {c : E} {f : E → F} (hf : ContinuousAt f c)
    (hY : TendstoInMeasure μ Y l (fun _ ↦ c)) :
    TendstoInMeasure μ (fun n ω ↦ f (Y n ω)) l (fun _ ↦ f c) := by
  rw [tendstoInMeasure_iff_dist] at hY ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hf ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY δ hδ) (fun _ ↦ zero_le)
    fun n ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra h
  exact (hδε (not_le.1 h)).not_ge hω

/-- If `Y n` converges in probability to a nonzero constant `c`, then `(Y n)⁻¹` converges in
probability to `c⁻¹`. -/
theorem TendstoInMeasure.inv_const {Y : ι → Ω → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hY : TendstoInMeasure μ Y l (fun _ ↦ c)) :
    TendstoInMeasure μ (fun n ω ↦ (Y n ω)⁻¹) l (fun _ ↦ c⁻¹) :=
  TendstoInMeasure.comp_const_of_continuousAt (continuousAt_inv₀ hc) hY

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [l.IsCountablyGenerated]

/-- **Slutsky's theorem (scalar-multiple form).** If `X n` converges in distribution to `Z` and
the real random variables `Y n` (on the same space as the `X n`) converge in probability to the
constant `c`, then `Y n • X n` converges in distribution to `c • Z`. -/
theorem TendstoInDistribution.smul_of_tendstoInMeasure_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : ι → Ω → E} {Z : Ω' → E} {Y : ι → Ω → ℝ} {c : ℝ}
    (hXZ : TendstoInDistribution X l Z (fun _ ↦ μ) μ')
    (hY : TendstoInMeasure μ Y l (fun _ ↦ c)) (hY_meas : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInDistribution (fun n ω ↦ Y n ω • X n ω) l (fun ω ↦ c • Z ω) (fun _ ↦ μ) μ' :=
  hXZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : E × ℝ ↦ p.2 • p.1) (by fun_prop) hY hY_meas

/-- **Slutsky's theorem (product form).** If the real random variables `X n` converge in
distribution to `Z` and `Y n` (on the same space as the `X n`) converge in probability to the
constant `c`, then `X n * Y n` converges in distribution to `c * Z`. -/
theorem TendstoInDistribution.mul_of_tendstoInMeasure_const {X Y : ι → Ω → ℝ} {Z : Ω' → ℝ}
    {c : ℝ} (hXZ : TendstoInDistribution X l Z (fun _ ↦ μ) μ')
    (hY : TendstoInMeasure μ Y l (fun _ ↦ c)) (hY_meas : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInDistribution (fun n ω ↦ X n ω * Y n ω) l (fun ω ↦ c * Z ω) (fun _ ↦ μ) μ' :=
  hXZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (by fun_prop) hY hY_meas |>.congr
    (fun _ ↦ ae_of_all _ fun _ ↦ mul_comm _ _) (ae_of_all _ fun _ ↦ rfl)

/-- **Slutsky's theorem (ratio form).** If the real random variables `X n` converge in
distribution to `Z` and `Y n` (on the same space as the `X n`) converge in probability to the
nonzero constant `c`, then `X n / Y n` converges in distribution to `Z / c`. -/
theorem TendstoInDistribution.div_of_tendstoInMeasure_const {X Y : ι → Ω → ℝ} {Z : Ω' → ℝ}
    {c : ℝ} (hc : c ≠ 0) (hXZ : TendstoInDistribution X l Z (fun _ ↦ μ) μ')
    (hY : TendstoInMeasure μ Y l (fun _ ↦ c)) (hY_meas : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInDistribution (fun n ω ↦ X n ω / Y n ω) l (fun ω ↦ Z ω / c) (fun _ ↦ μ) μ' :=
  hXZ.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop) (hY.inv_const hc)
    (fun n ↦ (hY_meas n).inv) |>.congr
    (fun _ ↦ ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)
    (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)

/-- Convergence in distribution depends on the limit only through its law: if `X n →ᵈ Y` and
`Z` (on any probability space) has the same law `ρ` as `Y`, then `X n →ᵈ Z`. -/
theorem TendstoInDistribution.congr_hasLaw {ι Ω Ω₂ Ω₃ E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {l : Filter ι} {μ : ι → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
    {P₂ : Measure Ω₂} {P₃ : Measure Ω₃} [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₃]
    {X : ι → Ω → E} {Y : Ω₂ → E} {Z : Ω₃ → E} {ρ : Measure E}
    (h : TendstoInDistribution X l Y μ P₂) (hY : ProbabilityTheory.HasLaw Y ρ P₂)
    (hZ : ProbabilityTheory.HasLaw Z ρ P₃) :
    TendstoInDistribution X l Z μ P₃ where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    have hlaw : (P₃.map Z).toProbabilityMeasure = (P₂.map Y).toProbabilityMeasure :=
      Subtype.ext (hZ.map_eq.trans hY.map_eq.symm)
    rw [hlaw]
    exact h.tendsto

/-! ### Reindexing, eventual equality, equal laws and pairing -/

section Transfer

variable {ι κ Ω Ω₂ Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ₂ : MeasurableSpace Ω₂}
  {mΩ' : MeasurableSpace Ω'} [TopologicalSpace E] {mE : MeasurableSpace E}
  [OpensMeasurableSpace E] {l : Filter ι} {μ : ι → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ι → Ω → E} {Z : Ω' → E}

/-- **Convergence in distribution along a reindexing.** If `X i` converges in distribution to `Z`
along `l`, and `m k` tends to `l` along `l'`, then `X (m k)` converges in distribution to `Z`
along `l'`.

Source: derived here. -/
theorem TendstoInDistribution.comp_tendsto (h : TendstoInDistribution X l Z μ P')
    {l' : Filter κ} {m : κ → ι} (hm : Tendsto m l' l) :
    TendstoInDistribution (fun k ↦ X (m k)) l' Z (fun k ↦ μ (m k)) P' where
  forall_aemeasurable k := h.forall_aemeasurable (m k)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.comp hm

/-- **Convergence in distribution is unchanged by eventually almost-everywhere equal terms.** If
`X i` converges in distribution to `Z` along `l`, every `Y i` is almost everywhere measurable, and
eventually along `l` each `Y i` equals `X i` almost everywhere, then `Y i` converges in distribution
to `Z`.

Source: derived here. -/
theorem TendstoInDistribution.congr_eventually (h : TendstoInDistribution X l Z μ P')
    {Y : ι → Ω → E} (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hXY : ∀ᶠ i in l, X i =ᵐ[μ i] Y i) :
    TendstoInDistribution Y l Z μ P' where
  forall_aemeasurable := hY
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.congr' (hXY.mono fun _ hi ↦ Subtype.ext (Measure.map_congr hi))

/-- **Convergence in distribution depends only on the laws of the terms.** If `X i` on
`(Ω, μ i)` converges in distribution to `Z` along `l`, and for every `i` the almost everywhere
measurable `Y i` on `(Ω₂, ν i)` has the same law as `X i`, then `Y i` converges in distribution
to `Z`.

Source: derived here. -/
theorem TendstoInDistribution.congr_map (h : TendstoInDistribution X l Z μ P')
    {ν : ι → Measure Ω₂} [∀ i, IsProbabilityMeasure (ν i)] {Y : ι → Ω₂ → E}
    (hY : ∀ i, AEMeasurable (Y i) (ν i)) (heq : ∀ i, (ν i).map (Y i) = (μ i).map (X i)) :
    TendstoInDistribution Y l Z ν P' where
  forall_aemeasurable := hY
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.congr fun i ↦ Subtype.ext (heq i).symm

/-- **Convergence in distribution on the first factor of a product.** If `X i` on `(Ω, P)`
converges in distribution to `Z` along `l`, then for every probability measure `Q` on `Ω₂` the
maps `ω ↦ X i ω.1` on `(Ω × Ω₂, P.prod Q)` converge in distribution to `Z`.

Source: derived here. -/
theorem TendstoInDistribution.comp_fst {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → E} (h : TendstoInDistribution X l Z (fun _ ↦ P) P') (Q : Measure Ω₂)
    [IsProbabilityMeasure Q] :
    TendstoInDistribution (fun i (ω : Ω × Ω₂) ↦ X i ω.1) l Z (fun _ ↦ P.prod Q) P' := by
  have hfst : (P.prod Q).map Prod.fst = P := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hX : ∀ i, AEMeasurable (X i) ((P.prod Q).map Prod.fst) := fun i ↦ by
    rw [hfst]
    exact h.forall_aemeasurable i
  refine h.congr_map (fun i ↦ (hX i).comp_aemeasurable measurable_fst.aemeasurable) fun i ↦ ?_
  rw [show (fun ω : Ω × Ω₂ ↦ X i ω.1) = X i ∘ Prod.fst from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (hX i) measurable_fst.aemeasurable, hfst]

/-- **Convergence in distribution on the second factor of a product.** If `X i` on `(Ω₂, Q)`
converges in distribution to `Z` along `l`, then for every probability measure `P` on `Ω` the
maps `ω ↦ X i ω.2` on `(Ω × Ω₂, P.prod Q)` converge in distribution to `Z`.

Source: derived here. -/
theorem TendstoInDistribution.comp_snd {Q : Measure Ω₂} [IsProbabilityMeasure Q]
    {X : ι → Ω₂ → E} (h : TendstoInDistribution X l Z (fun _ ↦ Q) P') (P : Measure Ω)
    [IsProbabilityMeasure P] :
    TendstoInDistribution (fun i (ω : Ω × Ω₂) ↦ X i ω.2) l Z (fun _ ↦ P.prod Q) P' := by
  have hsnd : (P.prod Q).map Prod.snd = Q := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hX : ∀ i, AEMeasurable (X i) ((P.prod Q).map Prod.snd) := fun i ↦ by
    rw [hsnd]
    exact h.forall_aemeasurable i
  refine h.congr_map (fun i ↦ (hX i).comp_aemeasurable measurable_snd.aemeasurable) fun i ↦ ?_
  rw [show (fun ω : Ω × Ω₂ ↦ X i ω.2) = X i ∘ Prod.snd from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (hX i) measurable_snd.aemeasurable, hsnd]

end Transfer

section Pairing

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {l : Filter ι}

/-- **A convergent deterministic sequence converges in probability.** If `a i → c` along `l` in a
pseudometric space, then the constant maps `fun _ ↦ a i` converge to `c` in probability, for every
measure.

Source: derived here. -/
theorem tendstoInMeasure_const_of_tendsto {E : Type*} [PseudoMetricSpace E] {a : ι → E} {c : E}
    (ha : Tendsto a l (𝓝 c)) : TendstoInMeasure μ (fun i (_ : Ω) ↦ a i) l (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.1 ha ε hε] with i hi
  simp [not_le.2 hi]

/-- **Pairing limits in probability.** If `X i → c` and `Y i → d` in probability along `l`, then
`(X i, Y i) → (c, d)` in probability.

Source: derived here. -/
theorem TendstoInMeasure.prodMk {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : ι → Ω → E} {Y : ι → Ω → F} {c : E} {d : F}
    (hX : TendstoInMeasure μ X l (fun _ ↦ c)) (hY : TendstoInMeasure μ Y l (fun _ ↦ d)) :
    TendstoInMeasure μ (fun i ω ↦ (X i ω, Y i ω)) l (fun _ ↦ (c, d)) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hX ε hε).add (hY ε hε)) (fun _ ↦ zero_le) fun i ↦ ?_
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Prod.dist_eq, le_max_iff] at hω
  exact hω

/-- **Pairing a limit in probability with a deterministic limit.** If `X i → c` in probability
along `l` and `a i → d` along `l`, then `(X i, a i) → (c, d)` in probability.

Source: derived here. -/
theorem TendstoInMeasure.prodMk_of_tendsto {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {X : ι → Ω → E} {a : ι → F} {c : E} {d : F}
    (hX : TendstoInMeasure μ X l (fun _ ↦ c)) (ha : Tendsto a l (𝓝 d)) :
    TendstoInMeasure μ (fun i ω ↦ (X i ω, a i)) l (fun _ ↦ (c, d)) :=
  hX.prodMk (tendstoInMeasure_const_of_tendsto ha)

end Pairing

section Consistency

variable {ι Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {μ : Measure Ω} {μ' : Measure Ω'} {l : Filter ι} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure μ'] [l.IsCountablyGenerated] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Consistency from a scaled limit in distribution.** Let `X i` live on one probability space
and let `l` be countably generated. If `r i → ∞` along `l` and `r i • (X i - θ)` converges in
distribution, then `X i` converges to `θ` in probability.

Source: derived here. -/
theorem TendstoInDistribution.tendstoInMeasure_of_smul_sub {X : ι → Ω → E} {Z : Ω' → E}
    {θ : E} {r : ι → ℝ} (h : TendstoInDistribution (fun i ω ↦ r i • (X i ω - θ)) l Z (fun _ ↦ μ) μ')
    (hr : Tendsto r l atTop) : TendstoInMeasure μ X l (fun _ ↦ θ) := by
  have hr_pos : ∀ᶠ i in l, 0 < r i := hr.eventually_gt_atTop 0
  have h1 : TendstoInDistribution (fun i ω ↦ (r i)⁻¹ • (r i • (X i ω - θ))) l
      (fun _ ↦ (0 : E)) (fun _ ↦ μ) μ' :=
    (h.smul_of_tendstoInMeasure_const
      (tendstoInMeasure_const_of_tendsto (tendsto_inv_atTop_zero.comp hr))
      (fun _ ↦ aemeasurable_const)).congr (fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      (ae_of_all _ fun ω ↦ zero_smul ℝ (Z ω))
  have hXθ : TendstoInMeasure μ (fun i ω ↦ X i ω - θ) l (fun _ ↦ 0) := by
    refine (tendstoInMeasure_of_tendstoInDistribution_const h1).congr' ?_ EventuallyEq.rfl
    filter_upwards [hr_pos] with i hi
    exact ae_of_all _ fun ω ↦ by simp [smul_smul, inv_mul_cancel₀ hi.ne']
  rw [tendstoInMeasure_iff_norm] at hXθ ⊢
  simpa using hXθ

end Consistency

end MeasureTheory
