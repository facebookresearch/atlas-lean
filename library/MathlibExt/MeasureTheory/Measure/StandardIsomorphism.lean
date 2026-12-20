/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.MeasureTheory.Measure.Atomless
import MathlibExt.Probability.Copula.Basic
import MathlibExt.Probability.Density.DistributionFunction

/-!
# The isomorphism theorem for standard probability spaces

Every standard Borel space with an atomless probability measure is isomorphic, by a measurable
bijection with measurable inverse that preserves the measures, to the unit interval with
Lebesgue measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MathlibExt.StandardProbabilitySpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ### Distribution functions of atomless measures on the line -/

-- The distribution function of a probability measure on `ℝ` with null singletons is continuous.
private lemma continuous_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (cdf ν) :=
  CDIS.continuous_cdf_of_measure_singleton fun x => measure_singleton x

-- The distribution function carries an atomless probability measure to Lebesgue measure on
-- `[0, 1]` (the probability integral transform).
private lemma map_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ν.map (cdf ν) = volume.restrict (Icc (0 : ℝ) 1) :=
  MathlibExt.Probability.map_cdf_eq_uniform ν (continuous_cdf ν)

-- Every level set of the distribution function is null.
private lemma measure_cdf_preimage_singleton (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (c : ℝ) : ν (cdf ν ⁻¹' {c}) = 0 := by
  rw [← Measure.map_apply (continuous_cdf ν).measurable (measurableSet_singleton c), map_cdf]
  exact measure_singleton c

-- The distribution function is injective on a conull Borel set: off the level sets through
-- rational points, two points with the same value would trap a rational between them.
private lemma exists_injOn_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ G : Set ℝ, MeasurableSet G ∧ ν Gᶜ = 0 ∧ InjOn (cdf ν) G := by
  have hFm : Monotone (cdf ν) := monotone_cdf ν
  refine ⟨(⋃ q : ℚ, cdf ν ⁻¹' {cdf ν q})ᶜ,
    (MeasurableSet.iUnion fun q =>
      (continuous_cdf ν).measurable (measurableSet_singleton _)).compl, ?_, ?_⟩
  · rw [compl_compl]
    exact measure_iUnion_null fun q => measure_cdf_preimage_singleton ν _
  · intro s hs t ht hst
    by_contra hne
    simp only [mem_compl_iff, mem_iUnion, mem_preimage, mem_singleton_iff, not_exists] at hs ht
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn h
      exact hs q (le_antisymm (hFm hsq.le) ((hFm hqt.le).trans hst.ge))
    · obtain ⟨q, htq, hqs⟩ := exists_rat_btwn h
      exact ht q (le_antisymm (hFm htq.le) ((hFm hqs.le).trans hst.le))

/-! ### Null uncountable sets and gluing -/

private lemma not_countable_real : ¬Countable ℝ := fun h =>
  Cardinal.not_countable_real (countable_univ_iff.2 h)

-- An uncountable standard Borel space carries an uncountable null Borel set for every finite
-- measure: among the uncountably many disjoint fibres of `ℝ × ℝ`, only countably many have
-- positive measure.
private lemma exists_null_not_countable [StandardBorelSpace X] (hX : ¬Countable X)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ K : Set X, MeasurableSet K ∧ ¬K.Countable ∧ μ K = 0 := by
  have hR2 : ¬Countable (ℝ × ℝ) := fun h =>
    not_countable_real (Prod.fst_surjective.countable (α := ℝ × ℝ) (β := ℝ))
  let g : X ≃ᵐ ℝ × ℝ := PolishSpace.measurableEquivOfNotCountable hX hR2
  let A : ℝ → Set X := fun x => g ⁻¹' ({x} ×ˢ univ)
  have hA : ∀ x, MeasurableSet (A x) := fun x =>
    g.measurable ((measurableSet_singleton x).prod MeasurableSet.univ)
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun x y hxy =>
    ((disjoint_singleton.2 hxy).set_prod_left _ _).preimage g
  have hc := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ hA hdisj
    (measure_ne_top _ _)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ {x | 0 < μ (A x)} := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real (hc.mono fun x _ => h x)
  refine ⟨A x, hA x, fun hcount => ?_, by simpa using hx⟩
  have h1 : ({x} ×ˢ (univ : Set ℝ)).Countable := by
    have := hcount.image g
    rwa [MeasurableEquiv.image_preimage] at this
  have h2 := h1.image Prod.snd
  rw [snd_image_prod (singleton_nonempty x)] at h2
  exact Cardinal.not_countable_real h2

-- Gluing: a measure-preserving map that is injective on a conull set agrees almost everywhere
-- with a measure-preserving Borel isomorphism, provided both sides have uncountable null sets.
private lemma exists_measurableEquiv_of_injOn [StandardBorelSpace X] [StandardBorelSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν) {A : Set X}
    (hA : MeasurableSet A) (hA0 : μ Aᶜ = 0) (hinj : InjOn f A) {K : Set X}
    (hK : MeasurableSet K) (hKc : ¬K.Countable) (hK0 : μ K = 0) {L : Set Y}
    (hL : MeasurableSet L) (hLc : ¬L.Countable) (hL0 : ν L = 0) :
    ∃ Φ : X ≃ᵐ Y, MeasurePreserving Φ μ ν := by
  classical
  set A' : Set X := A ∩ Kᶜ ∩ f ⁻¹' Lᶜ with hA'def
  have hA' : MeasurableSet A' := (hA.inter hK.compl).inter (hf.measurable hL.compl)
  have hA'0 : μ A'ᶜ = 0 := by
    have hsub : A'ᶜ ⊆ Aᶜ ∪ K ∪ f ⁻¹' L := by
      intro x hx
      by_contra h
      simp only [mem_union, mem_compl_iff, mem_preimage, not_or, not_not] at h
      exact hx ⟨⟨h.1.1, h.1.2⟩, h.2⟩
    refine measure_mono_null hsub (measure_union_null (measure_union_null hA0 hK0) ?_)
    rw [← Measure.map_apply hf.measurable hL, hf.map_eq]
    exact hL0
  have := hA'.standardBorel
  have := hA'.compl.standardBorel
  let g : A' → Y := fun x => f x
  have hg : MeasurableEmbedding g :=
    (hf.measurable.comp measurable_subtype_coe).measurableEmbedding
      fun x y hxy => Subtype.ext (hinj x.2.1.1 y.2.1.1 hxy)
  have hB : MeasurableSet (range g) := hg.measurableSet_range
  have := hB.compl.standardBorel
  have hZ : ¬Countable (A'ᶜ : Set X) := by
    rw [countable_coe_iff]
    exact fun h => hKc (h.mono (show K ⊆ A'ᶜ from fun x hx hx' => hx'.1.2 hx))
  have hW : ¬Countable ((range g)ᶜ : Set Y) := by
    rw [countable_coe_iff]
    refine fun h => hLc (h.mono ?_)
    rintro y hy ⟨x, rfl⟩
    exact x.2.2 hy
  let Φ : X ≃ᵐ Y := (MeasurableEquiv.sumCompl hA').symm.trans
    ((hg.equivRange.sumCongr (PolishSpace.measurableEquivOfNotCountable hZ hW)).trans
      (MeasurableEquiv.sumCompl hB))
  have hΦ : ∀ x ∈ A', Φ x = f x := by
    intro x hx
    have h1 : (MeasurableEquiv.sumCompl hA').symm x = Sum.inl ⟨x, hx⟩ :=
      Equiv.Set.sumCompl_symm_apply_of_mem hx
    simp only [Φ, MeasurableEquiv.trans_apply, h1]
    change MeasurableEquiv.sumCompl hB (Sum.inl (hg.equivRange ⟨x, hx⟩)) = f x
    rw [hg.equivRange_apply]
    rfl
  refine ⟨Φ, ⟨Φ.measurable, ?_⟩⟩
  rw [Measure.map_congr (g := f) ?_, hf.map_eq]
  filter_upwards [mem_ae_iff.2 hA'0] with x hx using hΦ x hx

/-- **Isomorphism theorem for standard probability spaces.** Let $X$ be a standard Borel space
and $\mu$ a probability measure on $X$ for which every singleton has measure $0$. Then there is a
bijection $\Phi \colon X \to \mathbb{R}$, measurable with measurable inverse, that carries $\mu$
to Lebesgue measure on $[0, 1]$: $\mu(\Phi^{-1}(B)) = \lambda(B \cap [0, 1])$ for every Borel set
$B \subseteq \mathbb{R}$. -/
theorem exists_measurableEquiv_real [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ Φ : X ≃ᵐ ℝ, MeasurePreserving Φ μ (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hX : ¬Countable X := fun h => by
    have h0 := (countable_univ (α := X)).measure_zero μ
    simp at h0
  let e : X ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hX not_countable_real
  set ν : Measure ℝ := μ.map e with hν
  have : NullSingletonClass ν := ⟨fun a => by
    rw [hν, Measure.map_apply e.measurable (measurableSet_singleton a)]
    exact (subsingleton_singleton.preimage e.injective).measure_zero μ⟩
  obtain ⟨G, hG, hG0, hGinj⟩ := exists_injOn_cdf ν
  obtain ⟨K, hK, hKc, hK0⟩ := exists_null_not_countable hX μ
  have hf : MeasurePreserving (cdf ν ∘ e) μ (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨(continuous_cdf ν).measurable.comp e.measurable, by
      rw [← Measure.map_map (continuous_cdf ν).measurable e.measurable, ← hν, map_cdf]⟩
  refine exists_measurableEquiv_of_injOn hf (e.measurable hG) ?_
    (fun x hx y hy h => e.injective (hGinj hx hy h)) hK hKc hK0 (measurableSet_Ioi (a := 1))
    (fun h => by simpa using h.measure_zero volume) ?_
  · rw [← preimage_compl, ← Measure.map_apply e.measurable hG.compl, ← hν]
    exact hG0
  · rw [Measure.restrict_apply measurableSet_Ioi]
    refine measure_mono_null (fun t ht => ?_) measure_empty
    exact absurd ht.2.2 (not_le.2 ht.1)

/-- **Isomorphism of atomless standard probability spaces.** Let $X$ and $Y$ be standard Borel
spaces with probability measures $\mu$ and $\nu$ under which every singleton has measure $0$.
Then there is a measurable bijection $\Phi \colon X \to Y$ with measurable inverse such that
$\mu(\Phi^{-1}(B)) = \nu(B)$ for every measurable set $B \subseteq Y$. -/
theorem exists_measurableEquiv [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ Φ : X ≃ᵐ Y, MeasurePreserving Φ μ ν := by
  obtain ⟨Φ, hΦ⟩ := exists_measurableEquiv_real μ
  obtain ⟨Ψ, hΨ⟩ := exists_measurableEquiv_real ν
  exact ⟨Φ.trans Ψ.symm, (MeasurePreserving.symm Ψ hΨ).comp hΦ⟩

/-- **Atomlessness on standard Borel spaces.** On a standard Borel space, a finite measure under
which every singleton has measure $0$ is atomless: every measurable set $s$ with $\mu(s) > 0$
contains a measurable set $t$ with $0 < \mu(t) < \mu(s)$. -/
theorem isAtomless_of_nullSingletonClass [StandardBorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NullSingletonClass μ] : IsAtomless μ := by
  intro s hs hpos
  have hfin : μ s ≠ ⊤ := measure_ne_top μ s
  set ρ : Measure X := (μ s)⁻¹ • μ.restrict s with hρ
  have : IsProbabilityMeasure ρ := ⟨by
    rw [hρ, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin]⟩
  have : NullSingletonClass ρ := ⟨fun x => by
    rw [hρ, smul_apply, Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null inter_subset_left (measure_singleton x), smul_zero]⟩
  obtain ⟨Φ, hΦ⟩ := exists_measurableEquiv_real ρ
  set t : Set X := Φ ⁻¹' Iic (1 / 2) ∩ s
  have hmeas : MeasurableSet (Φ ⁻¹' Iic (1 / 2 : ℝ)) := Φ.measurable measurableSet_Iic
  have hρt : (μ s)⁻¹ * μ t = ENNReal.ofReal (1 / 2) := by
    have h := congrArg (fun m : Measure ℝ => m (Iic (1 / 2))) hΦ.map_eq
    simp only [Measure.map_apply Φ.measurable measurableSet_Iic] at h
    rw [hρ, smul_apply, Measure.restrict_apply hmeas, smul_eq_mul] at h
    rw [h, Measure.restrict_apply measurableSet_Iic]
    have h2 : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h, h0, -⟩
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        exact ⟨h, h0, by linarith⟩
    rw [h2, Real.volume_Icc, sub_zero]
  have hμt : μ t = μ s * ENNReal.ofReal (1 / 2) := by
    rw [← hρt, ← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' hfin, one_mul]
  refine ⟨t, inter_subset_right, hmeas.inter hs, ?_, ?_⟩
  · rw [hμt]
    exact ENNReal.mul_pos hpos.ne' (by simp)
  · rw [hμt]
    calc μ s * ENNReal.ofReal (1 / 2) < μ s * 1 :=
          (ENNReal.mul_lt_mul_iff_right hpos.ne' hfin).2 (by norm_num)
      _ = μ s := mul_one _

end MathlibExt.StandardProbabilitySpace
