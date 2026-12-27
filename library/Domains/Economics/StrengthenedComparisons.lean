/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SignalStrengthening
import Domains.Economics.SignalStrengtheningSignalStrengtheningProperties
import Domains.Economics.StrongBlackwellDominance
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Real

/-!
# Strengthened sufficiency, martingale and Lehmann comparisons coincide

For a full-support prior `μ` on a nonempty finite state space `Ω`, this module proves that:

1. sufficiency `π S π'` is equivalent to Blackwell equivalence `π ∨ π' ∼ π`;
2. `O ⊆ B̄ ⊆ S ⊆ M ⊆ B`;
3. any relation `P` with `O ⊆ P ⊆ V_𝒟` for a discriminating class `𝒟` satisfies `P̄ = O`;
   in particular `S̄ = M̄ = B̄ = O`, and for every linear order on `Ω`, Lehmann's class is
   discriminating with strengthening `O`;
4. `π M π'` is equivalent to `C(π) S π'`, where `C(π)` is the belief coarsening of `π`
   under `μ`.
-/

@[expose] public section

open scoped Set BigOperators

namespace MathlibExt.Economics.StrengthenedComparisonsWanted

open Domains.Economics.SignalStrengthening MeasureTheory
open MathlibExt.Economics.SignalStrengtheningWanted (signalStrengthening_properties)
open MathlibExt.Economics.StrongBlackwellDominanceWanted
  (strongBlackwellDominance_iff_revealOrRefine)

-- Section 1: Basic measure, payoff, and join helpers.

private noncomputable def payoff (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) (c : Set (Ω × ℝ))
    (a : Ω → ℝ) : ℝ :=
  ∑ ω, μ ω * sectionProbability Ω c ω * a ω

private noncomputable def cellValue (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (c : Set (Ω × ℝ)) : ℝ :=
  sSup (payoff Ω μ c '' D.val)

private theorem continuous_payoff (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ)
    (c : Set (Ω × ℝ)) :
    Continuous (payoff Ω μ c) :=
  continuous_finsetSum _ fun ω _ => continuous_const.mul (continuous_apply ω)

private theorem payoff_le_cellValue (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (c : Set (Ω × ℝ)) {a : Ω → ℝ} (ha : a ∈ D.val) :
    payoff Ω μ c a ≤ cellValue Ω μ D c :=
  le_csSup (D.2.2.bddAbove_image (continuous_payoff Ω μ c).continuousOn) ⟨a, ha, rfl⟩

private theorem cellValue_le (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) (D : DecisionProblem Ω)
    (c : Set (Ω × ℝ)) {M : ℝ} (h : ∀ a ∈ D.val, payoff Ω μ c a ≤ M) :
    cellValue Ω μ D c ≤ M :=
  csSup_le (D.2.1.image _) (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)

private theorem exists_cellValue_eq (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (c : Set (Ω × ℝ)) :
    ∃ a ∈ D.val, cellValue Ω μ D c = payoff Ω μ c a := by
  obtain ⟨a, ha, hmax⟩ := D.2.2.exists_isMaxOn D.2.1 (continuous_payoff Ω μ c).continuousOn
  exact ⟨a, ha, le_antisymm (cellValue_le Ω μ D c fun b hb => isMaxOn_iff.mp hmax b hb)
    (payoff_le_cellValue Ω μ D c ha)⟩

private theorem payoff_eq_sum (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ) {ι : Type*}
    (I : Finset ι)
    (f : ι → Set (Ω × ℝ)) (c : Set (Ω × ℝ))
    (h : ∀ ω, sectionProbability Ω c ω = ∑ i ∈ I, sectionProbability Ω (f i) ω)
    (a : Ω → ℝ) : payoff Ω μ c a = ∑ i ∈ I, payoff Ω μ (f i) a := by
  simp only [payoff, h, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem cellValue_le_sum (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω)
    {ι : Type*} (I : Finset ι) (f : ι → Set (Ω × ℝ)) (c : Set (Ω × ℝ))
    (h : ∀ ω, sectionProbability Ω c ω = ∑ i ∈ I, sectionProbability Ω (f i) ω) :
    cellValue Ω μ D c ≤ ∑ i ∈ I, cellValue Ω μ D (f i) := by
  obtain ⟨a, ha, hca⟩ := exists_cellValue_eq Ω μ D c
  rw [hca, payoff_eq_sum Ω μ I f c h]
  exact Finset.sum_le_sum fun i _ => payoff_le_cellValue Ω μ D (f i) ha

private theorem volume_ne_top (Ω : Type*) {c : Set (Ω × ℝ)}
    (hc : c ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    volume {x : ℝ | (ω, x) ∈ c} ≠ ⊤ :=
  ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ hx => (hc hx).2)

private theorem sectionProbability_nonneg (Ω : Type*) (c : Set (Ω × ℝ)) (ω : Ω) :
    0 ≤ sectionProbability Ω c ω :=
  measureReal_nonneg

private theorem sectionProbability_empty (Ω : Type*) (ω : Ω) :
    sectionProbability Ω ∅ ω = 0 := by
  simp [sectionProbability]

private theorem sectionProbability_mono (Ω : Type*) {c d : Set (Ω × ℝ)} {ω : Ω}
    (h : ∀ x, (ω, x) ∈ c → (ω, x) ∈ d) (hd : d ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :
    sectionProbability Ω c ω ≤ sectionProbability Ω d ω :=
  measureReal_mono h (volume_ne_top Ω hd ω)

private theorem eventProbability_nonneg (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (c : Set (Ω × ℝ)) : 0 ≤ eventProbability Ω μ c :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω).le (sectionProbability_nonneg Ω _ _)

private theorem eventProbability_eq_zero_iff (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (c : Set (Ω × ℝ)) :
    eventProbability Ω μ c = 0 ↔ ∀ ω, sectionProbability Ω c ω = 0 := by
  rw [eventProbability, Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
    mul_nonneg (hμ ω).le (sectionProbability_nonneg Ω _ _)]
  refine ⟨fun h ω => ?_, fun h ω _ => by rw [h ω, mul_zero]⟩
  exact (mul_eq_zero.mp (h ω (Finset.mem_univ ω))).resolve_left (hμ ω).ne'

private theorem eventProbability_mono (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) {c d : Set (Ω × ℝ)} (h : c ⊆ d)
    (hd : d ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :
    eventProbability Ω μ c ≤ eventProbability Ω μ d :=
  Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (sectionProbability_mono Ω (fun _ hx => h hx) hd) (hμ ω).le

private theorem sectionProbability_eq_sum_biUnion (Ω : Type*) {ι : Type*} (I : Finset ι)
    (f : ι → Set (Ω × ℝ))
    (hsub : ∀ i ∈ I, f i ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ i ∈ I, ∀ ω : Ω, NullMeasurableSet {x : ℝ | (ω, x) ∈ f i} volume)
    (hdisj : (I : Set ι).Pairwise fun i j => Disjoint (f i) (f j)) (ω : Ω) :
    sectionProbability Ω (⋃ i ∈ I, f i) ω = ∑ i ∈ I, sectionProbability Ω (f i) ω := by
  have hU : {x : ℝ | (ω, x) ∈ ⋃ i ∈ I, f i} =
      ⋃ i ∈ I, {x : ℝ | (ω, x) ∈ f i} := by
    ext x; simp
  have hd : (I : Set ι).Pairwise
      (Function.onFun (AEDisjoint volume) fun i => {x : ℝ | (ω, x) ∈ f i}) :=
    fun i hi j hj hij => Disjoint.aedisjoint (Set.disjoint_left.mpr fun x hxi hxj =>
      Set.disjoint_left.mp (hdisj hi hj hij) hxi hxj)
  have hm : ∀ i ∈ I, NullMeasurableSet {x : ℝ | (ω, x) ∈ f i} volume :=
    fun i hi => hmeas i hi ω
  have hfin : ∀ i ∈ I, volume {x : ℝ | (ω, x) ∈ f i} ≠ ⊤ :=
    fun i hi => volume_ne_top Ω (hsub i hi) ω
  unfold sectionProbability
  rw [hU, measureReal_biUnion_finset₀ hd hm hfin]

private theorem sectionProbability_eq_sum_inter (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (σ : Signal Ω) {c : Set (Ω × ℝ)} (hc : c ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
    (hcm : ∀ ω : Ω, NullMeasurableSet {x : ℝ | (ω, x) ∈ c} volume) (ω : Ω) :
    sectionProbability Ω c ω = ∑ t ∈ σ.realizations, sectionProbability Ω (c ∩ t) ω := by
  have hU : c = ⋃ t ∈ σ.realizations, (c ∩ t) := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      have hx' : x ∈ ⋃ t ∈ σ.realizations, t := by rw [σ.covers]; exact hc hx
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx'
      exact ⟨t, ht, hx, hxt⟩
    · rintro ⟨-, -, hx, -⟩; exact hx
  conv_lhs => rw [hU]
  refine sectionProbability_eq_sum_biUnion Ω σ.realizations (fun t => c ∩ t)
    (fun _ _ => Set.inter_subset_left.trans hc) (fun t ht ω' => ?_)
    (fun t₁ ht₁ t₂ ht₂ hne =>
      (σ.pairwise_disjoint t₁ ht₁ t₂ ht₂ hne).mono
        Set.inter_subset_right Set.inter_subset_right) ω
  have heq : {x : ℝ | (ω', x) ∈ c ∩ t} =
      {x : ℝ | (ω', x) ∈ c} ∩ {x : ℝ | (ω', x) ∈ t} := rfl
  rw [heq]
  exact (hcm ω').inter (σ.mem_measurable t ht ω')

private theorem eventProbability_eq_sum_inter (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (σ : Signal Ω) {c : Set (Ω × ℝ)}
    (hc : c ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
    (hcm : ∀ ω : Ω, NullMeasurableSet {x : ℝ | (ω, x) ∈ c} volume) :
    eventProbability Ω μ c = ∑ t ∈ σ.realizations, eventProbability Ω μ (c ∩ t) := by
  simp only [eventProbability]
  simp_rw [sectionProbability_eq_sum_inter Ω σ hc hcm, Finset.mul_sum]
  exact Finset.sum_comm

private theorem signal_ext (Ω : Type*) [Fintype Ω] [Nonempty Ω] {π π' : Signal Ω}
    (h : π.realizations = π'.realizations) : π = π' := by
  cases π; cases π'; cases h; rfl

private theorem mem_join (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π π' : Signal Ω)
    {s t : Set (Ω × ℝ)} (hs : s ∈ π.realizations) (ht : t ∈ π'.realizations)
    (hne : (s ∩ t).Nonempty) : s ∩ t ∈ (Signal.join Ω π π').realizations := by
  simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩, hne⟩

private theorem exists_of_mem_join (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π π' : Signal Ω)
    {u : Set (Ω × ℝ)} (h : u ∈ (Signal.join Ω π π').realizations) :
    ∃ s ∈ π.realizations, ∃ t ∈ π'.realizations, (s ∩ t).Nonempty ∧ u = s ∩ t := by
  simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image] at h
  obtain ⟨⟨⟨s, t⟩, hst, rfl⟩, hne⟩ := h
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
  exact ⟨s, hs, t, ht, hne, rfl⟩

private theorem join_self (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π : Signal Ω) :
    Signal.join Ω π π = π := by
  apply signal_ext Ω
  ext u
  constructor
  · intro hu
    obtain ⟨s, hs, t, ht, hne, rfl⟩ := exists_of_mem_join Ω π π hu
    by_cases hst : s = t
    · rwa [hst, Set.inter_self]
    · obtain ⟨x, hxs, hxt⟩ := hne
      exact absurd hxt (Set.disjoint_left.mp (π.pairwise_disjoint s hs t ht hst) hxs)
  · intro hu
    have hmem := mem_join Ω π π hu hu (by rw [Set.inter_self]; exact π.mem_nonempty u hu)
    rwa [Set.inter_self] at hmem

private theorem join_comm (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π π' : Signal Ω) :
    Signal.join Ω π π' = Signal.join Ω π' π := by
  apply signal_ext Ω
  ext u
  constructor
  · intro hu
    obtain ⟨s, hs, t, ht, hne, rfl⟩ := exists_of_mem_join Ω π π' hu
    rw [Set.inter_comm]
    exact mem_join Ω π' π ht hs (by rwa [Set.inter_comm])
  · intro hu
    obtain ⟨t, ht, s, hs, hne, rfl⟩ := exists_of_mem_join Ω π' π hu
    rw [Set.inter_comm]
    exact mem_join Ω π π' hs ht (by rwa [Set.inter_comm])

private theorem sum_join_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : Type*} [AddCommMonoid M]
    (π π' : Signal Ω) (f : Set (Ω × ℝ) → M) (hzero : f ∅ = 0) :
    ∑ u ∈ (Signal.join Ω π π').realizations, f u =
      ∑ s ∈ π.realizations, ∑ t ∈ π'.realizations, f (s ∩ t) := by
  classical
  have h1 : ∑ s ∈ π.realizations, ∑ t ∈ π'.realizations, f (s ∩ t) =
      ∑ st ∈ π.realizations ×ˢ π'.realizations, f (st.1 ∩ st.2) :=
    (Finset.sum_product _ _ (fun st => f (st.1 ∩ st.2))).symm
  rw [h1]
  have hfilt : ∑ st ∈ π.realizations ×ˢ π'.realizations, f (st.1 ∩ st.2) =
      ∑ st ∈ (π.realizations ×ˢ π'.realizations).filter
        (fun st => (st.1 ∩ st.2).Nonempty),
        f (st.1 ∩ st.2) := by
    refine (Finset.sum_filter_of_ne ?_).symm
    intro st _ hne
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact hne (by rw [hemp, hzero])
  rw [hfilt]
  have hinj : Set.InjOn (fun st : Set (Ω × ℝ) × Set (Ω × ℝ) => st.1 ∩ st.2)
      ↑((π.realizations ×ˢ π'.realizations).filter (fun st => (st.1 ∩ st.2).Nonempty)) := by
    rintro ⟨s₁, t₁⟩ h₁ ⟨s₂, t₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
    obtain ⟨x, hx₁⟩ := h₁.2
    have hx₂ : x ∈ s₂ ∩ t₂ := by
      dsimp only at heq
      rw [← heq]
      exact hx₁
    have hs : s₁ = s₂ := by
      by_contra hne
      exact Set.disjoint_left.mp
        (π.pairwise_disjoint s₁ h₁.1.1 s₂ h₂.1.1 hne) hx₁.1 hx₂.1
    have ht : t₁ = t₂ := by
      by_contra hne
      exact Set.disjoint_left.mp
        (π'.pairwise_disjoint t₁ h₁.1.2 t₂ h₂.1.2 hne) hx₁.2 hx₂.2
    exact Prod.ext hs ht
  have himg : (Signal.join Ω π π').realizations =
      ((π.realizations ×ˢ π'.realizations).filter (fun st => (st.1 ∩ st.2).Nonempty)).image
        (fun st => st.1 ∩ st.2) := by
    ext u
    simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨st, hst, rfl⟩, hne⟩; exact ⟨st, ⟨hst, hne⟩, rfl⟩
    · rintro ⟨st, ⟨hst, hne⟩, rfl⟩; exact ⟨⟨st, hst, rfl⟩, hne⟩
  rw [himg, Finset.sum_image hinj]

private theorem cellValue_empty (Ω : Type*) [Fintype Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) :
    cellValue Ω μ D ∅ = 0 := by
  have hp : ∀ a : Ω → ℝ, payoff Ω μ ∅ a = 0 := fun a => by
    simp [payoff, sectionProbability_empty]
  simp [cellValue, hp, D.2.1.image_const]

private theorem signalValue_le_join (Ω : Type*) [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ)
    (D : DecisionProblem Ω) (π π' : Signal Ω) :
    signalValue Ω μ D π ≤ signalValue Ω μ D (Signal.join Ω π π') := by
  change ∑ s ∈ π.realizations, cellValue Ω μ D s ≤
    ∑ u ∈ (Signal.join Ω π π').realizations, cellValue Ω μ D u
  rw [sum_join_eq π π' (cellValue Ω μ D) (cellValue_empty Ω μ D)]
  exact Finset.sum_le_sum fun s hs =>
    cellValue_le_sum Ω μ D π'.realizations (s ∩ ·) s
      (sectionProbability_eq_sum_inter Ω π' (π.mem_subset s hs) (π.mem_measurable s hs))

-- Section 2: Posterior, experiment, and Part 1 (sufficiency ↔ Blackwell equivalence).

private theorem posterior_nonneg (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω)
    (c : Set (Ω × ℝ)) (ω : Ω) : 0 ≤ posterior Ω μ c ω :=
  div_nonneg (mul_nonneg (hμ ω).le (sectionProbability_nonneg Ω c ω))
    (eventProbability_nonneg Ω hμ c)

private theorem sum_posterior_eq_one (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (c : Set (Ω × ℝ))
    (hpos : 0 < eventProbability Ω μ c) : ∑ ω, posterior Ω μ c ω = 1 := by
  simp only [posterior, div_eq_mul_inv, ← Finset.sum_mul]
  change eventProbability Ω μ c * (eventProbability Ω μ c)⁻¹ = 1
  exact mul_inv_cancel₀ hpos.ne'

private theorem payoff_eq_eventProb_mul (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (c : Set (Ω × ℝ)) (a : Ω → ℝ) :
    payoff Ω μ c a = eventProbability Ω μ c * ∑ ω, posterior Ω μ c ω * a ω := by
  by_cases h0 : eventProbability Ω μ c = 0
  · have hs := (eventProbability_eq_zero_iff Ω hμ c).mp h0
    simp [payoff, h0, hs]
  · simp only [payoff, posterior, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : eventProbability Ω μ c * (μ ω * sectionProbability Ω c ω /
        eventProbability Ω μ c) = μ ω * sectionProbability Ω c ω := by
      field_simp [h0]
    rw [← mul_assoc, this]

private theorem cellValue_eq_eventProb_mul (Ω : Type*) [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 < μ ω) (D : DecisionProblem Ω) (c : Set (Ω × ℝ)) :
    cellValue Ω μ D c =
      eventProbability Ω μ c *
        sSup ((fun a : Ω → ℝ => ∑ ω, posterior Ω μ c ω * a ω) '' D.val) := by
  unfold cellValue
  have hfun : payoff Ω μ c =
      (fun r : ℝ => eventProbability Ω μ c • r) ∘
        (fun a : Ω → ℝ => ∑ ω, posterior Ω μ c ω * a ω) := by
    funext a
    exact payoff_eq_eventProb_mul Ω hμ c a
  rw [hfun, Set.image_comp, Set.image_smul,
    Real.sSup_smul_of_nonneg (eventProbability_nonneg Ω hμ c), smul_eq_mul]

private theorem signalValue_eq_experiment_sum (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (D : DecisionProblem Ω) (π : Signal Ω) :
    signalValue Ω μ D π =
      (experiment Ω μ π).sum (fun p w =>
        w * sSup ((fun a : Ω → ℝ => ∑ ω, p ω * a ω) '' D.val)) := by
  classical
  set φ : (Ω → ℝ) → ℝ :=
    fun p => sSup ((fun a : Ω → ℝ => ∑ ω, p ω * a ω) '' D.val)
  have hadd : ∀ (I : Finset (Set (Ω × ℝ))),
      (∑ s ∈ I, Finsupp.single (posterior Ω μ s) (eventProbability Ω μ s)).sum
        (fun p w => w * φ p) =
        ∑ s ∈ I, eventProbability Ω μ s * φ (posterior Ω μ s) := by
    intro I
    refine Finset.induction_on I (by simp) ?_
    intro s I hs ih
    rw [Finset.sum_insert hs, Finset.sum_insert hs,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
      Finsupp.sum_single_index (by simp), ih]
  rw [experiment, hadd]
  change ∑ s ∈ π.realizations, cellValue Ω μ D s = _
  exact Finset.sum_congr rfl fun s _ => cellValue_eq_eventProb_mul Ω hμ D s

private theorem signalValue_eq_of_blackwellEquivalent (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) {π π' : Signal Ω}
    (h : blackwellEquivalent Ω μ π π') (D : DecisionProblem Ω) :
    signalValue Ω μ D π = signalValue Ω μ D π' := by
  rw [signalValue_eq_experiment_sum Ω hμ D π, signalValue_eq_experiment_sum Ω hμ D π', h]

-- Quadratic test problem: if `π` is sufficient for `π'`, then every positive-probability
-- realization `s ∩ s'` of `π ∨ π'` has the same posterior under `μ` as `s`.
private theorem posterior_join_eq_of_sufficient (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) {π π' : Signal Ω}
    (hsuff : sufficient Ω μ π π')
    {s s' : Set (Ω × ℝ)} (hs : s ∈ π.realizations) (hs' : s' ∈ π'.realizations)
    (hpos : 0 < eventProbability Ω μ (s ∩ s')) :
    posterior Ω μ (s ∩ s') = posterior Ω μ s := by
  classical
  let T : Finset (Ω → ℝ) :=
    π.realizations.image (posterior Ω μ) ∪
      (Signal.join Ω π π').realizations.image (posterior Ω μ)
  let act : (Ω → ℝ) → (Ω → ℝ) := fun q ω => 2 * q ω - ∑ ω', q ω' ^ 2
  have hTne : (act '' (T : Set (Ω → ℝ))).Nonempty := by
    obtain ⟨t, ht⟩ := π.nonempty
    exact ⟨act (posterior Ω μ t), posterior Ω μ t,
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)), rfl⟩
  let D : DecisionProblem Ω :=
    ⟨act '' (T : Set (Ω → ℝ)), hTne, (T.finite_toSet.image act).isCompact⟩
  have hsup_eq : ∀ p : Ω → ℝ, p ∈ T → (∑ ω, p ω = 1) →
      sSup ((fun a : Ω → ℝ => ∑ ω, p ω * a ω) '' D.val) = ∑ ω, p ω ^ 2 := by
    intro p hp hpsum
    have hval : ∀ q : Ω → ℝ, (∑ ω, p ω * act q ω) =
        (∑ ω, p ω ^ 2) - ∑ ω, (p ω - q ω) ^ 2 := by
      intro q
      simp only [act, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpsum, one_mul]
      have hsq : ∑ ω, (p ω - q ω) ^ 2 =
          (∑ ω, p ω ^ 2) - 2 * (∑ ω, p ω * q ω) + ∑ ω, q ω ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun ω _ => by ring
      have h2 : ∑ ω, p ω * (2 * q ω) = 2 * ∑ ω, p ω * q ω := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [h2, hsq]
      ring
    refine le_antisymm ?_ ?_
    · refine csSup_le (D.2.1.image _) ?_
      rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
      dsimp only
      rw [hval q]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun ω _ => sq_nonneg (p ω - q ω)]
    · refine le_csSup (D.2.2.bddAbove_image (by fun_prop)) ⟨act p, ⟨p, hp, rfl⟩, ?_⟩
      change ∑ ω, p ω * act p ω = ∑ ω, p ω ^ 2
      rw [hval p]
      simp
  have hcell_val : ∀ c : Set (Ω × ℝ), posterior Ω μ c ∈ T →
      cellValue Ω μ D c = eventProbability Ω μ c * ∑ ω, posterior Ω μ c ω ^ 2 := by
    intro c hc
    rw [cellValue_eq_eventProb_mul Ω hμ D c]
    rcases (eventProbability_nonneg Ω hμ c).eq_or_lt with h0 | hp
    · simp [← h0]
    · rw [hsup_eq (posterior Ω μ c) hc (sum_posterior_eq_one Ω c hp)]
  have hval_eq : signalValue Ω μ D (Signal.join Ω π π') = signalValue Ω μ D π := hsuff D
  change ∑ u ∈ (Signal.join Ω π π').realizations, cellValue Ω μ D u =
    ∑ r ∈ π.realizations, cellValue Ω μ D r at hval_eq
  rw [sum_join_eq π π' (cellValue Ω μ D) (cellValue_empty Ω μ D)] at hval_eq
  have hsum_sq : ∀ r ∈ π.realizations,
      ∑ t ∈ π'.realizations,
        eventProbability Ω μ (r ∩ t) *
          (∑ ω, (posterior Ω μ (r ∩ t) ω - posterior Ω μ r ω) ^ 2) =
      (∑ t ∈ π'.realizations, cellValue Ω μ D (r ∩ t)) - cellValue Ω μ D r := by
    intro r hr
    have hrm : posterior Ω μ r ∈ T :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr)
    have h1 : ∀ t ∈ π'.realizations,
        eventProbability Ω μ (r ∩ t) *
            (∑ ω, (posterior Ω μ (r ∩ t) ω - posterior Ω μ r ω) ^ 2) =
          cellValue Ω μ D (r ∩ t) -
            2 * ∑ ω, μ ω * sectionProbability Ω (r ∩ t) ω * posterior Ω μ r ω +
            eventProbability Ω μ (r ∩ t) * ∑ ω, posterior Ω μ r ω ^ 2 := by
      intro t ht
      rcases (eventProbability_nonneg Ω hμ (r ∩ t)).eq_or_lt with h0 | hp
      · have hs0 := (eventProbability_eq_zero_iff Ω hμ (r ∩ t)).mp h0.symm
        simp [← h0, hs0, cellValue_eq_eventProb_mul Ω hμ D]
      · have hne : (r ∩ t).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          rintro hemp
          rw [hemp] at hp
          simp [eventProbability, sectionProbability_empty] at hp
        have htm : posterior Ω μ (r ∩ t) ∈ T :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_join Ω π π' hr ht hne))
        rw [hcell_val (r ∩ t) htm]
        have hcross : eventProbability Ω μ (r ∩ t) *
            ∑ ω, posterior Ω μ (r ∩ t) ω * posterior Ω μ r ω =
            ∑ ω, μ ω * sectionProbability Ω (r ∩ t) ω * posterior Ω μ r ω :=
          (payoff_eq_eventProb_mul Ω hμ (r ∩ t) (posterior Ω μ r)).symm
        have hexp : ∑ ω, (posterior Ω μ (r ∩ t) ω - posterior Ω μ r ω) ^ 2 =
            (∑ ω, posterior Ω μ (r ∩ t) ω ^ 2) -
              2 * (∑ ω, posterior Ω μ (r ∩ t) ω * posterior Ω μ r ω) +
              ∑ ω, posterior Ω μ r ω ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; congr 1
          exact Finset.sum_congr rfl fun ω _ => by ring
        rw [hexp]
        linarith
    have hpay_sum : ∑ t ∈ π'.realizations,
          ∑ ω, μ ω * sectionProbability Ω (r ∩ t) ω * posterior Ω μ r ω =
        payoff Ω μ r (posterior Ω μ r) :=
      (payoff_eq_sum Ω μ π'.realizations (r ∩ ·) r
        (sectionProbability_eq_sum_inter Ω π' (π.mem_subset r hr) (π.mem_measurable r hr))
        (posterior Ω μ r)).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul,
      ← eventProbability_eq_sum_inter Ω μ π' (π.mem_subset r hr) (π.mem_measurable r hr),
      hpay_sum, payoff_eq_eventProb_mul Ω hμ r (posterior Ω μ r), hcell_val r hrm]
    have hsq : ∑ ω, posterior Ω μ r ω * posterior Ω μ r ω =
        ∑ ω, posterior Ω μ r ω ^ 2 :=
      Finset.sum_congr rfl fun ω _ => (sq _).symm
    rw [hsq]
    ring
  have hnonneg : ∀ r ∈ π.realizations, ∀ t ∈ π'.realizations,
      0 ≤ eventProbability Ω μ (r ∩ t) *
        ∑ ω, (posterior Ω μ (r ∩ t) ω - posterior Ω μ r ω) ^ 2 :=
    fun r _ t _ => mul_nonneg (eventProbability_nonneg Ω hμ _)
      (Finset.sum_nonneg fun ω _ => sq_nonneg _)
  have htotal : ∑ r ∈ π.realizations, ∑ t ∈ π'.realizations,
      eventProbability Ω μ (r ∩ t) *
        (∑ ω, (posterior Ω μ (r ∩ t) ω - posterior Ω μ r ω) ^ 2) = 0 := by
    rw [Finset.sum_congr rfl hsum_sq, Finset.sum_sub_distrib, hval_eq, sub_self]
  have hs0 := (Finset.sum_eq_zero_iff_of_nonneg
    fun r hr => Finset.sum_nonneg fun t ht => hnonneg r hr t ht).mp htotal s hs
  have ht0 := (Finset.sum_eq_zero_iff_of_nonneg
    fun t ht => hnonneg s hs t ht).mp hs0 s' hs'
  have hsq0 := (mul_eq_zero.mp ht0).resolve_left hpos.ne'
  funext ω
  have hω0 := (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ => sq_nonneg _).mp
    hsq0 ω (Finset.mem_univ ω)
  linarith [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hω0)]

private theorem blackwellEquivalent_of_posterior_eq (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) {π π' : Signal Ω}
    (h : ∀ s ∈ π.realizations, ∀ s' ∈ π'.realizations,
      0 < eventProbability Ω μ (s ∩ s') → posterior Ω μ (s ∩ s') = posterior Ω μ s) :
    blackwellEquivalent Ω μ (Signal.join Ω π π') π := by
  unfold blackwellEquivalent experiment
  rw [sum_join_eq π π'
    (fun u => Finsupp.single (posterior Ω μ u) (eventProbability Ω μ u))
    (by simp [eventProbability, sectionProbability_empty])]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hterm : ∀ s' ∈ π'.realizations,
      Finsupp.single (posterior Ω μ (s ∩ s')) (eventProbability Ω μ (s ∩ s')) =
        Finsupp.single (posterior Ω μ s) (eventProbability Ω μ (s ∩ s')) := by
    intro s' hs'
    rcases (eventProbability_nonneg Ω hμ (s ∩ s')).eq_or_lt with h0 | hp
    · simp [← h0]
    · rw [h s hs s' hs' hp]
  rw [Finset.sum_congr rfl hterm]
  have hlin : ∑ s' ∈ π'.realizations,
        Finsupp.single (posterior Ω μ s) (eventProbability Ω μ (s ∩ s')) =
      Finsupp.single (posterior Ω μ s)
        (∑ s' ∈ π'.realizations, eventProbability Ω μ (s ∩ s')) := by
    refine Finset.induction_on π'.realizations (by simp) ?_
    intro s' I hs' ih
    rw [Finset.sum_insert hs', Finset.sum_insert hs', ih, Finsupp.single_add]
  rw [hlin,
    ← eventProbability_eq_sum_inter Ω μ π' (π.mem_subset s hs) (π.mem_measurable s hs)]

private theorem sufficient_iff_blackwellEquivalent (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (π π' : Signal Ω) :
    sufficient Ω μ π π' ↔ blackwellEquivalent Ω μ (Signal.join Ω π π') π :=
  ⟨fun hsuff => blackwellEquivalent_of_posterior_eq Ω hμ fun _ hs _ hs' hp =>
      posterior_join_eq_of_sufficient Ω hμ hsuff hs hs' hp,
   fun heq D => signalValue_eq_of_blackwellEquivalent Ω hμ heq D⟩

-- Section 3: Part 2 (O ⊆ B̄ ⊆ S ⊆ M ⊆ B) and Part 3 (sandwich & Lehmann's class).

private theorem sectionProbability_prop_of_posterior_eq (Ω : Type*) [Fintype Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) {c d : Set (Ω × ℝ)}
    (h : 0 < eventProbability Ω μ c → posterior Ω μ c = posterior Ω μ d) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ ω, sectionProbability Ω c ω = k * sectionProbability Ω d ω := by
  rcases (eventProbability_nonneg Ω hμ c).eq_or_lt with h0 | hpos
  · exact ⟨0, le_rfl, fun ω => by
      rw [zero_mul, (eventProbability_eq_zero_iff Ω hμ c).mp h0.symm ω]⟩
  · by_cases hd0 : eventProbability Ω μ d = 0
    · exfalso
      have hpd : posterior Ω μ d = 0 := by funext ω; simp [posterior, hd0]
      have hpc := h hpos
      rw [hpd] at hpc
      have hsum := sum_posterior_eq_one Ω c hpos
      rw [hpc] at hsum
      simp at hsum
    · have hdpos : 0 < eventProbability Ω μ d :=
        lt_of_le_of_ne (eventProbability_nonneg Ω hμ d) (Ne.symm hd0)
      refine ⟨eventProbability Ω μ c / eventProbability Ω μ d,
        div_nonneg hpos.le hdpos.le, fun ω => ?_⟩
      have hω := congrFun (h hpos) ω
      simp only [posterior] at hω
      have h1 : μ ω * sectionProbability Ω c ω =
          (eventProbability Ω μ c / eventProbability Ω μ d) *
            (μ ω * sectionProbability Ω d ω) := by
        have := congrArg (· * eventProbability Ω μ c) hω
        field_simp [hpos.ne', hdpos.ne'] at this ⊢
        linarith
      have h2 : μ ω * sectionProbability Ω c ω =
          μ ω * ((eventProbability Ω μ c / eventProbability Ω μ d) *
            sectionProbability Ω d ω) := by
        linarith
      exact mul_left_cancel₀ (hμ ω).ne' h2

private theorem martingale_of_sufficient (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) {π π' : Signal Ω}
    (hsuff : sufficient Ω μ π π') :
    martingaleDominates Ω π π' := by
  intro ν hν _ s' hs' hνs'
  funext ω
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ s ∈ π.realizations,
      eventProbability Ω ν (s ∩ s') / eventProbability Ω ν s' * posterior Ω ν s ω =
        ν ω * sectionProbability Ω (s ∩ s') ω / eventProbability Ω ν s' := by
    intro s hs
    obtain ⟨k, -, hk⟩ := sectionProbability_prop_of_posterior_eq Ω hμ fun hp =>
      posterior_join_eq_of_sufficient Ω hμ hsuff hs hs' hp
    have hE : eventProbability Ω ν (s ∩ s') = k * eventProbability Ω ν s := by
      simp only [eventProbability, hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω' _ => by ring
    by_cases hνs : eventProbability Ω ν s = 0
    · have hs0 := (eventProbability_eq_zero_iff Ω hν s).mp hνs ω
      simp [hE, hνs, hk ω, hs0]
    · simp only [posterior, hE, hk ω]
      field_simp [hνs, hνs'.ne']
  rw [Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum : ∑ s ∈ π.realizations, sectionProbability Ω (s ∩ s') ω =
      sectionProbability Ω s' ω := by
    have := sectionProbability_eq_sum_inter Ω π
      (π'.mem_subset s' hs') (π'.mem_measurable s' hs') ω
    rw [this]
    exact Finset.sum_congr rfl fun s _ => by rw [Set.inter_comm]
  rw [hsum]
  rfl

private theorem blackwell_of_martingale (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hμ_sum : ∑ ω, μ ω = 1)
    {π π' : Signal Ω} (hm : martingaleDominates Ω π π') :
    blackwellDominates Ω μ π π' := by
  intro D _
  change ∑ s' ∈ π'.realizations, cellValue Ω μ D s' ≤
    ∑ s ∈ π.realizations, cellValue Ω μ D s
  have hle : ∀ s' ∈ π'.realizations,
      cellValue Ω μ D s' ≤
        ∑ s ∈ π.realizations,
          (eventProbability Ω μ (s ∩ s') / eventProbability Ω μ s) * cellValue Ω μ D s := by
    intro s' hs'
    rcases (eventProbability_nonneg Ω hμ s').eq_or_lt with h0 | hpos
    · have hnn : ∀ s ∈ π.realizations,
          eventProbability Ω μ (s ∩ s') = 0 := fun s _ =>
        le_antisymm ((eventProbability_mono Ω hμ Set.inter_subset_right
          (π'.mem_subset s' hs')).trans_eq h0.symm) (eventProbability_nonneg Ω hμ _)
      rw [cellValue_eq_eventProb_mul Ω hμ D s', ← h0, zero_mul]
      exact Finset.sum_nonneg fun s _ => by
        rw [hnn s ‹_›, zero_div, zero_mul]
    · obtain ⟨a, ha, hsa⟩ := exists_cellValue_eq Ω μ D s'
      have hpost := hm μ hμ hμ_sum s' hs' hpos
      have hpay : cellValue Ω μ D s' =
          ∑ s ∈ π.realizations,
            eventProbability Ω μ (s ∩ s') * ∑ ω, posterior Ω μ s ω * a ω := by
        rw [hsa, payoff_eq_eventProb_mul Ω hμ s' a]
        have heq : ∑ ω, posterior Ω μ s' ω * a ω =
            ∑ ω, (∑ s ∈ π.realizations,
              eventProbability Ω μ (s ∩ s') / eventProbability Ω μ s' *
                posterior Ω μ s ω) * a ω :=
          Finset.sum_congr rfl fun ω _ => by
            have := congrFun hpost ω
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
            rw [← this]
        rw [heq]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [← mul_assoc]
        refine Finset.sum_congr rfl fun ω _ => ?_
        congr 1
        field_simp [hpos.ne']
      rw [hpay]
      refine Finset.sum_le_sum fun s hs => ?_
      rcases (eventProbability_nonneg Ω hμ s).eq_or_lt with hs0 | hspos
      · have hss0 : eventProbability Ω μ (s ∩ s') = 0 :=
          le_antisymm ((eventProbability_mono Ω hμ Set.inter_subset_left
            (π.mem_subset s hs)).trans_eq hs0.symm) (eventProbability_nonneg Ω hμ _)
        simp [hss0]
      · rw [cellValue_eq_eventProb_mul Ω hμ D s]
        have hsup : ∑ ω, posterior Ω μ s ω * a ω ≤
            sSup ((fun b : Ω → ℝ => ∑ ω, posterior Ω μ s ω * b ω) '' D.val) :=
          le_csSup (D.2.2.bddAbove_image (by fun_prop)) ⟨a, ha, rfl⟩
        have hfac : eventProbability Ω μ (s ∩ s') / eventProbability Ω μ s *
            (eventProbability Ω μ s *
              sSup ((fun b : Ω → ℝ => ∑ ω, posterior Ω μ s ω * b ω) '' D.val)) =
            eventProbability Ω μ (s ∩ s') *
              sSup ((fun b : Ω → ℝ => ∑ ω, posterior Ω μ s ω * b ω) '' D.val) := by
          field_simp [hspos.ne']
        rw [hfac]
        exact mul_le_mul_of_nonneg_left hsup (eventProbability_nonneg Ω hμ _)
  refine (Finset.sum_le_sum hle).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.sum_mul]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← eventProbability_eq_sum_inter Ω μ π' (π.mem_subset s hs) (π.mem_measurable s hs)]
  rcases (eventProbability_nonneg Ω hμ s).eq_or_lt with hs0 | hspos
  · rw [← hs0, zero_mul]
    have hsum0 : ∑ s' ∈ π'.realizations,
        eventProbability Ω μ (s ∩ s') / eventProbability Ω μ s = 0 :=
      Finset.sum_eq_zero fun s' _ => by simp [← hs0]
    simp [cellValue_eq_eventProb_mul Ω hμ D s, ← hs0]
  · rw [mul_inv_cancel₀ hspos.ne', one_mul]

private theorem isDiscriminating_lehmannClass (Ω : Type*) (le : Ω → Ω → Prop)
    (hle : IsLinearOrder Ω le) : IsDiscriminating Ω (lehmannClass Ω le) := by
  classical
  have hle_refl : ∀ x, le x x := fun x => hle.toIsPartialOrder.toIsPreorder.refl x
  have hle_trans : ∀ x y z, le x y → le y z → le x z :=
    fun x y z => hle.toIsPartialOrder.toIsPreorder.trans x y z
  have hle_antisymm : ∀ x y, le x y → le y x → x = y :=
    fun x y => hle.toIsPartialOrder.antisymm x y
  have hle_total : ∀ x y, le x y ∨ le y x := fun x y => hle.total x y
  have hpair : ∀ ω₁ ω₂ : Ω, ω₁ ≠ ω₂ → le ω₁ ω₂ →
      ∃ D ∈ lehmannClass Ω le,
        ¬ ∃ a ∈ D.val,
          IsMaxOn (fun b => b ω₁) D.val a ∧ IsMaxOn (fun b => b ω₂) D.val a := by
    intro ω₁ ω₂ hne h12
    have h21 : ¬ le ω₂ ω₁ := fun h => hne (hle_antisymm ω₁ ω₂ h12 h)
    let a₀ : Ω → ℝ := fun ω => if le ω ω₁ then 1 else 0
    let a₁ : Ω → ℝ := fun ω => if le ω ω₁ then 0 else 1
    have ha01 : a₀ ≠ a₁ := fun h => by
      have := congrFun h ω₁
      simp [a₀, a₁, hle_refl ω₁] at this
    let D : DecisionProblem Ω :=
      ⟨{a₀, a₁}, ⟨a₀, Set.mem_insert _ _⟩, (Set.toFinite _).isCompact⟩
    let r₀ : (Ω → ℝ) → (Ω → ℝ) → Prop := fun x y => WellOrderingRel x y ∨ x = y
    have hwo : IsWellOrder (Ω → ℝ) WellOrderingRel := inferInstance
    have hr0_lin : IsLinearOrder (Ω → ℝ) r₀ :=
      { refl := fun x => Or.inr rfl
        trans := fun x y z hxy hyz => by
          rcases hxy with hxy | rfl
          · rcases hyz with hyz | rfl
            · exact Or.inl (IsTrans.trans x y z hxy hyz)
            · exact Or.inl hxy
          · exact hyz
        antisymm := fun x y hxy hyx => by
          rcases hxy with hxy | rfl
          · rcases hyx with hyx | rfl
            · exact (asymm hxy hyx).elim
            · rfl
          · rfl
        total := fun x y => by
          rcases trichotomous_of WellOrderingRel x y with h | rfl | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inl h) }
    let r : (Ω → ℝ) → (Ω → ℝ) → Prop :=
      if r₀ a₀ a₁ then r₀ else fun x y => r₀ y x
    have hr_lin : IsLinearOrder (Ω → ℝ) r := by
      dsimp only [r]
      split_ifs
      · exact hr0_lin
      · exact
          { refl := hr0_lin.refl
            trans := fun _ _ _ h1 h2 => hr0_lin.trans _ _ _ h2 h1
            antisymm := fun _ _ h1 h2 => hr0_lin.antisymm _ _ h2 h1
            total := fun x y => (hr0_lin.total x y).symm }
    have hr01 : r a₀ a₁ := by
      dsimp only [r]
      split_ifs with h
      · exact h
      · exact (hr0_lin.total a₀ a₁).resolve_left h
    have hr_not10 : ¬ r a₁ a₀ := fun h => ha01 (hr_lin.antisymm a₀ a₁ hr01 h)
    let best : Ω → (Ω → ℝ) := fun ω => if le ω ω₁ then a₀ else a₁
    have hDmem : D ∈ lehmannClass Ω le := by
      refine ⟨r, hr_lin, best, ?_, ?_, ?_, ?_⟩
      · intro ω
        by_cases hω : le ω ω₁
        · refine ⟨by simp [best, hω, D], fun a ha hane => ?_⟩
          rcases ha with rfl | rfl
          · exact (hane (by simp [best, hω])).elim
          · simp [best, hω, a₀, a₁]
        · refine ⟨by simp [best, hω, D], fun a ha hane => ?_⟩
          rcases ha with rfl | rfl
          · simp [best, hω, a₀, a₁]
          · exact (hane (by simp [best, hω])).elim
      · intro ω ω' hωω'
        by_cases h' : le ω' ω₁
        · simp [best, h', hle_trans ω ω' ω₁ hωω' h', hr_lin.refl]
        · by_cases h : le ω ω₁
          · simp [best, h, h', hr01]
          · simp [best, h, h', hr_lin.refl]
      · intro ω a ha a' ha' hba haa'
        rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
        · exact le_rfl
        · by_cases hω : le ω ω₁
          · simp [a₀, a₁, hω]
          · exfalso; simp only [best, hω, ↓reduceIte] at hba; exact hr_not10 hba
        · exfalso; exact hr_not10 haa'
        · exact le_rfl
      · intro ω a ha a' ha' hab ha'a
        rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
        · exact le_rfl
        · exfalso; exact hr_not10 ha'a
        · by_cases hω : le ω ω₁
          · exfalso; simp only [best, hω, ↓reduceIte] at hab; exact hr_not10 hab
          · simp [a₀, a₁, hω]
        · exact le_rfl
    refine ⟨D, hDmem, ?_⟩
    rintro ⟨a, ha, h1, h2⟩
    rcases ha with rfl | rfl
    · have := isMaxOn_iff.mp h2 a₁ (Set.mem_insert_of_mem _ rfl)
      simp only [a₀, a₁, h21, ↓reduceIte] at this
      norm_num at this
    · have := isMaxOn_iff.mp h1 a₀ (Set.mem_insert _ _)
      simp only [a₀, a₁, hle_refl ω₁, ↓reduceIte] at this
      norm_num at this
  intro ω₁ ω₂ hne
  rcases hle_total ω₁ ω₂ with h12 | h21
  · exact hpair ω₁ ω₂ hne h12
  · obtain ⟨D, hD, hnd⟩ := hpair ω₂ ω₁ hne.symm h21
    exact ⟨D, hD, fun ⟨a, ha, h1, h2⟩ => hnd ⟨a, ha, h2, h1⟩⟩

-- Section 4: Belief coarsening, polynomial vanishing lemma, and Part 4.

private theorem sectionProbability_beliefPool (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (π : Signal Ω) (s : Set (Ω × ℝ)) (ω : Ω) :
    sectionProbability Ω (beliefPool Ω μ π s) ω =
      ∑ t ∈ π.realizations.filter (fun t => posterior Ω μ t = posterior Ω μ s),
        sectionProbability Ω t ω := by
  classical
  exact sectionProbability_eq_sum_biUnion Ω _ id
    (fun t ht => π.mem_subset t (Finset.mem_filter.mp ht).1)
    (fun t ht => π.mem_measurable t (Finset.mem_filter.mp ht).1)
    (fun t₁ ht₁ t₂ ht₂ hne =>
      π.pairwise_disjoint t₁ (Finset.mem_filter.mp ht₁).1
        t₂ (Finset.mem_filter.mp ht₂).1 hne) ω

private theorem eventProbability_beliefPool (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ ν : Ω → ℝ) (π : Signal Ω) (s : Set (Ω × ℝ)) :
    eventProbability Ω ν (beliefPool Ω μ π s) =
      ∑ t ∈ π.realizations.filter (fun t => posterior Ω μ t = posterior Ω μ s),
        eventProbability Ω ν t := by
  classical
  simp only [eventProbability]
  simp_rw [sectionProbability_beliefPool Ω μ π s, Finset.mul_sum]
  exact Finset.sum_comm

private theorem eventProbability_beliefPool_inter (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ ν : Ω → ℝ) (π : Signal Ω) (s s' : Set (Ω × ℝ))
    (hs'm : ∀ ω : Ω, NullMeasurableSet {x : ℝ | (ω, x) ∈ s'} volume) :
    eventProbability Ω ν (beliefPool Ω μ π s ∩ s') =
      ∑ t ∈ π.realizations.filter (fun t => posterior Ω μ t = posterior Ω μ s),
        eventProbability Ω ν (t ∩ s') := by
  classical
  have hU : beliefPool Ω μ π s ∩ s' =
      ⋃ t ∈ π.realizations.filter
        (fun t => posterior Ω μ t = posterior Ω μ s), (t ∩ s') := by
    ext x
    simp only [beliefPool, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    tauto
  have hsec : ∀ ω, sectionProbability Ω (beliefPool Ω μ π s ∩ s') ω =
      ∑ t ∈ π.realizations.filter (fun t => posterior Ω μ t = posterior Ω μ s),
        sectionProbability Ω (t ∩ s') ω := by
    intro ω
    rw [hU]
    refine sectionProbability_eq_sum_biUnion Ω _ (fun t => t ∩ s')
      (fun t ht => Set.inter_subset_left.trans (π.mem_subset t (Finset.mem_filter.mp ht).1))
      (fun t ht ω' => ?_)
      (fun t₁ ht₁ t₂ ht₂ hne =>
        (π.pairwise_disjoint t₁ (Finset.mem_filter.mp ht₁).1
          t₂ (Finset.mem_filter.mp ht₂).1 hne).mono
          Set.inter_subset_left Set.inter_subset_left) ω
    have heq : {x : ℝ | (ω', x) ∈ t ∩ s'} =
        {x : ℝ | (ω', x) ∈ t} ∩ {x : ℝ | (ω', x) ∈ s'} := rfl
    rw [heq]
    exact (π.mem_measurable t (Finset.mem_filter.mp ht).1 ω').inter (hs'm ω')
  simp only [eventProbability]
  simp_rw [hsec, Finset.mul_sum]
  exact Finset.sum_comm

private theorem posterior_eq_of_posterior_eq (Ω : Type*) [Fintype Ω]
    {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    {c d : Set (Ω × ℝ)} (h : posterior Ω μ c = posterior Ω μ d) :
    posterior Ω ν c = posterior Ω ν d := by
  rcases (eventProbability_nonneg Ω hμ c).eq_or_lt with hc0 | hcpos
  · have hd0 : eventProbability Ω μ d = 0 := by
      by_contra hdne
      have hdpos : 0 < eventProbability Ω μ d :=
        lt_of_le_of_ne (eventProbability_nonneg Ω hμ d) (Ne.symm hdne)
      have hpc : posterior Ω μ c = 0 := by funext ω; simp [posterior, hc0.symm]
      rw [hpc] at h
      have hsum := sum_posterior_eq_one Ω d hdpos
      rw [← h] at hsum
      simp at hsum
    have hsc := (eventProbability_eq_zero_iff Ω hμ c).mp hc0.symm
    have hsd := (eventProbability_eq_zero_iff Ω hμ d).mp hd0
    have hνc : eventProbability Ω ν c = 0 := (eventProbability_eq_zero_iff Ω hν c).mpr hsc
    have hνd : eventProbability Ω ν d = 0 := (eventProbability_eq_zero_iff Ω hν d).mpr hsd
    funext ω; simp [posterior, hνc, hνd]
  · obtain ⟨k, hk, hsec⟩ := sectionProbability_prop_of_posterior_eq Ω hμ (fun _ => h)
    have hkpos : 0 < k := by
      rcases hk.eq_or_lt with rfl | hkp
      · exfalso
        have : eventProbability Ω μ c = 0 :=
          (eventProbability_eq_zero_iff Ω hμ c).mpr fun ω => by simp [hsec ω]
        exact hcpos.ne' this
      · exact hkp
    have hE : eventProbability Ω ν c = k * eventProbability Ω ν d := by
      simp only [eventProbability, hsec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    funext ω
    simp only [posterior, hsec ω, hE]
    by_cases hνd : eventProbability Ω ν d = 0
    · simp [hνd]
    · field_simp [hkpos.ne', hνd]

private theorem posterior_beliefPool_eq (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (π : Signal Ω) {s : Set (Ω × ℝ)} (hs : s ∈ π.realizations) :
    posterior Ω ν (beliefPool Ω μ π s) = posterior Ω ν s := by
  classical
  have hpool : ∀ t ∈ π.realizations.filter (fun t => posterior Ω μ t = posterior Ω μ s),
      ∀ ω, ν ω * sectionProbability Ω t ω =
        eventProbability Ω ν t * posterior Ω ν s ω := by
    intro t ht ω
    have hpt : posterior Ω ν t = posterior Ω ν s :=
      posterior_eq_of_posterior_eq Ω hμ hν (Finset.mem_filter.mp ht).2
    by_cases hνt : eventProbability Ω ν t = 0
    · have ht0 := (eventProbability_eq_zero_iff Ω hν t).mp hνt ω
      simp [hνt, ht0]
    · have hω := congrFun hpt ω
      simp only [posterior] at hω
      have := congrArg (· * eventProbability Ω ν t) hω
      field_simp [hνt] at this
      simp only [posterior]
      rw [this]
      ring
  rcases (eventProbability_nonneg Ω hν (beliefPool Ω μ π s)).eq_or_lt with hP0 | hPpos
  · have hmem : s ∈ π.realizations.filter (fun t => posterior Ω μ t = posterior Ω μ s) :=
      Finset.mem_filter.mpr ⟨hs, rfl⟩
    have hs0 : eventProbability Ω ν s = 0 := by
      have heq := eventProbability_beliefPool Ω μ ν π s
      rw [← hP0] at heq
      exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => eventProbability_nonneg Ω hν t).mp
        heq.symm s hmem
    funext ω; simp [posterior, ← hP0, hs0]
  · funext ω
    change ν ω * sectionProbability Ω (beliefPool Ω μ π s) ω /
        eventProbability Ω ν (beliefPool Ω μ π s) = posterior Ω ν s ω
    rw [sectionProbability_beliefPool Ω μ π s ω, Finset.mul_sum,
      Finset.sum_congr rfl fun t ht => hpool t ht ω, ← Finset.sum_mul,
      ← eventProbability_beliefPool Ω μ ν π s, mul_div_cancel_left₀ _ hPpos.ne']

private theorem martingale_sum_eq_coarsening (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ ν : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (hν : ∀ ω, 0 < ν ω)
    (π π' : Signal Ω) {s' : Set (Ω × ℝ)} (hs' : s' ∈ π'.realizations) :
    ∑ s ∈ π.realizations,
        (eventProbability Ω ν (s ∩ s') / eventProbability Ω ν s') • posterior Ω ν s =
      ∑ P ∈ (Signal.beliefCoarsening Ω μ π).realizations,
        (eventProbability Ω ν (P ∩ s') / eventProbability Ω ν s') • posterior Ω ν P := by
  classical
  have hreal : (Signal.beliefCoarsening Ω μ π).realizations =
      π.realizations.image (beliefPool Ω μ π) := rfl
  rw [hreal]
  let postSet := π.realizations.image (posterior Ω μ)
  have hLHS : ∑ s ∈ π.realizations,
        (eventProbability Ω ν (s ∩ s') / eventProbability Ω ν s') • posterior Ω ν s =
      ∑ p ∈ postSet, ∑ t ∈ π.realizations.filter (fun t => posterior Ω μ t = p),
        (eventProbability Ω ν (t ∩ s') / eventProbability Ω ν s') • posterior Ω ν t :=
    (Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem _ hs) _).symm
  rw [hLHS]
  have himg : π.realizations.image (beliefPool Ω μ π) =
      postSet.image (fun p =>
        ⋃ t ∈ π.realizations.filter (fun t => posterior Ω μ t = p), t) := by
    ext P
    simp only [postSet, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨posterior Ω μ s, ⟨s, hs, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, rfl⟩
  rw [himg]
  have hinj : Set.InjOn
      (fun p : Ω → ℝ => ⋃ t ∈ π.realizations.filter (fun t => posterior Ω μ t = p), t)
      ↑postSet := by
    rintro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨x, hx₁⟩ := π.mem_nonempty s₁ hs₁
    have hxP1 : x ∈ beliefPool Ω μ π s₁ :=
      Set.mem_iUnion₂.mpr ⟨s₁, Finset.mem_filter.mpr ⟨hs₁, rfl⟩, hx₁⟩
    have hxP2 : x ∈ ⋃ t ∈ π.realizations.filter (fun t => posterior Ω μ t = p₂), t := by
      dsimp only at heq
      have : x ∈ ⋃ t ∈ π.realizations.filter
          (fun t => posterior Ω μ t = posterior Ω μ s₁), t :=
        hxP1
      rw [heq] at this
      exact this
    obtain ⟨t₂, ht₂, hxt₂⟩ := Set.mem_iUnion₂.mp hxP2
    obtain ⟨ht₂m, ht₂p⟩ := Finset.mem_filter.mp ht₂
    have heqt : s₁ = t₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (π.pairwise_disjoint s₁ hs₁ t₂ ht₂m hne) hx₁ hxt₂
    rw [heqt, ht₂p]
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
  have hpool_post : ∀ t ∈ π.realizations.filter
      (fun t => posterior Ω μ t = posterior Ω μ s),
      posterior Ω ν t = posterior Ω ν (beliefPool Ω μ π s) := by
    intro t ht
    rw [posterior_beliefPool_eq Ω hμ hν π hs]
    exact posterior_eq_of_posterior_eq Ω hμ hν (Finset.mem_filter.mp ht).2
  change ∑ t ∈ π.realizations.filter (fun t => posterior Ω μ t = posterior Ω μ s),
        (eventProbability Ω ν (t ∩ s') / eventProbability Ω ν s') • posterior Ω ν t =
      (eventProbability Ω ν (beliefPool Ω μ π s ∩ s') / eventProbability Ω ν s') •
        posterior Ω ν (beliefPool Ω μ π s)
  rw [Finset.sum_congr rfl fun t ht => by rw [hpool_post t ht], ← Finset.sum_smul]
  congr 1
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← eventProbability_beliefPool_inter Ω μ ν π s s' (π'.mem_measurable s' hs')]

-- A multivariate polynomial over `ℝ` that vanishes on the positive orthant is identically zero.
private theorem mvPoly_eq_zero_of_eval_pos_fin :
    ∀ {n : ℕ} (f : MvPolynomial (Fin n) ℝ),
      (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → MvPolynomial.eval x f = 0) → f = 0
  | 0, f, hf => by
    have h0 := hf Fin.elim0 (fun i => Fin.elim0 i)
    ext m
    have hm : m = 0 := Subsingleton.elim m 0
    subst hm
    have hev : MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ) f = f.coeff 0 := by
      rw [MvPolynomial.eval_eq']
      by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ f.support
      · rw [Finset.sum_eq_single 0 (fun b _ hb => (hb (Subsingleton.elim b 0)).elim)
          (fun h => absurd hmem h)]
        simp
      · have hcz : f.coeff 0 = 0 := by
          by_contra hc
          exact hmem (MvPolynomial.mem_support_iff.mpr hc)
        rw [hcz]
        exact Finset.sum_eq_zero fun b hb => by
          have hb0 : b = 0 := Subsingleton.elim b 0
          subst hb0
          exact absurd hb hmem
    rw [hev] at h0
    simpa [AddMonoidAlgebra.coeff_zero] using h0
  | n + 1, f, hf => by
    let g : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n f
    have hg : g = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change g.coeff k = 0
      apply mvPoly_eq_zero_of_eval_pos_fin
      intro x hx
      let p : Polynomial ℝ := g.map (MvPolynomial.eval x)
      have hp : p = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono (s := Set.Ioi (0 : ℝ)) (fun t ht => ?_) (Set.Ioi_infinite 0)
        change p.eval t = 0
        have : p.eval t = MvPolynomial.eval (Fin.cons t x) f := by
          simp [p, g, Polynomial.eval_map, MvPolynomial.eval_eq_eval_mv_eval']
        rw [this]
        exact hf (Fin.cons t x) (fun i => Fin.cases ht hx i)
      have := congrArg (fun q : Polynomial ℝ => q.coeff k) hp
      simpa [p, Polynomial.coeff_map] using this
    exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [g] using hg)

set_option linter.unusedFintypeInType false in
private theorem mvPoly_eq_zero_of_eval_pos {Ω : Type*} [Fintype Ω] (f : MvPolynomial Ω ℝ)
    (hf : ∀ x : Ω → ℝ, (∀ ω, 0 < x ω) → MvPolynomial.eval x f = 0) : f = 0 := by
  let e : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let f' : MvPolynomial (Fin (Fintype.card Ω)) ℝ := MvPolynomial.rename e f
  have hf' : f' = 0 := mvPoly_eq_zero_of_eval_pos_fin f' fun x hx => by
    rw [MvPolynomial.eval_rename]
    exact hf (x ∘ e) fun ω => hx (e ω)
  have := congrArg (MvPolynomial.rename e.symm) hf'
  simpa [f', MvPolynomial.rename_rename] using this

-- Over `ℝ`, a vector `v` orthogonal to
-- `{r | r ⬝ᵥ q₀ = 0 ∧ ∀ q ∈ S, r ⬝ᵥ q ≠ 0}` is a scalar
-- multiple of `q₀`, provided `q₀` is not a scalar multiple of any `q ∈ S`.
private theorem exists_mul_of_dot_eq_zero_avoiding {Ω : Type*} [Fintype Ω]
    {q₀ v : Ω → ℝ} (hq₀_sum : ∑ ω, q₀ ω = 1)
    {S : Finset (Ω → ℝ)} (hS_sum : ∀ q ∈ S, ∑ ω, q ω = 1)
    (hS_ne : ∀ q ∈ S, q ≠ q₀)
    (horth : ∀ r : Ω → ℝ, r ⬝ᵥ q₀ = 0 → (∀ q ∈ S, r ⬝ᵥ q ≠ 0) →
      r ⬝ᵥ v = 0) :
    ∃ c : ℝ, v = c • q₀ := by
  classical
  have hnot_prop : ∀ q ∈ S, ∃ u : Ω → ℝ, u ⬝ᵥ q₀ = 0 ∧ u ⬝ᵥ q ≠ 0 := by
    intro q hq
    by_contra hall
    push Not at hall
    obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, q₀ ω₀ ≠ 0 := by
      by_contra h0; push Not at h0
      simp [h0] at hq₀_sum
    have hq_eq : ∀ ω, q ω = (q ω₀ / q₀ ω₀) * q₀ ω := by
      intro ω
      let u : Ω → ℝ := q₀ ω₀ • Pi.single ω 1 - q₀ ω • Pi.single ω₀ 1
      have hu0 : u ⬝ᵥ q₀ = 0 := by
        simp [u, sub_dotProduct, smul_dotProduct]
        ring
      have huq := hall u hu0
      simp [u, sub_dotProduct, smul_dotProduct] at huq
      field_simp [hω₀]
      linarith
    have hsum_eq : ∑ ω, q ω = (q ω₀ / q₀ ω₀) * ∑ ω, q₀ ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => hq_eq ω
    rw [hS_sum q hq, hq₀_sum, mul_one] at hsum_eq
    have hq_eq_q0 : q = q₀ := funext fun ω => by rw [hq_eq ω, ← hsum_eq, one_mul]
    exact hS_ne q hq hq_eq_q0
  have hex_avoid : ∀ T : Finset (Ω → ℝ), (∀ q ∈ T, q ∈ S) →
      ∃ r : Ω → ℝ, r ⬝ᵥ q₀ = 0 ∧ ∀ q ∈ T, r ⬝ᵥ q ≠ 0 := by
    intro T
    refine Finset.induction_on T (fun _ => ⟨0, by simp, by simp⟩) ?_
    intro q T hqT ih hsub
    obtain ⟨r, hr0, hrT⟩ := ih fun q' hq' => hsub q' (Finset.mem_insert_of_mem hq')
    obtain ⟨u, hu0, huq⟩ := hnot_prop q (hsub q (Finset.mem_insert_self q T))
    let bad : Finset ℝ :=
      insert (-(r ⬝ᵥ q) / (u ⬝ᵥ q)) (T.image fun q' => -(r ⬝ᵥ q') / (u ⬝ᵥ q'))
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨r + t • u,
      by rw [add_dotProduct, smul_dotProduct, hr0, hu0, smul_zero, add_zero], ?_⟩
    intro q' hq'
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rcases Finset.mem_insert.mp hq' with rfl | hq'T
    · intro h0
      have ht_eq : t = -(r ⬝ᵥ q') / (u ⬝ᵥ q') := by
        field_simp [huq]; linarith
      exact ht (Finset.mem_insert.mpr (Or.inl ht_eq))
    · intro h0
      by_cases huq' : u ⬝ᵥ q' = 0
      · rw [huq', mul_zero, add_zero] at h0
        exact hrT q' hq'T h0
      · have ht_eq : t = -(r ⬝ᵥ q') / (u ⬝ᵥ q') := by
          field_simp [huq']; linarith
        exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q', hq'T, ht_eq.symm⟩))
  obtain ⟨r₁, hr₁0, hr₁S⟩ := hex_avoid S fun _ h => h
  have horth_all : ∀ r : Ω → ℝ, r ⬝ᵥ q₀ = 0 → r ⬝ᵥ v = 0 := by
    intro r hr0
    let bad : Finset ℝ := S.image fun q => -(r ⬝ᵥ q) / (r₁ ⬝ᵥ q)
    obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset bad
    obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ bad)
    have hneq : ∀ t, t ∉ bad → (r + t • r₁) ⬝ᵥ v = 0 := fun t ht =>
      horth (r + t • r₁)
        (by rw [add_dotProduct, smul_dotProduct, hr0, hr₁0, smul_zero, add_zero])
        fun q hq h0 => by
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h0
          have ht_eq : t = -(r ⬝ᵥ q) / (r₁ ⬝ᵥ q) := by
            field_simp [hr₁S q hq]; linarith
          exact ht (Finset.mem_image.mpr ⟨q, hq, ht_eq.symm⟩)
    have h1 := hneq t₁ ht₁
    have h2 := hneq t₂ (fun h => ht₂ (Finset.mem_insert_of_mem h))
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 h2
    have hne : t₁ - t₂ ≠ 0 :=
      sub_ne_zero.mpr fun h => ht₂ (Finset.mem_insert.mpr (Or.inl h.symm))
    have hrv1 : r₁ ⬝ᵥ v = 0 := mul_left_cancel₀ hne (by linarith)
    rw [hrv1, mul_zero, add_zero] at h1
    exact h1
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, q₀ ω₀ ≠ 0 := by
    by_contra h0; push Not at h0
    simp [h0] at hq₀_sum
  refine ⟨v ω₀ / q₀ ω₀, funext fun ω => ?_⟩
  let u : Ω → ℝ := q₀ ω₀ • Pi.single ω 1 - q₀ ω • Pi.single ω₀ 1
  have hu0 : u ⬝ᵥ q₀ = 0 := by
    simp [u, sub_dotProduct, smul_dotProduct]
    ring
  have huv := horth_all u hu0
  simp [u, sub_dotProduct, smul_dotProduct] at huv
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hω₀]
  linarith

-- Key lemma for Part 4 (→): if `C(π)` martingale dominates `π'`, then every
-- positive-probability
-- realization `P ∩ s'` of `C(π) ∨ π'` has the same posterior under `μ` as `P`.
private theorem posterior_coarsening_join_eq_of_martingale (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) {π π' : Signal Ω}
    (hm : martingaleDominates Ω (Signal.beliefCoarsening Ω μ π) π')
    {P s' : Set (Ω × ℝ)} (hP : P ∈ (Signal.beliefCoarsening Ω μ π).realizations)
    (hs' : s' ∈ π'.realizations) (hpos : 0 < eventProbability Ω μ (P ∩ s')) :
    posterior Ω μ (P ∩ s') = posterior Ω μ P := by
  classical
  let Cπ := Signal.beliefCoarsening Ω μ π
  let posP : Finset (Set (Ω × ℝ)) :=
    Cπ.realizations.filter fun Q => 0 < eventProbability Ω μ Q
  have hPpos : 0 < eventProbability Ω μ P :=
    hpos.trans_le (eventProbability_mono Ω hμ Set.inter_subset_left (Cπ.mem_subset P hP))
  have hPmem : P ∈ posP := Finset.mem_filter.mpr ⟨hP, hPpos⟩
  have hdist : ∀ Q₁ ∈ posP, ∀ Q₂ ∈ posP, Q₁ ≠ Q₂ →
      posterior Ω μ Q₁ ≠ posterior Ω μ Q₂ := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne hpeq
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hQ₁).1
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hQ₂).1
    rw [posterior_beliefPool_eq Ω hμ hμ π hs₁,
      posterior_beliefPool_eq Ω hμ hμ π hs₂] at hpeq
    apply hne
    ext x
    simp [beliefPool, hpeq]
  have hpos_sum : ∀ Q ∈ posP, ∑ ω, posterior Ω μ Q ω = 1 :=
    fun Q hQ => sum_posterior_eq_one Ω Q (Finset.mem_filter.mp hQ).2
  let lin : (Ω → ℝ) → MvPolynomial Ω ℝ :=
    fun v => ∑ ω, MvPolynomial.C (v ω) * MvPolynomial.X ω
  have heval_lin : ∀ (r v : Ω → ℝ), MvPolynomial.eval r (lin v) = r ⬝ᵥ v := by
    intro r v
    simp [lin, dotProduct, mul_comm]
  let vP : Set (Ω × ℝ) → Ω → ℝ := fun Q ω => μ ω * sectionProbability Ω (Q ∩ s') ω
  let w : Ω → ℝ := fun ω => μ ω * sectionProbability Ω s' ω
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, posterior Ω μ P ω₀ ≠ 0 := by
    by_contra h0; push Not at h0
    have := hpos_sum P hPmem
    simp [h0] at this
  have hvec : ∃ c : ℝ, vP P = c • posterior Ω μ P := by
    let poly0 : MvPolynomial Ω ℝ :=
      (∑ Q ∈ posP, lin (vP Q) *
        (∏ R ∈ posP.erase Q, lin (posterior Ω μ R)) *
        MvPolynomial.C (posterior Ω μ Q ω₀)) -
      MvPolynomial.C (w ω₀) * (∏ R ∈ posP, lin (posterior Ω μ R))
    have hpoly0 : poly0 = 0 := mvPoly_eq_zero_of_eval_pos poly0 fun r hr => by
      let S : ℝ := ∑ ω', r ω' * μ ω'
      have hSpos : 0 < S :=
        Finset.sum_pos (fun ω' _ => mul_pos (hr ω') (hμ ω')) Finset.univ_nonempty
      let ν : Ω → ℝ := fun ω' => r ω' * μ ω' / S
      have hνpos : ∀ ω', 0 < ν ω' := fun ω' => div_pos (mul_pos (hr ω') (hμ ω')) hSpos
      have hνsum : ∑ ω', ν ω' = 1 := by
        simp only [ν, div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hSpos.ne'
      have hνs'pos : 0 < eventProbability Ω ν s' := by
        have hμs' : 0 < eventProbability Ω μ s' :=
          hpos.trans_le (eventProbability_mono Ω hμ Set.inter_subset_right
            (π'.mem_subset s' hs'))
        obtain ⟨ω₁, -, hω₁⟩ := Finset.exists_lt_of_sum_lt (show ∑ _ω : Ω, (0 : ℝ) <
            ∑ ω, μ ω * sectionProbability Ω s' ω by simpa [eventProbability] using hμs')
        exact lt_of_lt_of_le (mul_pos (hνpos ω₁) (pos_of_mul_pos_right hω₁ (hμ ω₁).le))
          (Finset.single_le_sum (fun ω' _ => mul_nonneg (hνpos ω').le
            (sectionProbability_nonneg Ω s' ω')) (Finset.mem_univ ω₁))
      have hm_ω := congrFun (hm ν hνpos hνsum s' hs' hνs'pos) ω₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm_ω
      have hmul_s' : ∑ Q ∈ Cπ.realizations,
            eventProbability Ω ν (Q ∩ s') * posterior Ω ν Q ω₀ =
          ν ω₀ * sectionProbability Ω s' ω₀ := by
        have := congrArg (· * eventProbability Ω ν s') hm_ω
        rw [Finset.sum_mul] at this
        simp only [posterior] at this
        have h1 : ∀ Q ∈ Cπ.realizations,
            eventProbability Ω ν (Q ∩ s') / eventProbability Ω ν s' *
              (ν ω₀ * sectionProbability Ω Q ω₀ / eventProbability Ω ν Q) *
              eventProbability Ω ν s' =
            eventProbability Ω ν (Q ∩ s') *
              (ν ω₀ * sectionProbability Ω Q ω₀ / eventProbability Ω ν Q) := fun Q _ => by
          field_simp [hνs'pos.ne']
        rw [Finset.sum_congr rfl h1] at this
        have h2 : ν ω₀ * sectionProbability Ω s' ω₀ / eventProbability Ω ν s' *
            eventProbability Ω ν s' = ν ω₀ * sectionProbability Ω s' ω₀ := by
          field_simp [hνs'pos.ne']
        rw [h2] at this
        exact this
      have hfilt_eq : ∑ Q ∈ Cπ.realizations,
            eventProbability Ω ν (Q ∩ s') * posterior Ω ν Q ω₀ =
          ∑ Q ∈ posP, eventProbability Ω ν (Q ∩ s') * posterior Ω ν Q ω₀ := by
        refine (Finset.sum_filter_of_ne ?_).symm
        intro Q hQ hne
        by_contra hnot
        have hQ0 : eventProbability Ω μ Q = 0 :=
          le_antisymm (not_lt.mp hnot) (eventProbability_nonneg Ω hμ Q)
        have hsec0 := (eventProbability_eq_zero_iff Ω hμ Q).mp hQ0
        have hQs'0 : eventProbability Ω ν (Q ∩ s') = 0 :=
          (eventProbability_eq_zero_iff Ω hνpos (Q ∩ s')).mpr fun ω' =>
            le_antisymm ((sectionProbability_mono Ω (c := Q ∩ s') (d := Q) (fun _ hx => hx.1)
              (Cπ.mem_subset Q hQ)).trans_eq (hsec0 ω'))
              (sectionProbability_nonneg Ω _ _)
        exact hne (by simp [hQs'0])
      rw [hfilt_eq] at hmul_s'
      have hterm_Q : ∀ Q ∈ posP,
          eventProbability Ω ν (Q ∩ s') * posterior Ω ν Q ω₀ =
            (r ω₀ / S) *
              ((r ⬝ᵥ vP Q) / (r ⬝ᵥ posterior Ω μ Q) * posterior Ω μ Q ω₀) := by
        intro Q hQ
        have hQpos : 0 < eventProbability Ω μ Q := (Finset.mem_filter.mp hQ).2
        have hEQ : eventProbability Ω ν Q =
            eventProbability Ω μ Q * (r ⬝ᵥ posterior Ω μ Q) / S := by
          simp only [eventProbability, ν, dotProduct, posterior, Finset.mul_sum]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ω' _ => by
            have h1 : eventProbability Ω μ Q ≠ 0 := hQpos.ne'
            have h2 : S ≠ 0 := hSpos.ne'
            have h3 : ∑ x, μ x * sectionProbability Ω Q x ≠ 0 := h1
            field_simp [h1, h2, h3]
        have hEQs' : eventProbability Ω ν (Q ∩ s') = (r ⬝ᵥ vP Q) / S := by
          simp only [eventProbability, ν, dotProduct, vP]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ω' _ => by ring
        have hden_pos : 0 < r ⬝ᵥ posterior Ω μ Q := by
          obtain ⟨ω₁, -, hω₁⟩ :=
            Finset.exists_lt_of_sum_lt (show ∑ _ω : Ω, (0 : ℝ) <
              ∑ ω', μ ω' * sectionProbability Ω Q ω' by simpa [eventProbability] using hQpos)
          exact lt_of_lt_of_le (mul_pos (hr ω₁) (div_pos hω₁ hQpos))
            (Finset.single_le_sum (fun ω' _ => mul_nonneg (hr ω').le
              (posterior_nonneg Ω hμ Q ω')) (Finset.mem_univ ω₁))
        simp only [posterior, hEQ, hEQs', ν]
        field_simp [hQpos.ne', hSpos.ne', hden_pos.ne']
      rw [Finset.sum_congr rfl hterm_Q, ← Finset.mul_sum] at hmul_s'
      have hratio : ∑ Q ∈ posP,
            (r ⬝ᵥ vP Q) / (r ⬝ᵥ posterior Ω μ Q) * posterior Ω μ Q ω₀ = w ω₀ := by
        have hrhs : ν ω₀ * sectionProbability Ω s' ω₀ = (r ω₀ / S) * w ω₀ := by
          simp only [ν, w]; ring
        rw [hrhs] at hmul_s'
        exact mul_left_cancel₀ (div_pos (hr ω₀) hSpos).ne' hmul_s'
      have hprod_ne : ∀ Q ∈ posP, r ⬝ᵥ posterior Ω μ Q ≠ 0 := fun Q hQ => by
        have hQpos : 0 < eventProbability Ω μ Q := (Finset.mem_filter.mp hQ).2
        obtain ⟨ω₁, -, hω₁⟩ := Finset.exists_lt_of_sum_lt (show ∑ _ω : Ω, (0 : ℝ) <
            ∑ ω', μ ω' * sectionProbability Ω Q ω' by simpa [eventProbability] using hQpos)
        exact (lt_of_lt_of_le (mul_pos (hr ω₁) (div_pos hω₁ hQpos))
          (Finset.single_le_sum (fun ω' _ => mul_nonneg (hr ω').le
            (posterior_nonneg Ω hμ Q ω')) (Finset.mem_univ ω₁))).ne'
      have hcleared := congrArg (· * ∏ R ∈ posP, (r ⬝ᵥ posterior Ω μ R)) hratio
      rw [Finset.sum_mul] at hcleared
      have hcancel : ∀ Q ∈ posP,
          (r ⬝ᵥ vP Q) / (r ⬝ᵥ posterior Ω μ Q) * posterior Ω μ Q ω₀ *
              (∏ R ∈ posP, (r ⬝ᵥ posterior Ω μ R)) =
            (r ⬝ᵥ vP Q) * (∏ R ∈ posP.erase Q, (r ⬝ᵥ posterior Ω μ R)) *
              posterior Ω μ Q ω₀ := fun Q hQ => by
        rw [← Finset.mul_prod_erase posP _ hQ]
        field_simp [hprod_ne Q hQ]
      rw [Finset.sum_congr rfl hcancel] at hcleared
      simp only [poly0, map_sub, map_sum, map_mul, map_prod, MvPolynomial.eval_C, heval_lin]
      linarith
    exact exists_mul_of_dot_eq_zero_avoiding (q₀ := posterior Ω μ P) (v := vP P)
      (hpos_sum P hPmem)
      (S := (posP.erase P).image (posterior Ω μ))
      (fun q hq => by
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
        exact hpos_sum Q (Finset.mem_of_mem_erase hQ))
      (fun q hq => by
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hq
        exact hdist Q (Finset.mem_of_mem_erase hQ) P hPmem (Finset.ne_of_mem_erase hQ))
      (fun r hrP hrS => by
        have hev := congrArg (MvPolynomial.eval r) hpoly0
        simp only [poly0, map_sub, map_sum, map_mul, map_prod, MvPolynomial.eval_C,
          heval_lin] at hev
        rw [Finset.prod_eq_zero hPmem hrP, mul_zero, sub_zero] at hev
        have hsum_single : ∑ Q ∈ posP,
              (r ⬝ᵥ vP Q) * (∏ R ∈ posP.erase Q, (r ⬝ᵥ posterior Ω μ R)) *
                posterior Ω μ Q ω₀ =
            (r ⬝ᵥ vP P) * (∏ R ∈ posP.erase P, (r ⬝ᵥ posterior Ω μ R)) *
              posterior Ω μ P ω₀ :=
          Finset.sum_eq_single P (fun Q hQ hQP => by
            have hmem : P ∈ posP.erase Q := Finset.mem_erase.mpr ⟨hQP.symm, hPmem⟩
            rw [Finset.prod_eq_zero hmem hrP, mul_zero, zero_mul]) (fun h => absurd hPmem h)
        rw [hsum_single] at hev
        have hprod_ne : ∏ R ∈ posP.erase P, (r ⬝ᵥ posterior Ω μ R) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun Q hQ =>
            hrS (posterior Ω μ Q) (Finset.mem_image_of_mem _ hQ)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_right hω₀)).resolve_right hprod_ne)
  obtain ⟨c, hc⟩ := hvec
  have hc_eq : c = eventProbability Ω μ (P ∩ s') := by
    have hsum : ∑ ω, vP P ω = c * ∑ ω, posterior Ω μ P ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by simpa [Pi.smul_apply] using congrFun hc ω
    rw [hpos_sum P hPmem, mul_one] at hsum
    exact hsum.symm
  funext ω
  simp only [posterior]
  have hω : vP P ω = c * posterior Ω μ P ω := congrFun hc ω
  change vP P ω / eventProbability Ω μ (P ∩ s') = posterior Ω μ P ω
  rw [hω, hc_eq, mul_div_cancel_left₀ _ hpos.ne']

-- Section 5: Main theorem.

/-- **Strengthened sufficiency, martingale and Lehmann comparisons coincide.** On a nonempty
finite state space, fix a full-support prior `μ`, with `μ ω > 0` and `∑ ω, μ ω = 1`, and use
the signal model of `Domains.Economics.SignalStrengthening`: a signal partitions `Ω × [0, 1]` into
finitely many realizations, `Pr(s | ω)` is the Lebesgue measure of the section of a realization `s`
at `ω` and `Pr(s) = ∑ ω, μ ω * Pr(s | ω)`; a decision problem is a nonempty compact set of
payoff vectors; `B` is value dominance in every decision problem and `V_𝒟` value dominance in
every problem of a class `𝒟`; `O` is reveal-or-refine; and `P̄` is the strengthening of a
relation `P`.

For a prior `ν`, the posterior after `s` is `ν ω * Pr(s | ω) / Pr(s)`, which is `0` when
`Pr(s) = 0`. The experiment of a signal is the distribution of its posterior under `μ`, and two
signals are Blackwell equivalent, `π ∼ π'`, when their experiments are equal. The signal `π` is
sufficient for `π'`, written `π S π'`, when `π ∨ π'` has the value of `π` in every decision
problem. It martingale dominates `π'`, written `π M π'`, when for every prior `ν` with
`ν ω > 0` and `∑ ω, ν ω = 1`, and every realization `s'` of `π'` with `Pr(s') > 0`, the sum
over the realizations `s` of `π` of `Pr(s ∩ s') / Pr(s')` times the posterior after `s` is the
posterior after `s'`, with probabilities and posteriors taken under `ν`. The belief coarsening
`C(π)` replaces each realization of `π` by the union of the realizations of `π` with the same
posterior under `μ`, so that the realizations of probability zero form one realization. For a
linear order on `Ω`, Lehmann's class consists of the decision problems that, for some linear
order on their payoff vectors, have a unique optimal action in each state, nondecreasing in the
state, such that moving an action farther from the optimal action of a state, on either side,
never raises its payoff in that state. Then:

1. `π S π'` if and only if `π ∨ π' ∼ π`;
2. `O ⊆ B̄ ⊆ S ⊆ M ⊆ B`;
3. if `P` is a relation on signals with `O ⊆ P ⊆ V_𝒟` for some discriminating class `𝒟`,
   then `P̄ = O`; in particular `S̄ = M̄ = B̄ = O`, and, for each linear order on `Ω`,
   Lehmann's class is discriminating and the strengthening of value dominance in Lehmann's class
   is `O`;
4. `π M π'` if and only if `C(π) S π'`.

Source: [B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals* (§2, p. 6; §3.2,
Theorem 1, p. 9; §4.1, Remarks 4.1 and 4.3, pp. 11–12; §4.2, Remarks 4.5 to 4.7, pp. 14–15,
with Appendix A.2, Proposition 2, p. 27; §4.3, p. 16; §5, Theorem 1′, Lemma 1, Theorem 2 and
Corollary 1, pp. 17–18)][brooks2024comparisonsauthors]. -/
theorem strengthenedComparisons_coincide
    (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (hμ_pos : ∀ ω, 0 < μ ω) (hμ_sum : ∑ ω, μ ω = 1) :
    (∀ π π' : Signal Ω,
      sufficient Ω μ π π' ↔ blackwellEquivalent Ω μ (Signal.join Ω π π') π) ∧
    ((∀ π π' : Signal Ω,
        revealOrRefine Ω μ π π' → strengthening Ω (blackwellDominates Ω μ) π π') ∧
      (∀ π π' : Signal Ω,
        strengthening Ω (blackwellDominates Ω μ) π π' → sufficient Ω μ π π') ∧
      (∀ π π' : Signal Ω, sufficient Ω μ π π' → martingaleDominates Ω π π') ∧
      (∀ π π' : Signal Ω,
        martingaleDominates Ω π π' → blackwellDominates Ω μ π π')) ∧
    ((∀ (P : Signal Ω → Signal Ω → Prop) (𝒟 : Set (DecisionProblem Ω)),
        IsDiscriminating Ω 𝒟 →
        (∀ π π' : Signal Ω, revealOrRefine Ω μ π π' → P π π') →
        (∀ π π' : Signal Ω, P π π' → valueDominates Ω μ 𝒟 π π') →
        strengthening Ω P = revealOrRefine Ω μ) ∧
      strengthening Ω (sufficient Ω μ) = revealOrRefine Ω μ ∧
      strengthening Ω (martingaleDominates Ω) = revealOrRefine Ω μ ∧
      strengthening Ω (blackwellDominates Ω μ) = revealOrRefine Ω μ ∧
      (∀ (le : Ω → Ω → Prop),
        IsLinearOrder Ω le → IsDiscriminating Ω (lehmannClass Ω le)) ∧
      (∀ (le : Ω → Ω → Prop), IsLinearOrder Ω le →
        strengthening Ω (valueDominates Ω μ (lehmannClass Ω le)) = revealOrRefine Ω μ)) ∧
    (∀ π π' : Signal Ω,
      martingaleDominates Ω π π' ↔
        sufficient Ω μ (Signal.beliefCoarsening Ω μ π) π') := by
  have hSBD := strongBlackwellDominance_iff_revealOrRefine Ω μ hμ_pos hμ_sum
  have hBbar : strengthening Ω (blackwellDominates Ω μ) = revealOrRefine Ω μ := hSBD.2
  have hOBbar : ∀ π π' : Signal Ω,
      revealOrRefine Ω μ π π' → strengthening Ω (blackwellDominates Ω μ) π π' :=
    fun π π' h => by rwa [hBbar]
  have hBbarS : ∀ π π' : Signal Ω,
      strengthening Ω (blackwellDominates Ω μ) π π' → sufficient Ω μ π π' := by
    intro π π' h D
    have hle := h π D (Set.mem_univ D)
    rw [join_self, join_comm] at hle
    exact le_antisymm hle (signalValue_le_join Ω μ D π π')
  have hSM : ∀ π π' : Signal Ω, sufficient Ω μ π π' → martingaleDominates Ω π π' :=
    fun _ _ h => martingale_of_sufficient Ω hμ_pos h
  have hMB : ∀ π π' : Signal Ω,
      martingaleDominates Ω π π' → blackwellDominates Ω μ π π' :=
    fun _ _ h => blackwell_of_martingale Ω hμ_pos hμ_sum h
  have hsand : ∀ (P : Signal Ω → Signal Ω → Prop) (𝒟 : Set (DecisionProblem Ω)),
      IsDiscriminating Ω 𝒟 →
      (∀ π π' : Signal Ω, revealOrRefine Ω μ π π' → P π π') →
      (∀ π π' : Signal Ω, P π π' → valueDominates Ω μ 𝒟 π π') →
      strengthening Ω P = revealOrRefine Ω μ := by
    intro P 𝒟 h𝒟 hOP hPV
    have hVbar : strengthening Ω (valueDominates Ω μ 𝒟) = revealOrRefine Ω μ := by
      funext π π'
      exact propext ((hSBD.1 𝒟 h𝒟).1 π π')
    have h1 : strengthening Ω P = strengthening Ω (blackwellDominates Ω μ) := by
      funext π π'
      apply propext
      constructor
      · intro hp
        have hv : strengthening Ω (valueDominates Ω μ 𝒟) π π' :=
          fun πh => hPV _ _ (hp πh)
        rwa [hVbar, ← hBbar] at hv
      · intro hb πh
        have hidem := (signalStrengthening_properties Ω (blackwellDominates Ω μ)
          (blackwellDominates Ω μ) (blackwellDominates Ω μ)).2.1
        have hbb : strengthening Ω (strengthening Ω (blackwellDominates Ω μ)) π π' := by
          rwa [hidem]
        exact hOP _ _ (by rw [← hBbar]; exact hbb πh)
    rw [h1, hBbar]
  have hSbar : strengthening Ω (sufficient Ω μ) = revealOrRefine Ω μ :=
    hsand (sufficient Ω μ) Set.univ
      (fun ω₁ ω₂ hne => by
        classical
        refine ⟨⟨{Pi.single ω₁ 1, Pi.single ω₂ 1}, ⟨_, Set.mem_insert _ _⟩,
          (Set.toFinite _).isCompact⟩, Set.mem_univ _, ?_⟩
        rintro ⟨a, ha, h₁, h₂⟩
        have h₁' := isMaxOn_iff.mp h₁ (Pi.single ω₁ 1) (Set.mem_insert _ _)
        have h₂' := isMaxOn_iff.mp h₂ (Pi.single ω₂ 1) (Set.mem_insert_of_mem _ rfl)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl
        · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm] at h₂'
          exact absurd h₂' (by norm_num)
        · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h₁'
          exact absurd h₁' (by norm_num))
      (fun π π' h => hBbarS π π' (hOBbar π π' h))
      (fun π π' h => hMB π π' (hSM π π' h))
  have hMbar : strengthening Ω (martingaleDominates Ω) = revealOrRefine Ω μ :=
    hsand (martingaleDominates Ω) Set.univ
      (fun ω₁ ω₂ hne => by
        classical
        refine ⟨⟨{Pi.single ω₁ 1, Pi.single ω₂ 1}, ⟨_, Set.mem_insert _ _⟩,
          (Set.toFinite _).isCompact⟩, Set.mem_univ _, ?_⟩
        rintro ⟨a, ha, h₁, h₂⟩
        have h₁' := isMaxOn_iff.mp h₁ (Pi.single ω₁ 1) (Set.mem_insert _ _)
        have h₂' := isMaxOn_iff.mp h₂ (Pi.single ω₂ 1) (Set.mem_insert_of_mem _ rfl)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl
        · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm] at h₂'
          exact absurd h₂' (by norm_num)
        · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h₁'
          exact absurd h₁' (by norm_num))
      (fun π π' h => hSM π π' (hBbarS π π' (hOBbar π π' h)))
      (fun π π' h => hMB π π' h)
  have hLbar : ∀ (le : Ω → Ω → Prop), IsLinearOrder Ω le →
      strengthening Ω (valueDominates Ω μ (lehmannClass Ω le)) = revealOrRefine Ω μ := by
    intro le hle
    funext π π'
    exact propext ((hSBD.1 (lehmannClass Ω le) (isDiscriminating_lehmannClass Ω le hle)).1 π π')
  refine ⟨sufficient_iff_blackwellEquivalent Ω hμ_pos, ⟨hOBbar, hBbarS, hSM, hMB⟩,
    ⟨hsand, hSbar, hMbar, hBbar, isDiscriminating_lehmannClass Ω, hLbar⟩, ?_⟩
  intro π π'
  constructor
  · intro hm
    have hCm : martingaleDominates Ω (Signal.beliefCoarsening Ω μ π) π' := by
      intro ν hν hνsum s' hs' hνs'
      rw [← martingale_sum_eq_coarsening Ω hμ_pos hν π π' hs']
      exact hm ν hν hνsum s' hs' hνs'
    rw [sufficient_iff_blackwellEquivalent Ω hμ_pos]
    exact blackwellEquivalent_of_posterior_eq Ω hμ_pos fun P hP s' hs' hpos =>
      posterior_coarsening_join_eq_of_martingale Ω hμ_pos hCm hP hs' hpos
  · intro hCs
    have hCm := hSM _ _ hCs
    intro ν hν hνsum s' hs' hνs'
    rw [martingale_sum_eq_coarsening Ω hμ_pos hν π π' hs']
    exact hCm ν hν hνsum s' hs' hνs'

end MathlibExt.Economics.StrengthenedComparisonsWanted
