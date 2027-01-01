/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Frequencies
public import Mathlib.Probability.ConditionalProbability
import MathlibExt.Probability.InfiniteMixtureLimit
import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Sampling from a branching population

When at least `m` labels are available, the error from allowing replacement in `m`
draws is at most the probability of a repeated draw. Suppose every label in the last
observed population and every label in the population being sampled have unique ancestors
in each observed population. The probability with replacement is then a polynomial in
the descendant frequencies of the families at the last observation.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching

variable {m r : ℕ}

/-- The specified partitions at all observation times, for a labeled tuple of samples. -/
def treeEvent (X : Fin (r + 1) → Finset (List ℕ))
    (γ : Fin (r + 1) → Finpartition (univ : Finset (Fin m))) (x : Fin m → List ℕ) : Prop :=
  ∀ k, ancestralPartition (X k) x = γ k

/-- The sample probability with replacement, defined to be zero when the denominator vanishes. -/
noncomputable def iidTreeProb (X : Fin (r + 1) → Finset (List ℕ))
    (γ : Fin (r + 1) → Finpartition (univ : Finset (Fin m))) (Z : Finset (List ℕ)) : ℝ :=
  (Nat.card {x : Fin m → Z // treeEvent X γ (fun i ↦ (x i).val)} : ℝ) / Nat.card (Fin m → Z)

open Classical in
/-- Total weight of the assignments of sample indices to the final observed population that
induce the prescribed partitions. With probability weights these are independent draws. -/
noncomputable def treeWeight (X : Fin (r + 1) → Finset (List ℕ))
    (γ : Fin (r + 1) → Finpartition (univ : Finset (Fin m))) (p : X (Fin.last r) → ℝ) : ℝ :=
  ∑ x : Fin m → X (Fin.last r), if treeEvent X γ (fun i ↦ (x i).val) then ∏ i, p (x i) else 0

variable (X : Fin (r + 1) → Finset (List ℕ))
  (γ : Fin (r + 1) → Finpartition (univ : Finset (Fin m)))

private lemma share_mem {α : Type*} [Finite α] (P : α → Prop) :
    (Nat.card {x // P x} : ℝ) / Nat.card α ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  by_cases h : Nat.card α = 0
  · simp [h]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective))
    (Nat.cast_nonneg _)

/-- For any observed populations `X`, partitions `γ`, and population `Z`, the probability
`iidTreeProb X γ Z` for sampling with replacement lies in `[0, 1]`. -/
lemma iidTreeProb_mem (Z : Finset (List ℕ)) : iidTreeProb X γ Z ∈ Set.Icc (0 : ℝ) 1 :=
  share_mem (fun x : Fin m → Z ↦ treeEvent X γ (fun i ↦ (x i).val))

private lemma sampleTreeProb_mem (𝒩 : ℝ≥0 → Finset (List ℕ)) (T : ℝ≥0) (t : Fin (r + 1) → ℝ≥0) :
    sampleTreeProb 𝒩 T t γ ∈ Set.Icc (0 : ℝ) 1 :=
  share_mem (fun x : Fin m ↪ 𝒩 T ↦ ∀ k, ancestralPartition (𝒩 (t k)) (fun i ↦ (x i).val) = γ k)

private lemma share_compare {α β : Type*} [Finite α] [Finite β] (e : α → β)
    (he : Function.Injective e) (ha : 0 < Nat.card α) (P : β → Prop) :
    |(Nat.card {x // P (e x)} : ℝ) / Nat.card α -
      (Nat.card {x // P x} : ℝ) / Nat.card β| ≤ 1 - (Nat.card α : ℝ) / Nat.card β := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have hle (Q : β → Prop) : Nat.card {x // Q (e x)} ≤ Nat.card {x // Q x} :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨e x.1, x.2⟩)
      (fun _ _ h ↦ Subtype.ext (he (congrArg Subtype.val h)))
  have hn : ((Nat.card {x // P (e x)} : ℝ)) ≤ Nat.card {x // P x} := Nat.cast_le.mpr (hle P)
  have hc := hle (fun x ↦ ¬ P x)
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl] at hc
  have hd : (Nat.card α : ℝ) - Nat.card {x // P (e x)} ≤
      (Nat.card β : ℝ) - Nat.card {x // P x} := by
    simp only [Nat.card_eq_fintype_card]
    simpa only [Nat.cast_sub (Fintype.card_subtype_le _)] using
      (Nat.cast_le.mpr hc : (_ : ℝ) ≤ _)
  have hab : (Nat.card α : ℝ) ≤ Nat.card β := Nat.cast_le.mpr (Nat.card_le_card_of_injective e he)
  have hpos : 0 < (Nat.card α : ℝ) := Nat.cast_pos.mpr ha
  have hb := hpos.trans_le hab
  let p := (Nat.card {x // P (e x)} : ℝ) / Nat.card α
  have hm : p ∈ Set.Icc (0 : ℝ) 1 := share_mem (fun x ↦ P (e x))
  have hp : p * Nat.card α = (Nat.card {x // P (e x)} : ℝ) := div_mul_cancel₀ _ hpos.ne'
  change |p - _| ≤ _
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab) hm.1,
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hm.2)]

/-- Comparison with independent draws for a population large enough to sample without
replacement. The bound is the probability that an independent sample repeats a label. -/
theorem sampleTreeProb_sub_iid_le (𝒩 : ℝ≥0 → Finset (List ℕ)) (T : ℝ≥0)
    (t : Fin (r + 1) → ℝ≥0) (h : m ≤ (𝒩 T).card) :
    |sampleTreeProb 𝒩 T t γ - iidTreeProb (𝒩 ∘ t) γ (𝒩 T)| ≤
      1 - ((𝒩 T).card.descFactorial m : ℝ) / (𝒩 T).card ^ m := by
  classical
  have hc : Nat.card (Fin m ↪ 𝒩 T) = (𝒩 T).card.descFactorial m := by
    simp [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  have hf : Nat.card (Fin m → 𝒩 T) = (𝒩 T).card ^ m := by
    simp [Nat.card_eq_fintype_card]
  have hp : 0 < Nat.card (Fin m ↪ 𝒩 T) := hc.symm ▸ Nat.descFactorial_pos.mpr h
  have he := share_compare (fun x : Fin m ↪ 𝒩 T ↦ (x : Fin m → 𝒩 T))
    Function.Embedding.coe_injective hp
    (fun x ↦ treeEvent (𝒩 ∘ t) γ (fun i ↦ (x i).val))
  conv_rhs at he => rw [hc, hf, Nat.cast_pow]
  exact he

/-- For any observed populations `X` and partitions `γ`, `treeWeight X γ` is continuous in the
real weights assigned to the final observed population. -/
lemma continuous_treeWeight : Continuous (treeWeight X γ) := by
  classical
  refine continuous_finsetSum _ fun x _ ↦ ?_
  split_ifs
  · exact continuous_finsetProd _ fun i _ ↦ continuous_apply (x i)
  · exact continuous_const

private lemma treeWeight_close {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B : Finset (List ℕ),
      (∀ v ∈ X (Fin.last r), |frequency v A - frequency v B| < δ) →
      |treeWeight X γ (fun v ↦ frequency v A) - treeWeight X γ (fun v ↦ frequency v B)| < ε := by
  have hcompact := isCompact_Icc (a := (0 : X (Fin.last r) → ℝ)) (b := 1)
  have hc := hcompact.uniformContinuousOn_of_continuous (continuous_treeWeight X γ).continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  have hmem (A : Finset (List ℕ)) : (fun v : X (Fin.last r) ↦ frequency v A) ∈
      Set.Icc (0 : X (Fin.last r) → ℝ) 1 :=
    ⟨fun v ↦ (frequency_mem v A).1, fun v ↦ (frequency_mem v A).2⟩
  refine ⟨δ, hδ, fun A B hAB ↦ ?_⟩
  rw [← Real.dist_eq]
  exact h _ (hmem A) _ (hmem B) ((dist_pi_lt_iff hδ).mpr fun v ↦ by
    rw [Real.dist_eq]; exact hAB _ v.property)

/-- Every label in `B` has a unique prefix in `A`. -/
def HasAncestors (A B : Finset (List ℕ)) : Prop := ∀ v ∈ B, ∃! u, u ∈ A ∧ u <+: v

/-- Suppose each label in `B` and each label in `Z` has a unique prefix in `A`. If for each
sample index `i` the label `x i ∈ B` is a prefix of `y i ∈ Z`, then `x` and `y` induce the same
ancestral partition at `A`. -/
lemma HasAncestors.partition_eq {A B Z : Finset (List ℕ)} (hB : HasAncestors A B)
    (hZ : HasAncestors A Z) {x y : Fin m → List ℕ}
    (hx : ∀ i, x i ∈ B) (hy : ∀ i, y i ∈ Z) (hp : ∀ i, x i <+: y i) :
    ancestralPartition A y = ancestralPartition A x := by
  have he (i) (u) (hu : u ∈ A) : u <+: y i ↔ u <+: x i := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.trans (hp i)⟩
    obtain ⟨v, ⟨hv, hv'⟩, _⟩ := hB _ (hx i)
    rw [(hZ _ (hy i)).unique ⟨hu, h⟩ ⟨hv, hv'.trans (hp i)⟩]
    exact hv'
  have hr : SharesAncestor A y = SharesAncestor A x := by
    funext i j
    apply propext
    constructor <;> rintro ⟨u, hu, hi, hj⟩
    · exact ⟨u, hu, (he i _ hu).mp hi, (he j _ hu).mp hj⟩
    · exact ⟨u, hu, (he i _ hu).mpr hi, (he j _ hu).mpr hj⟩
  rw [ancestralPartition, ancestralPartition, hr]

private lemma sum_assignments {B Z : Type*} [Fintype B] [Fintype Z] [DecidableEq B]
    (a : Z → B) (g : (Fin m → B) → ℝ) :
    ∑ x : Fin m → B, g x * ∏ i, ∑ z : Z, (if a z = x i then (1 : ℝ) else 0) =
      ∑ y : Fin m → Z, g (a ∘ y) := by
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  have he (x : Fin m → B) : (∏ i, if a (y i) = x i then (1 : ℝ) else 0) =
      if a ∘ y = x then 1 else 0 := by
    rw [prod_ite_zero]
    simp [funext_iff]
  simp_rw [he, mul_ite, mul_one, mul_zero]
  exact Fintype.sum_ite_eq (a ∘ y) g

private lemma sum_ancestors {B Z : Finset (List ℕ)} (hz : HasAncestors B Z) (a : Z → B)
    (ha : ∀ z, (a z).val <+: z.val) (v : B) :
    (∑ z : Z, if a z = v then (1 : ℝ) else 0) = ((Z.filter (v.val <+: ·)).card : ℝ) := by
  have he (z : Z) : a z = v ↔ v.val <+: z.val := by
    refine ⟨fun h ↦ h ▸ ha z, fun h ↦ Subtype.ext ?_⟩
    exact (hz _ z.property).unique ⟨(a z).property, ha z⟩ ⟨v.property, h⟩
  simp_rw [he]
  rw [sum_coe_sort Z (fun z ↦ if v.val <+: z then (1 : ℝ) else 0), sum_boole]

/-- Suppose every label in the last observed population and every label in `Z` has a
unique prefix in each observed population. Then `iidTreeProb X γ Z` equals the tree
weight at the last observation with weights given by descendant frequencies in `Z`. -/
theorem iidTreeProb_eq_treeWeight {Z : Finset (List ℕ)}
    (hb : ∀ k, HasAncestors (X k) (X (Fin.last r))) (hz : ∀ k, HasAncestors (X k) Z) :
    iidTreeProb X γ Z = treeWeight X γ (fun v ↦ frequency v Z) := by
  classical
  let B := X (Fin.last r)
  have hex (z : Z) : ∃ v : B, v.val <+: z.val := by
    obtain ⟨v, ⟨hv, hp⟩, _⟩ := hz (Fin.last r) _ z.property
    exact ⟨⟨v, hv⟩, hp⟩
  choose a ha using hex
  let g := fun x : Fin m → B ↦ if treeEvent X γ (fun i ↦ (x i).val) then (1 : ℝ) else 0
  have he (y : Fin m → Z) : g (a ∘ y) =
      if treeEvent X γ (fun i ↦ (y i).val) then (1 : ℝ) else 0 := by
    have he' (k) := (hb k).partition_eq (hz k) (x := fun i ↦ (a (y i)).val)
      (y := fun i ↦ (y i).val) (fun i ↦ (a (y i)).property) (fun i ↦ (y i).property)
      (fun i ↦ ha (y i))
    unfold g
    exact if_congr (by simp only [treeEvent, Function.comp_apply, he']) rfl rfl
  have hc : (Nat.card {y : Fin m → Z // treeEvent X γ (fun i ↦ (y i).val)} : ℝ) =
      ∑ y : Fin m → Z, g (a ∘ y) := by
    simp_rw [he]
    rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hd : (Nat.card (Fin m → Z) : ℝ) = (Z.card : ℝ) ^ m := by
    simp [Nat.card_eq_fintype_card]
  rw [iidTreeProb, hc, hd, ← sum_assignments a g, Finset.sum_div, treeWeight]
  refine sum_congr rfl fun x _ ↦ ?_
  simp_rw [sum_ancestors (hz (Fin.last r)) a ha]
  unfold g frequency
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  split_ifs <;> simp

/-! ## Bounded tests of the observed prefix -/

namespace Sampling

private abbrev Pop := Finset (List ℕ)
private abbrev Cuts (r : ℕ) := Fin (r + 1) → Pop

variable (L : ℕ → ℕ → ℝ≥0) (t : Fin (r + 1) → ℝ≥0) (j : ℕ)

private noncomputable def dataAt (ω : Steps) : Cuts r × Pop :=
  (fun i ↦ JumpHold.stateAt (holdRate L) j {[]} (t i) ω, ctmcJumpChain {[]} ω j)

private def observed : Set Steps :=
  {ω | (t (Fin.last r) : ℝ) < JumpHold.jumpTime (holdRate L) {[]} ω j}

private noncomputable def test (F : Cuts r → Pop → ℝ) (ω : Steps) : ℝ :=
  if (t (Fin.last r) : ℝ) < JumpHold.jumpTime (holdRate L) {[]} ω j then
    F (dataAt L t j ω).1 (dataAt L t j ω).2 else 0

private lemma measurable_dataAt : Measurable[stepPast j] (dataAt L t j) := by
  have hm (i : Fin (r + 1)) : Measurable[stepPast j]
      (fun ω : Steps ↦ JumpHold.stateAt (holdRate L) j {[]} (t i) ω) :=
    @measurable_stateAt Steps (stepPast j) (fun _ ↦ {[]}) id L j
      (fun _ ↦ (t i : ℝ)) measurable_const measurable_const
      (fun k hk ↦ measurable_coord_observationFiltration hk)
  have hx : Measurable[stepPast j] (fun ω : Steps ↦ (dataAt L t j ω).1) :=
    @Measurable.of_eval Steps (Fin (r + 1)) (fun _ ↦ Pop) (stepPast j) _ _ hm
  exact hx.prodMk (measurable_chain {[]} j)

private lemma measurable_observed : MeasurableSet (observed L t j) :=
  measurableSet_lt measurable_const ((measurable_jumpTime L {[]} j).mono (stepPast.le _) le_rfl)

private lemma measurable_test (F : Cuts r → Pop → ℝ) : Measurable (test L t j F) := by
  exact Measurable.ite (measurable_observed L t j)
    ((measurable_of_countable (Function.uncurry F)).comp
      ((measurable_dataAt L t j).mono (stepPast.le _) le_rfl)) measurable_const

private lemma test_mem {F : Cuts r → Pop → ℝ} (hf : ∀ X A, F X A ∈ Set.Icc (0 : ℝ) 1)
    (ω : Steps) : test L t j F ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold test
  split
  · exact hf _ _
  · simp

variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}

private lemma tendsto_test (h : IsGeneralizedLogistic Λ ρ T) (hj : 0 < j)
    {F : Cuts r → Pop → ℝ} (hf : ∀ X A, F X A ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun κ ↦ ∫ ω, test (Λ κ) t j F ω ∂stepLaw (Λ κ)) atTop
      (𝓝 (∫ ω, test (fun _ ↦ ρ) t j F ω ∂stepLaw fun _ ↦ ρ)) := by
  let G := fun A X ↦ ENNReal.ofReal (F X A)
  have hb (A X) : G A X ≤ 1 := ENNReal.ofReal_le_one.mpr (hf X A).2
  have he (K) (ω) : ENNReal.ofReal (test K t j F ω) =
      if (t (Fin.last r) : ℝ) < JumpHold.jumpTime (holdRate K) {[]} ω j then
        G (ctmcJumpChain {[]} ω j) (fun i ↦ JumpHold.stateAt (holdRate K) j {[]} (t i) ω)
      else 0 := by unfold test; split <;> simp [G, dataAt]
  have hu : Tendsto (fun κ ↦ ∫⁻ ω, ENNReal.ofReal (test (Λ κ) t j F ω) ∂stepLaw (Λ κ)) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (test (fun _ ↦ ρ) t j F ω) ∂stepLaw fun _ ↦ ρ)) := by
    simp_rw [he]
    exact h.tendsto_prefix hj (fun i ↦ t i) (t (Fin.last r)) G hb
  have hne (K) : ∫⁻ ω, ENNReal.ofReal (test K t j F ω) ∂stepLaw K ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_le_const (ae_of_all _ fun ω ↦
      ENNReal.ofReal_le_one.mpr (test_mem K t j hf ω).2))
  have hi (K) := integral_eq_lintegral_of_nonneg_ae (μ := stepLaw K) (f := test K t j F)
    (ae_of_all _ fun ω ↦ (test_mem K t j hf ω).1) (measurable_test K t j F).aestronglyMeasurable
  simp_rw [hi]
  exact (ENNReal.tendsto_toReal (hne _)).comp hu

private lemma eventually_data (h : IsGeneralizedLogistic Λ ρ T) (ht : Monotone t) :
    let M := fun _ : ℕ ↦ ρ
    ∀ᵐ ω ∂stepLaw M, ∀ᶠ i in atTop, ω ∈ observed M t i ∧
      (dataAt M t i ω).1 = population M ω ∘ t := by
  intro M
  filter_upwards [h.intrinsic_nonexplosion {[]}] with ω hω
  filter_upwards [hω.eventually_gt_atTop (t (Fin.last r) : ℝ)] with i hi
  refine ⟨hi, funext fun k ↦ JumpHold.stateAt_eq_path (t k).coe_nonneg ?_⟩
  exact lt_of_le_of_lt (NNReal.coe_mono (ht (Fin.le_last k))) hi

private lemma tendsto_test_limit (h : IsGeneralizedLogistic Λ ρ T) (ht : Monotone t)
    {F : Cuts r → Pop → ℝ} (hf : ∀ X A, F X A ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : ∀ X, ∀ f : ℕ → Pop, Tendsto (fun i ↦ (f i).card) atTop atTop →
      Tendsto (fun i ↦ F X (f i)) atTop (𝓝 c)) :
    let M := fun _ : ℕ ↦ ρ
    Tendsto (fun i ↦ ∫ ω, test M t i F ω ∂stepLaw M) atTop (𝓝 c) := by
  intro M
  have he : ∫ _ω, c ∂stepLaw M = c := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun i ↦ (measurable_test _ _ _ _).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · refine fun i ↦ ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (test_mem _ _ _ hf ω).1]
    exact (test_mem _ _ _ hf ω).2
  · filter_upwards [eventually_data t h ht, h.ae_tendsto_intrinsic_card] with ω hw hn
    refine (hc (population M ω ∘ t) (ctmcJumpChain {[]} ω) hn).congr' ?_
    filter_upwards [hw] with i hi
    have hh : (t (Fin.last r) : ℝ) < JumpHold.jumpTime (holdRate M) {[]} ω i := hi.1
    rw [test, ite_eq_left hh, hi.2]
    rfl

open Classical in
private noncomputable def failure (E : Cuts r → Pop → Set Steps) : Set Steps :=
  {ω | ctmcShift j ω ∈ if ω ∈ observed L t j then
    E (dataAt L t j ω).1 (dataAt L t j ω).2 else Set.univ}

private lemma failure_le (E : Cuts r → Pop → Set Steps) (hE : ∀ X A, MeasurableSet (E X A))
    {F : Cuts r → Pop → ℝ} (hf : ∀ X A, F X A ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ X A, (stepLaw L).real (E X A) ≤ 1 - F X A) :
    (stepLaw L).real (failure L t j E) ≤ 1 - ∫ ω, test L t j F ω ∂stepLaw L := by
  classical
  let Y := fun ω ↦ (ω ∈ observed L t j, dataAt L t j ω)
  let H := fun y : Prop × Cuts r × Pop ↦ if y.1 then E y.2.1 y.2.2 else Set.univ
  have hs : MeasurableSet[stepPast j] (observed L t j) :=
    measurableSet_lt measurable_const (measurable_jumpTime L {[]} j)
  have hy : Measurable[stepPast j] Y :=
    (@MeasurableSet.mem Steps _ (stepPast j) hs).prodMk (measurable_dataAt L t j)
  have hh (y) : MeasurableSet (H y) := by
    unfold H
    split
    · exact hE _ _
    · exact MeasurableSet.univ
  have hm : Measurable (fun ω ↦ stepLaw L (H (Y ω))) :=
    (measurable_of_countable (fun y ↦ stepLaw L (H y))).comp (hy.mono (stepPast.le j) le_rfl)
  have hlim : (stepLaw L).real (failure L t j E) =
      ∫ ω, (stepLaw L).real (H (Y ω)) ∂stepLaw L := by
    rw [Measure.real_def, failure, measure_shift_sections L hy hh]
    exact (integral_toReal hm.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)).symm
  have hint := Integrable.of_mem_Icc 0 1 (μ := stepLaw L)
    (measurable_test L t j F).aemeasurable (ae_of_all _ (test_mem L t j hf))
  have hi : 1 - (∫ ω, test L t j F ω ∂stepLaw L) = ∫ ω, 1 - test L t j F ω ∂stepLaw L := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint]
    simp
  rw [hlim, hi]
  refine integral_mono (Integrable.of_mem_Icc 0 1 hm.ennreal_toReal.aemeasurable
    (ae_of_all _ fun ω ↦ ⟨measureReal_nonneg, measureReal_le_one⟩))
    ((integrable_const _).sub hint) ?_
  intro ω
  by_cases h : (t (Fin.last r) : ℝ) < JumpHold.jumpTime (holdRate L) {[]} ω j
  · simp only [Y, H, observed, Set.mem_ofPred_eq, h, ↓reduceIte, test]
    exact hb _ _
  · simp [Y, H, observed, h, test]

private lemma eventually_failure (h : IsGeneralizedLogistic Λ ρ T) (ht : Monotone t)
    (E : ℕ → Cuts r → Pop → Set Steps) (hE : ∀ κ X A, MeasurableSet (E κ X A))
    {F : Cuts r → Pop → ℝ} (hf : ∀ X A, F X A ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ κ X A, (stepLaw (Λ κ)).real (E κ X A) ≤ 1 - F X A)
    (hc : ∀ X, ∀ f : ℕ → Pop, Tendsto (fun i ↦ (f i).card) atTop atTop →
      Tendsto (fun i ↦ F X (f i)) atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ κ in atTop, (stepLaw (Λ κ)).real (failure (Λ κ) t i (E κ)) < ε := by
  have he : 1 - ε < 1 := by linarith
  filter_upwards [(tendsto_test_limit t h ht hf hc).eventually_const_lt he,
    eventually_gt_atTop 0] with i hi hi'
  filter_upwards [(tendsto_test t i h hi' hf).eventually_const_lt hi] with κ hκ
  exact (failure_le _ t i (E κ) (hE κ) hf (hb κ)).trans_lt (by linarith)

private def exits (P : ℕ → Prop) (b : ℕ) (δ : Cuts r → ℝ) (Y : Cuts r) (A : Pop) :=
  ⋃ v ∈ Y (Fin.last r), frequencyExit P b (δ Y) v A

private lemma eventually_exits (h : IsGeneralizedLogistic Λ ρ T) (ht : Monotone t)
    {s c : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) (P : ℕ → ℕ → Prop)
    (hg : ∀ κ n, P κ n → n ≠ 0 ∧ c / (n : ℝ) ^ (1 - s) ≤ growthRate (Λ κ n))
    (b : ℕ) {δ : Cuts r → ℝ} (hδ : ∀ Y, 0 < δ Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ κ in atTop,
      (stepLaw (Λ κ)).real (failure (Λ κ) t i (exits (P κ) b δ)) < ε := by
  obtain ⟨C, hC, hΛ⟩ := h.secondMoment
  let D := C.toReal + 1
  have hD : 0 < D := by unfold D; positivity
  have hm (κ n) (hn : n ≠ 0) : ∑' i : ℕ, (i : ℝ≥0∞) ^ 2 * Λ κ n i ≤ ENNReal.ofReal D := by
    refine (hΛ κ n hn).trans ((ENNReal.ofReal_toReal hC).symm.trans_le ?_)
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right one_pos.le)
  choose d hd h₁ using fun Y ↦ frequencyExit_bound hs hc hD b (hδ Y)
  let F := fun (Y : Cuts r) (A : Pop) ↦
    1 - min 1 ((Y (Fin.last r)).card * ((A.card : ℝ) ^ (-s) / d Y))
  have hf (Y A) : F Y A ∈ Set.Icc (0 : ℝ) 1 := by
    have := hd Y
    unfold F
    exact ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ (by positivity)⟩
  refine eventually_failure t h ht (fun κ ↦ exits (P κ) b δ)
    (fun κ Y A ↦ Finset.measurableSet_biUnion _ fun v _ ↦ measurableSet_frequencyExit _ _ _ _ _)
    hf ?_ ?_ hε
  · intro κ Y A
    unfold F
    rw [sub_sub_cancel]
    refine le_min measureReal_le_one ?_
    have hlow := h₁ Y (Λ κ) (P κ) (hg κ) (hm κ)
    have hu := (measure_biUnion_finset_le (μ := stepLaw (Λ κ)) (Y (Fin.last r))
      (fun v ↦ frequencyExit (P κ) b (δ Y) v A)).trans (sum_le_sum fun v _ ↦ hlow v A)
    rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_div_of_pos (hd Y),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hu
    have := hd Y
    have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rwa [ENNReal.toReal_ofReal (by positivity)] at hv
  · intro Y f hcard
    have hn := (tendsto_rpow_neg_atTop hs.1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hcard)
    have hu := (hn.div_const (d Y)).const_mul ((Y (Fin.last r)).card : ℝ)
    simpa [F, Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).min hu)

private lemma compare_on_good (ht : Monotone t) {b : ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n → n ≠ 0) {δ : Cuts r → ℝ} {ε : ℝ}
    (hδ : ∀ Y A B, (∀ v ∈ Y (Fin.last r), |frequency v A - frequency v B| < δ Y) →
      |treeWeight Y γ (fun v ↦ frequency v A) - treeWeight Y γ (fun v ↦ frequency v B)| < ε)
    {ω : Steps} {S : ℝ≥0} (hclock : ∀ k, 0 < (ω k).2)
    (hanc : ∀ i k : ℕ, i ≤ k → HasAncestors (ctmcJumpChain {[]} ω i) (ctmcJumpChain {[]} ω k))
    (hmono : StrictMono (JumpHold.jumpTime (holdRate L) {[]} ω))
    (hlim : Tendsto (JumpHold.jumpTime (holdRate L) {[]} ω) atTop atTop)
    (hgood : ∀ i, JumpHold.jumpTime (holdRate L) {[]} ω i ≤ S → P (ctmcJumpChain {[]} ω i).card)
    (hj : JumpHold.jumpTime (holdRate L) {[]} ω j ≤ S)
    (he : ω ∉ failure L t j (exits P b δ)) :
    b ≤ size L ω S ∧ |iidTreeProb (population L ω ∘ t) γ (population L ω S) -
      test L t j (fun Y A ↦ iidTreeProb Y γ A) ω| < ε := by
  classical
  let σ := JumpHold.jumpTime (holdRate L) {[]} ω
  let A := ctmcJumpChain {[]} ω
  have hobs : ω ∈ observed L t j := by
    by_contra h
    exact he (by simp [failure, h])
  have hob : (t (Fin.last r) : ℝ) < σ j := hobs
  have he' : ctmcShift j ω ∉ exits P b δ (dataAt L t j ω).1 (A j) := by
    simpa only [failure, Set.mem_ofPred_eq, hobs, ↓reduceIte, dataAt, A] using he
  obtain ⟨k, hjk, hk, hk'⟩ := hlim.exists_le_lt_succ hj
  have hn (i) := (hclock i).le
  have hZ : population L ω S = A k := JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) hn hk hk'
  have hex (i : Fin (r + 1)) : ∃ l, σ l ≤ t i ∧ (t i : ℝ) < σ (l + 1) := by
    obtain ⟨l, _, hl⟩ := hlim.exists_le_lt_succ (a := 0) (x := (t i : ℝ))
      (by simp [JumpHold.jumpTime])
    exact ⟨l, hl⟩
  choose l hl hl' using hex
  let Y := fun i ↦ A (l i)
  have hlast (i) : l i ≤ l (Fin.last r) := by
    by_contra! h
    exact (hl' _).not_ge ((hmono.monotone (Nat.succ_le_of_lt h)).trans
      ((hl i).trans (NNReal.coe_mono (ht (Fin.le_last i)))))
  have hlj : l (Fin.last r) ≤ j := by
    by_contra! h
    exact hob.not_ge ((hmono.monotone h.le).trans (hl _))
  have hY : population L ω ∘ t = Y := funext fun i ↦
    JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) hn (hl i) (hl' i)
  have hY' : (dataAt L t j ω).1 = Y := by
    rw [← hY]
    exact funext fun i ↦ JumpHold.stateAt_eq_path (t i).coe_nonneg
      ((NNReal.coe_mono (ht (Fin.le_last i))).trans_lt hob)
  rw [hY'] at he'
  have hP (i) (hi : i ≤ k) := hgood i ((hmono.monotone hi).trans hk)
  have hf (v) (hv : v ∈ Y (Fin.last r)) :
      b ≤ (A k).card ∧ |frequency v (A k) - frequency v (A j)| < δ Y :=
    frequency_close_of_notMem hanc hlj hjk hv hP (fun h ↦ he' (Set.mem_iUnion₂.mpr ⟨v, hv, h⟩))
  obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero (hp _ (hP _ (hlj.trans hjk))))
  change b ≤ (population L ω S).card ∧ _
  rw [hZ, hY, test, ite_eq_left hob, hY', show (dataAt L t j ω).2 = A j from rfl]
  have hb : ∀ i, HasAncestors (Y i) (Y (Fin.last r)) := fun i ↦ hanc _ _ (hlast i)
  rw [iidTreeProb_eq_treeWeight Y γ hb (fun i ↦ hanc _ _ ((hlast i).trans (hlj.trans hjk))),
    iidTreeProb_eq_treeWeight Y γ hb (fun i ↦ hanc _ _ ((hlast i).trans hlj))]
  exact ⟨(hf v hv).1, hδ Y _ _ (fun w hw ↦ (hf w hw).2)⟩

private lemma integral_compare {μ : Measure Steps} [IsProbabilityMeasure μ] {D : Set Steps}
    {f g : Steps → ℝ} (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ᵐ ω ∂μ, ω ∉ D → |f ω - g ω| ≤ ε) :
    |(∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ| ≤ ε + μ.real D := by
  have hi := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all μ hf)
  have hj := Integrable.of_mem_Icc 0 1 hn.aemeasurable (ae_of_all μ hg)
  let E := toMeasurable μ D
  have he := measurableSet_toMeasurable μ D
  have hc : Integrable (E.indicator (1 : Steps → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator he
  rw [← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ ω, ε + E.indicator (1 : Steps → ℝ) ω ∂μ := by
      refine integral_mono_ae (hi.sub hj).abs ((integrable_const _).add hc) ?_
      filter_upwards [h] with ω hω
      by_cases hw : ω ∈ E
      · rw [Set.indicator_of_mem hw]
        obtain ⟨ha, hb⟩ := hf ω
        obtain ⟨hc, hd⟩ := hg ω
        change |f ω - g ω| ≤ ε + 1
        rw [abs_le]
        constructor <;> linarith
      · rw [Set.indicator_of_notMem hw, add_zero]
        exact hω fun h' ↦ hw (subset_toMeasurable μ D h')
    _ = _ := by
      rw [integral_add (integrable_const _) hc, integral_indicator_one he]
      simp [Measure.real_def]

private noncomputable def iid (S : Steps → ℝ≥0) (ω : Steps) : ℝ :=
  iidTreeProb (population L ω ∘ t) γ (population L ω (S ω))

private lemma measurable_iid {S : Steps → ℝ≥0} (hs : Measurable S) : Measurable (iid γ L t S) := by
  have hx : Measurable (fun ω ↦ fun i ↦ population L ω (t i)) :=
    Measurable.of_eval fun i ↦ measurable_population L (measurable_const (a := t i))
  have he := (measurable_of_countable (fun p : Cuts r × Pop ↦ iidTreeProb p.1 γ p.2)).comp
    (hx.prodMk (measurable_population L hs))
  exact he

private noncomputable def score (S : Steps → ℝ≥0) (ω : Steps) : ℝ :=
  sampleTreeProb (population L ω) (S ω) t γ

private noncomputable def prefixScore (ω : Steps) :=
  test L t j (fun Y A ↦ iidTreeProb Y γ A) ω

private lemma good_comparison (h : IsGeneralizedLogistic Λ ρ T) (ht : Monotone t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ κ in atTop, ∃ D : Set Steps, (stepLaw (Λ κ)).real D < 3 * ε ∧
      ∀ᵐ ω ∂stepLaw (Λ κ), ω ∉ D →
        m ≤ size (Λ κ) ω (T κ ω) ∧
        |iid γ (Λ κ) t (T κ) ω - prefixScore γ (Λ κ) t i ω| ≤ 2 * ε ∧
        |score γ (Λ κ) t (T κ) ω - prefixScore γ (Λ κ) t i ω| ≤ 2 * ε := by
  obtain ⟨α, hα, c, hc, hgood⟩ := h.superlinear
  let P := fun (κ n : ℕ) ↦ n ≠ 0 ∧ c / (n : ℝ) ^ α ≤ growthRate (Λ κ n)
  let G := fun κ ↦ {ω | ∀ i, JumpHold.jumpTime (holdRate (Λ κ)) {[]} ω i ≤ T κ ω →
    P κ (ctmcJumpChain {[]} ω i).card}
  have htG : Tendsto (fun κ ↦ stepLaw (Λ κ) (G κ)) atTop (𝓝 1) := by
    refine hgood.congr' (Eventually.of_forall fun κ ↦ ?_)
    exact measure_congr (ae_through_jumps (S := T κ) (P κ) (h.nonexplosion κ {[]}))
  have hbad : Tendsto (fun κ ↦ (stepLaw (Λ κ)).real (G κ)ᶜ) atTop (𝓝 0) := by
    have he (κ) : (stepLaw (Λ κ)).real (G κ)ᶜ = 1 - (stepLaw (Λ κ) (G κ)).toReal := by
      rw [measureReal_compl (measurableSet_through_jumps _ (h.measurable_samplingTime κ) (P κ)),
        probReal_univ, Measure.real_def]
    simp_rw [he]
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htG)
  have hb := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (MathlibExt.Probability.InfiniteMixtureLimit.tendsto_descFactorial_div_pow m)
  rw [sub_self] at hb
  obtain ⟨b, hbm⟩ := eventually_atTop.mp
    ((eventually_ge_atTop m).and (hb.eventually_lt_const hε))
  choose δ hδ hd using fun Y : Cuts r ↦ treeWeight_close Y γ hε
  have hs : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self _ hα.1⟩
  have hx := eventually_exits t h ht hs hc P (by simp [P]) b hδ hε
  filter_upwards [hx, eventually_gt_atTop 0] with i hi hi'
  have hearly : Tendsto (fun κ ↦ (stepLaw (Λ κ)).real
      {ω | (T κ ω : ℝ) < JumpHold.jumpTime (holdRate (Λ κ)) {[]} ω i}) atTop (𝓝 0) := by
    simpa [Measure.real_def, Function.comp_def] using (ENNReal.tendsto_toReal
      ENNReal.zero_ne_top).comp (h.tendsto_before_jump hi')
  filter_upwards [hi, hbad.eventually_lt_const hε, hearly.eventually_lt_const hε]
    with κ h₁ h₂ h₃
  let B := failure (Λ κ) t i (exits (P κ) b δ)
  let E := {ω | (T κ ω : ℝ) < JumpHold.jumpTime (holdRate (Λ κ)) {[]} ω i}
  refine ⟨B ∪ (G κ)ᶜ ∪ E, ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans_lt ?_
    have := measureReal_union_le (μ := stepLaw (Λ κ)) B (G κ)ᶜ
    change (stepLaw (Λ κ)).real B < ε at h₁
    change (stepLaw (Λ κ)).real E < ε at h₃
    linarith
  · filter_upwards [PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law (Λ κ)),
      ae_unique_ancestor (Λ κ), ae_strictMono_jumpTime (Λ κ) {[]}, h.nonexplosion κ {[]}]
      with ω hp ha hmono hlim
    intro hw
    have hj : JumpHold.jumpTime (holdRate (Λ κ)) {[]} ω i ≤ T κ ω :=
      le_of_not_gt fun he ↦ hw (Or.inr he)
    have hg : ω ∈ G κ := by by_contra hn; exact hw (Or.inl (Or.inr hn))
    obtain ⟨hn, hiid⟩ := compare_on_good γ (Λ κ) t i ht (b := b) (P := P κ)
      (fun _ h ↦ h.1) hd hp ha hmono hlim hg hj (fun he ↦ hw (Or.inl (Or.inl he)))
    obtain ⟨hm, hc'⟩ := hbm _ hn
    have hi' : |iid γ (Λ κ) t (T κ) ω - prefixScore γ (Λ κ) t i ω| < ε := hiid
    refine ⟨hm, hi'.le.trans (by linarith), ?_⟩
    have h' : |score γ (Λ κ) t (T κ) ω - iid γ (Λ κ) t (T κ) ω| < ε :=
      (sampleTreeProb_sub_iid_le γ _ _ t hm).trans_lt hc'
    exact (abs_sub_le _ (iid γ (Λ κ) t (T κ) ω) _).trans (by linarith)

private lemma comparison (h : IsGeneralizedLogistic Λ ρ T) (ht : Monotone t)
    {ε : ℝ} (hε : 0 < ε) :
    let M := fun _ : ℕ ↦ ρ
    ∀ᶠ i in atTop, ∀ᶠ κ in atTop,
      let p := ∫ ω, prefixScore γ M t i ω ∂stepLaw M
      let K := Λ κ
      |(∫ ω, score γ K t (T κ) ω ∂stepLaw K) - p| < 6 * ε ∧
      |(∫ ω, iid γ K t (T κ) ω ∂stepLaw K) - p| < 6 * ε ∧
      (stepLaw K).real {ω | size K ω (T κ ω) < m} < 3 * ε := by
  intro M
  let F := fun Y A ↦ iidTreeProb Y γ A
  have hf (Y A) : F Y A ∈ Set.Icc (0 : ℝ) 1 := iidTreeProb_mem Y γ A
  filter_upwards [good_comparison γ t h ht hε, eventually_gt_atTop 0] with i hi hi'
  have ht' := Metric.tendsto_nhds.mp (tendsto_test t i h hi' hf) ε hε
  filter_upwards [hi, ht'] with κ hκ hk
  obtain ⟨D, hD, hw⟩ := hκ
  let K := Λ κ
  let p := ∫ ω, prefixScore γ M t i ω ∂stepLaw M
  let q := ∫ ω, prefixScore γ K t i ω ∂stepLaw K
  have hq : |q - p| < ε := by rw [Real.dist_eq] at hk; exact hk
  have haux (U : Steps → ℝ) (hu : Measurable U) (hu' : ∀ ω, U ω ∈ Set.Icc (0 : ℝ) 1)
      (he : ∀ᵐ ω ∂stepLaw K, ω ∉ D → |U ω - prefixScore γ K t i ω| ≤ 2 * ε) :
      |(∫ ω, U ω ∂stepLaw K) - p| < 6 * ε := by
    have hc : |(∫ ω, U ω ∂stepLaw K) - q| ≤ 2 * ε + (stepLaw K).real D :=
      integral_compare hu (measurable_test K t i F) hu' (test_mem K t i hf) (by positivity) he
    exact (abs_sub_le _ q p).trans_lt (by unfold K at *; linarith)
  refine ⟨haux _ (measurable_sampleTreeProb K (h.measurable_samplingTime κ) t γ)
    (fun ω ↦ sampleTreeProb_mem γ _ _ _) (hw.mono fun _ hω a ↦ (hω a).2.2),
    haux _ (measurable_iid γ K t (h.measurable_samplingTime κ)) (fun ω ↦ iidTreeProb_mem _ _ _)
      (hw.mono fun _ hω a ↦ (hω a).2.1), ?_⟩
  refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hD
  filter_upwards [hw] with ω hω
  intro he
  by_contra hn
  exact (hω hn).1.not_gt he

private lemma intrinsic (h : IsGeneralizedLogistic Λ ρ T) (U : ℕ → ℝ≥0)
    (hu : ∀ i, 0 < U i) (hU : Tendsto U atTop atTop) :
    IsGeneralizedLogistic (fun _ _ ↦ ρ) ρ (fun i _ ↦ U i) := by
  let M := fun _ : ℕ ↦ ρ
  obtain ⟨C, hC, hΛ⟩ := h.secondMoment
  refine ⟨⟨C, hC, fun _ _ _ ↦ h.tsum_sq_mul_le hΛ⟩, h.growthRate_pos,
    ⟨id, tendsto_id, ?_⟩, (fun i _ ↦ hu i), (fun _ _ ↦ MeasurableSet.const _), ?_, ?_⟩
  · simp
  · intro u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU.eventually_gt_atTop u] with i hi
    simp [hi.not_ge]
  · refine ⟨1 / 2, by constructor <;> norm_num, growthRate ρ, h.growthRate_pos, ?_⟩
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i ↦ ?_)
    let P := fun n : ℕ ↦ n ≠ 0 ∧ growthRate ρ / (n : ℝ) ^ (1 / 2 : ℝ) ≤ growthRate ρ
    have hp (n) (hn : 0 < n) : P n :=
      ⟨hn.ne', div_le_self h.growthRate_pos.le
        (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n from hn)) (by norm_num))⟩
    refine Eq.trans ?_ (measure_congr (ae_through_jumps (L := M) (S := fun _ ↦ U i) P
      (h.intrinsic_nonexplosion {[]}))).symm
    rw [eq_comm, ← mem_ae_iff_prob_eq_one (measurableSet_through_jumps M measurable_const P)]
    exact h.ae_nonempty_intrinsic.mono fun ω hω k _ ↦ hp _ (hω k).card_pos

/-- Assume `IsGeneralizedLogistic Λ ρ T` and nondecreasing observation times `t`.
Suppose the mean probability of history `γ` for `m` draws with replacement under the
intrinsic law `stepLaw (fun _ ↦ ρ)` tends to `p` along positive deterministic sampling
times `U n` tending to infinity. The mean probability for `m` draws without replacement
at `T κ` under `stepLaw (Λ κ)`, conditioned on at least `m` individuals being available
then, also tends to `p` as `κ` tends to infinity. -/
theorem tendsto_of_intrinsic (h : IsGeneralizedLogistic Λ ρ T) (ht : Monotone t)
    {U : ℕ → ℝ≥0} (hu : ∀ n, 0 < U n) (hU : Tendsto U atTop atTop) {p : ℝ}
    (hlim : Tendsto (fun n ↦ ∫ ω, iidTreeProb (population (fun _ ↦ ρ) ω ∘ t) γ
      (population (fun _ ↦ ρ) ω (U n)) ∂stepLaw fun _ ↦ ρ) atTop (𝓝 p)) :
    Tendsto (fun κ ↦ ∫ ω, sampleTreeProb (population (Λ κ) ω) (T κ ω) t γ
        ∂(stepLaw (Λ κ))[|{ω | m ≤ size (Λ κ) ω (T κ ω)}]) atTop (𝓝 p) := by
  let M := fun _ : ℕ ↦ ρ
  let E := fun κ ↦ {ω | m ≤ size (Λ κ) ω (T κ ω)}
  let q := fun κ ↦ ∫ ω, score γ (Λ κ) t (T κ) ω ∂stepLaw (Λ κ)
  have hs := intrinsic h U hu hU
  have htq : Tendsto q atTop (𝓝 p) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have he : 0 < ε / 14 := by positivity
    obtain ⟨i, hi, hi'⟩ := ((comparison γ t h ht he).and (comparison γ t hs ht he)).exists
    obtain ⟨n, hn, hn'⟩ := (hi'.and (Metric.tendsto_nhds.mp hlim (ε / 14) he)).exists
    let b := ∫ ω, prefixScore γ M t i ω ∂stepLaw M
    let w := ∫ ω, iid γ M t (fun _ ↦ U n) ω ∂stepLaw M
    have hw : |w - b| < 6 * (ε / 14) := hn.2.1
    have hw' : |w - p| < ε / 14 := by rw [Real.dist_eq] at hn'; exact hn'
    filter_upwards [hi] with κ hκ
    have hb : |q κ - b| < 6 * (ε / 14) := hκ.1
    rw [Real.dist_eq]
    exact (abs_sub_le _ b _).trans_lt (by linarith [abs_sub_le b w p, abs_sub_comm b w])
  have hte : Tendsto (fun κ ↦ (stepLaw (Λ κ)).real (E κ)) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨i, hi⟩ := (comparison γ t h ht (show 0 < ε / 4 by positivity)).exists
    filter_upwards [hi] with κ hκ
    have hm : MeasurableSet (E κ) := (measurable_population (Λ κ) (h.measurable_samplingTime κ))
      (t := {A | m ≤ A.card}) MeasurableSet.of_discrete
    have hc : (stepLaw (Λ κ)).real (E κ)ᶜ < 3 * (ε / 4) := by
      simpa only [E, Set.compl_ofPred, not_le] using hκ.2.2
    rw [measureReal_compl hm, probReal_univ] at hc
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [measureReal_le_one (μ := stepLaw (Λ κ)) (s := E κ)]
  have hd := htq.div hte one_ne_zero
  rw [div_one] at hd
  refine hd.congr' (Eventually.of_forall fun κ ↦ ?_)
  change q κ / (stepLaw (Λ κ)).real (E κ) =
    ∫ ω, score γ (Λ κ) t (T κ) ω ∂(stepLaw (Λ κ))[|E κ]
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    inv_mul_eq_div, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · intro ω hw
    exact sampleTreeProb_of_lt _ _ _ _ (lt_of_not_ge hw)

end Sampling

end ProbabilityTheory.SizeDependentBranching
