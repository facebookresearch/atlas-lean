/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationModel

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Order.Filter.CountableSeparatingOn
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Topology.Instances.ENNReal.ENatENNReal

/-!
# The distance between first mutations when later mutations are fast

The limit law of `D_{j,k} / (α κ_{j+1})` when `μ_1 ≫ α / N^{(d+1)/d}`,
`μ_2 ≫ (N μ_1)^{d+1} / α^d` and `μ_2 ≪ μ_3 ≪ ⋯` (`tendsto_firstMutationDistance_fast`).

The proof follows a chain of events `p_1, p_2, …, p_k`. The event `p_1` is awaited on the whole
torus, on the time scale `θ_0 = 1 / (N μ_1)`; the event `p_{i+1}` is awaited in the ball that
grows from `p_i` at speed `α`, on the time scale `θ_i = κ_{i+1}`. A step succeeds when its first
event comes within a time `K θ_i` and is the only one for a further time
`ρ_i = K (θ_{i+1} + ⋯ + θ_{k-1})`, which is at least the time all later steps take together.

* `firstTime_firstSite_of_chain`, `abs_mutationDistance_sub_le`: if every step succeeds, the first
  type-`i` mutation is `p_i`, so that `D_{j,k}` differs from the distance between `p_j` and
  `p_{j+1}` by at most `α ρ_j`.
* `poisson_isolated`, `poisson_step_zero`, `poisson_step_succ`: the Mecke equation gives the
  probability that a step succeeds with its event within a given distance of the previous one. It
  is an explicit integral (`stepProb`) that does not depend on the previous event.
* `chain_bounds`: as the mutation processes are independent, the law of `D_{j,k}` is that of the
  distance in a single step, up to the probability that some step fails.
* The conditions on the rates give `θ_{i+1} / θ_i → 0`, hence `ρ_i / θ_i → 0`, and let the
  balls stay small compared with the torus. Letting `N → ∞` and then `K → ∞` gives the theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open EuclideanLaplacian (unitBallVolume)
open MathlibExt.Probability.PoissonPointProcess
open Domains.Biology.CancerGenomics.SpatialMutationModel

namespace WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

/-! ### Integer-valued measures -/

section Counting

variable {E : Type*} [MeasurableSpace E]

/- `m` takes values in `ℕ`, as a configuration of finitely many points does. -/
private def IsCounting (m : Measure E) : Prop :=
  ∀ B, MeasurableSet B → ∃ n : ℕ, m B = n

private theorem IsCounting.isFiniteMeasure {m : Measure E} (hm : IsCounting m) :
    IsFiniteMeasure m := by
  obtain ⟨n, hn⟩ := hm univ .univ
  exact ⟨by rw [hn]; exact ENNReal.natCast_lt_top n⟩

private theorem IsCounting.one_le {m : Measure E} (hm : IsCounting m) {B : Set E}
    (hB : MeasurableSet B) (h : m B ≠ 0) : 1 ≤ m B := by
  obtain ⟨n, hn⟩ := hm B hB
  rw [hn] at h ⊢
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h)

/- A set of positive mass contains an atom. -/
private theorem IsCounting.exists_atom [MeasurableSpace.CountablySeparated E] {m : Measure E}
    (hm : IsCounting m) {Q : Set E} (hQ : MeasurableSet Q) (h : m Q ≠ 0) :
    ∃ q ∈ Q, m {q} ≠ 0 := by
  classical
  -- `A` is a measurable subset of `Q` of least positive mass `n`.
  have hex : ∃ n : ℕ, n ≠ 0 ∧ ∃ A ⊆ Q, MeasurableSet A ∧ m A = n := by
    obtain ⟨n, hn⟩ := hm Q hQ
    exact ⟨n, by rintro rfl; exact h (by simpa using hn), Q, subset_rfl, hQ, hn⟩
  obtain ⟨h0, A, hAQ, hA, hAn⟩ := Nat.find_spec hex
  have hmin := fun j => Nat.find_min hex (m := j)
  set n := Nat.find hex
  have hAne : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [measure_empty] at hAn
    exact h0 (by exact_mod_cast hAn.symm)
  -- By minimality every measurable set or its complement is null in `A`.
  have hsep : ∀ U, MeasurableSet U → U ∈ ae (m.restrict A) ∨ Uᶜ ∈ ae (m.restrict A) := by
    intro U hU
    simp only [mem_ae_iff, compl_compl, Measure.restrict_apply hU, Measure.restrict_apply hU.compl]
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha⟩ := hm (U ∩ A) (hU.inter hA)
    obtain ⟨b, hb⟩ := hm (Uᶜ ∩ A) (hU.compl.inter hA)
    have hab : a + b = n := by
      have := measure_inter_add_sdiff (μ := m) A hU
      rw [inter_comm A U, sdiff_eq, inter_comm A Uᶜ, ha, hb, hAn] at this
      exact_mod_cast this
    have ha0 : a ≠ 0 := by rintro rfl; exact hcon.2 (by simpa using ha)
    have hb0 : b ≠ 0 := by rintro rfl; exact hcon.1 (by simpa using hb)
    exact hmin a (by omega) ⟨ha0, U ∩ A, inter_subset_right.trans hAQ, hU.inter hA, ha⟩
  have hAmem : A ∈ ae (m.restrict A) := by
    rw [mem_ae_iff, Measure.restrict_apply hA.compl, compl_inter_self, measure_empty]
  have : HasCountableSeparatingOn E MeasurableSet A :=
    HasCountableSeparatingOn.mono (fun _ => id) (subset_univ A)
  obtain ⟨a, haA, ha⟩ := exists_mem_singleton_mem_of_mem_of_nonempty_of_forall_separating
    MeasurableSet hAmem hAne hsep
  refine ⟨a, hAQ haA, fun h1 => h0 ?_⟩
  have h2 : m A ≤ m {a} + m.restrict A {a}ᶜ := by
    rw [← Measure.restrict_apply_univ A]
    exact (measure_univ_le_add_compl {a}).trans (add_le_add (Measure.restrict_le_self _) le_rfl)
  rw [h1, mem_ae_iff.1 ha, add_zero, hAn] at h2
  exact_mod_cast le_antisymm h2 zero_le

/- Almost every configuration of a Poisson point process takes values in `ℕ`. -/
private theorem ae_isCounting [MeasurableSpace.CountablyGenerated E] (ν : Measure E)
    [IsFiniteMeasure ν] : ∀ᵐ m ∂poissonPointProcess ν, IsCounting m := by
  -- It suffices to consider a countable algebra of sets that generates the σ-algebra.
  let 𝒜 := generateSetAlgebra (MeasurableSpace.countableGeneratingSet E)
  have halg : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace E› := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hmeas : ∀ B ∈ 𝒜, MeasurableSet B := fun B hB => by
    rw [← hgen]; exact MeasurableSpace.measurableSet_generateFrom hB
  have hall : ∀ᵐ m : Measure E ∂poissonPointProcess ν, ∀ B ∈ 𝒜, ∃ n : ℕ, m B = n := by
    refine (ae_ball_iff (countable_generateSetAlgebra
      MeasurableSpace.countable_countableGeneratingSet)).2 fun B hB => ?_
    refine ae_of_ae_map (f := fun m : Measure E => m B) (p := fun x => ∃ n : ℕ, x = (n : ℝ≥0∞))
      (Measure.measurable_coe (hmeas B hB)).aemeasurable ?_
    rw [map_apply_eq_poissonMeasure ν (hmeas B hB), ae_map_iff (by fun_prop)]
    · exact Eventually.of_forall fun n => ⟨n, rfl⟩
    · convert (countable_range ((↑) : ℕ → ℝ≥0∞)).measurableSet using 1
      ext x
      simp [eq_comm]
  filter_upwards [hall] with m hm
  obtain ⟨M, hM⟩ := hm univ halg.univ_mem
  have hlt : ∀ B : Set E, m B ≠ ∞ := fun B =>
    ne_top_of_le_ne_top (by rw [hM]; exact ENNReal.natCast_ne_top M) (measure_mono (subset_univ B))
  refine MeasurableSpace.induction_on_inter (C := fun B _ => ∃ n : ℕ, m B = n) hgen.symm
    (fun s hs t ht _ => halg.inter_mem hs ht) ⟨0, by simp⟩ hm ?_ ?_
  · rintro B hB ⟨n, hn⟩
    exact ⟨M - n, by rw [measure_compl hB (hlt B), hM, hn]; simp⟩
  · intro f hd hf hfn
    choose n hn using hfn
    have hs : HasSum (fun i => m (f i)) (m (⋃ i, f i)) := by
      rw [measure_iUnion hd hf]
      exact CompleteLattice.summable.hasSum
    obtain ⟨a, ha⟩ : m (⋃ i, f i) ∈ range ((↑) : ℕ∞ → ℝ≥0∞) := by
      refine ENat.isClosedEmbedding_toENNReal.isClosed_range.mem_of_tendsto hs
        (Eventually.of_forall fun s => ⟨((∑ i ∈ s, n i : ℕ) : ℕ∞), ?_⟩)
      rw [ENat.toENNReal_coe, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (hn i).symm
    lift a to ℕ using by rintro rfl; exact hlt _ (by rw [← ha]; simp)
    exact ⟨a, by rw [← ha]; simp⟩

/- The identity kernel on finite measures, extended by `0`. It is s-finite, so that evaluations
of a random measure on sets that depend measurably on a parameter are measurable. -/
private noncomputable def finPart : Kernel (Measure E) E where
  toFun m := if m univ < ∞ then m else 0
  measurable' := Measurable.ite (measurableSet_lt (Measure.measurable_coe .univ) measurable_const)
    measurable_id measurable_const

private theorem finPart_apply (m : Measure E) [IsFiniteMeasure m] : finPart m = m :=
  ite_eq_left (measure_lt_top m univ)

private instance instIsSFiniteKernelFinPart : IsSFiniteKernel (finPart (E := E)) := by
  have hmeas : Measurable fun m : Measure E => ⌊(m univ).toReal⌋₊ :=
    (Measure.measurable_coe .univ).ennreal_toReal.nat_floor
  -- the restriction to the measures of total mass in `[n, n + 1)`
  let κ : ℕ → Kernel (Measure E) E := fun n =>
    { toFun := fun m => if m univ < ∞ ∧ ⌊(m univ).toReal⌋₊ = n then m else 0
      measurable' := Measurable.ite ((measurableSet_lt (Measure.measurable_coe .univ)
        measurable_const).inter (hmeas (measurableSet_singleton n))) measurable_id
          measurable_const }
  have hκ : ∀ n m, κ n m = if m univ < ∞ ∧ ⌊(m univ).toReal⌋₊ = n then m else 0 := fun _ _ => rfl
  have hfin : ∀ n, IsFiniteKernel (κ n) := fun n => by
    refine ⟨⟨ENNReal.ofReal (n + 1), ENNReal.ofReal_lt_top, fun m => ?_⟩⟩
    rw [hκ]
    split_ifs with h
    · rw [← ENNReal.ofReal_toReal h.1.ne, ← h.2]
      exact ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one _).le
    · simp
  have hsum : finPart = Kernel.sum κ := by
    ext m s hs
    rw [Kernel.sum_apply' _ _ hs, tsum_eq_single ⌊(m univ).toReal⌋₊ fun j hj => by
      rw [hκ, ite_eq_right fun h => hj h.2.symm]; rfl, hκ]
    simp [finPart]
  rw [hsum]
  infer_instance

end Counting

/-! ### Isolated points of a random configuration -/

section Selection

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] {S R : Set (A × E)} {τ : E → ℝ}
  {ρ : ℝ}

/- Write `S_a` for the set of `q` with `(a, q) ∈ S`. For `x = (a, m)`, these are the points
`q ∈ S_a ∩ R_a` such that `m` has mass one on the part of `S_a` up to the time `τ q + ρ`. An atom
`q` of `m` with this property is the only one there. -/
private def isolated (S R : Set (A × E)) (τ : E → ℝ) (ρ : ℝ) (x : A × Measure E) : Set E :=
  {q | (x.1, q) ∈ S ∩ R ∧ finPart x.2 {z | (x.1, z) ∈ S ∧ τ z ≤ τ q + ρ} = 1}

private theorem measurableSet_isolated (hS : MeasurableSet S) (hR : MeasurableSet R)
    (hτ : Measurable τ) :
    MeasurableSet {y : (A × Measure E) × E | y.2 ∈ isolated S R τ ρ y.1} := by
  have h1 : Measurable fun y : (A × Measure E) × E =>
      finPart y.1.2 {z | (y.1.1, z) ∈ S ∧ τ z ≤ τ y.2 + ρ} := by
    refine Kernel.measurable_kernel_prodMk_left
      (κ := finPart.comap (fun y : (A × Measure E) × E => y.1.2) (by fun_prop))
      (t := {p : ((A × Measure E) × E) × E | (p.1.1.1, p.2) ∈ S ∧ τ p.2 ≤ τ p.1.2 + ρ}) ?_
    have h2 : Measurable fun p : ((A × Measure E) × E) × E => (p.1.1.1, p.2) := by fun_prop
    have h3 : Measurable fun p : ((A × Measure E) × E) × E => τ p.2 := by fun_prop
    have h4 : Measurable fun p : ((A × Measure E) × E) × E => τ p.1.2 + ρ := by fun_prop
    exact (h2 hS).inter (measurableSet_le h3 h4)
  exact (measurableSet_preimage (f := fun y : (A × Measure E) × E => (y.1.1, y.2))
    (by fun_prop) (hS.inter hR)).inter (h1 (measurableSet_singleton 1))

private theorem measurableSet_isolated_apply (hS : MeasurableSet S) (hR : MeasurableSet R)
    (hτ : Measurable τ) (x : A × Measure E) : MeasurableSet (isolated S R τ ρ x) :=
  measurableSet_preimage (f := fun q => (x, q)) (by fun_prop) (measurableSet_isolated hS hR hτ)

/- The event that there is an isolated point. -/
private theorem measurableSet_finPart_isolated_ne_zero (hS : MeasurableSet S)
    (hR : MeasurableSet R) (hτ : Measurable τ) :
    MeasurableSet {x : A × Measure E | finPart x.2 (isolated S R τ ρ x) ≠ 0} :=
  (Kernel.measurable_kernel_prodMk_left
    (κ := finPart.comap (fun x : A × Measure E => x.2) measurable_snd)
    (measurableSet_isolated (ρ := ρ) hS hR hτ) (measurableSet_singleton 0)).compl

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/- The isolated point, as the mean of `m` over `isolated`; it is `0` when there is none. -/
private noncomputable def pick (S R : Set (A × E)) (τ : E → ℝ) (ρ : ℝ) (x : A × Measure E) : E :=
  ∫ q in isolated S R τ ρ x, q ∂(finPart x.2)

omit [CompleteSpace E] in
private theorem measurable_pick (hS : MeasurableSet S) (hR : MeasurableSet R)
    (hτ : Measurable τ) : Measurable (pick (A := A) S R τ ρ) := by
  have h1 : StronglyMeasurable fun y : (A × Measure E) × E =>
      {y : (A × Measure E) × E | y.2 ∈ isolated S R τ ρ y.1}.indicator (fun y => y.2) y :=
    (measurable_snd.stronglyMeasurable).indicator (measurableSet_isolated hS hR hτ)
  have h2 := h1.integral_kernel_prod_right'
    (κ := finPart.comap (fun x : A × Measure E => x.2) measurable_snd)
  convert h2.measurable using 2 with x
  exact (integral_indicator (measurableSet_isolated_apply hS hR hτ x)).symm

omit [MeasurableSpace A] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem pick_eq_zero {x : A × Measure E} (h : finPart x.2 (isolated S R τ ρ x) = 0) :
    pick S R τ ρ x = 0 :=
  setIntegral_measure_zero _ h

omit [MeasurableSpace A] [NormedSpace ℝ E] [CompleteSpace E] in
/- An atom in `isolated` is the only atom of `S_a` up to its time plus `ρ`. -/
private theorem eq_of_mem_isolated {x : A × Measure E} (hx : IsCounting x.2) (hρ : 0 ≤ ρ) {q : E}
    (hq : q ∈ isolated S R τ ρ x) (hq0 : x.2 {q} ≠ 0) {z : E} (hz : (x.1, z) ∈ S)
    (hzq : τ z ≤ τ q + ρ) (hz0 : x.2 {z} ≠ 0) : z = q := by
  by_contra hne
  have hfin := hx.isFiniteMeasure
  have h1 := hq.2
  have h2 : ({z} ∪ {q} : Set E) ⊆ {z | (x.1, z) ∈ S ∧ τ z ≤ τ q + ρ} := by
    rintro y (rfl | rfl)
    exacts [⟨hz, hzq⟩, ⟨hq.1.1, by linarith⟩]
  have h3 := measure_mono (μ := x.2) h2
  rw [← finPart_apply x.2, h1, finPart_apply, measure_union (by simpa using hne)
    (measurableSet_singleton q)] at h3
  have h4 := (add_le_add (hx.one_le (measurableSet_singleton z) hz0)
    (hx.one_le (measurableSet_singleton q) hq0)).trans h3
  norm_num at h4

/- When `isolated` has positive mass, `pick` is its only atom, and has mass one. -/
private theorem pick_spec {x : A × Measure E} (hx : IsCounting x.2) (hS : MeasurableSet S)
    (hR : MeasurableSet R) (hτ : Measurable τ) (hρ : 0 ≤ ρ)
    (h : finPart x.2 (isolated S R τ ρ x) ≠ 0) :
    pick S R τ ρ x ∈ isolated S R τ ρ x ∧ x.2 {pick S R τ ρ x} = 1 ∧
      isolated S R τ ρ x =ᵐ[x.2] ({pick S R τ ρ x} : Set E) := by
  have hfin := hx.isFiniteMeasure
  have hI := measurableSet_isolated_apply (ρ := ρ) hS hR hτ x
  rw [finPart_apply] at h
  obtain ⟨q, hq, hq0⟩ := hx.exists_atom hI h
  have hq1 : x.2 {q} = 1 := by
    refine le_antisymm ?_ (hx.one_le (measurableSet_singleton q) hq0)
    rw [← hq.2, finPart_apply]
    exact measure_mono (singleton_subset_iff.2 ⟨hq.1.1, by linarith⟩)
  have h1 : x.2 (isolated S R τ ρ x \ {q}) = 0 := by
    by_contra h2
    obtain ⟨z, hz, hz0⟩ := hx.exists_atom (hI.diff (measurableSet_singleton q)) h2
    rcases le_total (τ z) (τ q) with h3 | h3
    · exact hz.2 (eq_of_mem_isolated hx hρ hq hq0 hz.1.1.1 (by linarith) hz0)
    · exact hz.2 (eq_of_mem_isolated hx hρ hz.1 hz0 hq.1.1 (by linarith) hq0).symm
  have hae : isolated S R τ ρ x =ᵐ[x.2] ({q} : Set E) := (ae_subset.2 h1).antisymm
    (ae_subset.2 (by rw [sdiff_eq_empty.2 (singleton_subset_iff.2 hq), measure_empty]))
  have h2 : pick S R τ ρ x = q := by
    rw [pick, finPart_apply, setIntegral_congr_set hae, integral_singleton, measureReal_def, hq1]
    simp
  rw [h2]
  exact ⟨hq, hq1, hae⟩

/- With the further restriction `R'`, the isolated point is still there exactly when it lies
in `R'`. -/
private theorem isolated_inter_ne_zero_iff {x : A × Measure E} (hx : IsCounting x.2)
    (hS : MeasurableSet S) (hR : MeasurableSet R) (hτ : Measurable τ) (hρ : 0 ≤ ρ)
    {R' : Set (A × E)} :
    finPart x.2 (isolated S (R ∩ R') τ ρ x) ≠ 0 ↔
      finPart x.2 (isolated S R τ ρ x) ≠ 0 ∧ (x.1, pick S R τ ρ x) ∈ R' := by
  have hfin := hx.isFiniteMeasure
  have hsub : isolated S (R ∩ R') τ ρ x = isolated S R τ ρ x ∩ {q | (x.1, q) ∈ R'} := by
    ext q
    simp only [isolated, mem_inter_iff, mem_ofPred_eq]
    tauto
  constructor
  · intro h
    have h1 : finPart x.2 (isolated S R τ ρ x) ≠ 0 := fun h0 =>
      h (measure_mono_null (hsub ▸ inter_subset_left) h0)
    obtain ⟨-, -, hae⟩ := pick_spec hx hS hR hτ hρ h1
    refine ⟨h1, by_contra fun h2 => h ?_⟩
    rw [finPart_apply]
    refine measure_mono_null (fun z hz => ?_) (ae_subset.1 hae.subset)
    rw [hsub] at hz
    exact ⟨hz.1, fun hzq => h2 (mem_singleton_iff.1 hzq ▸ hz.2)⟩
  · rintro ⟨h1, h2⟩ h0
    obtain ⟨h3, h4, -⟩ := pick_spec hx hS hR hτ hρ h1
    rw [finPart_apply] at h0
    refine one_ne_zero (h4.symm.trans (measure_mono_null (singleton_subset_iff.2 ?_) h0))
    rw [hsub]
    exact ⟨h3, h2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/- The void probabilities `P(η(B) = 0) = exp(-ν(B))`. -/
private theorem poisson_void (ν : Measure E) [IsFiniteMeasure ν] {B : Set E}
    (hB : MeasurableSet B) :
    poissonPointProcess ν {m | m B = 0} = ENNReal.ofReal (Real.exp (-ν.real B)) := by
  have h1 := congrArg (fun κ : Measure ℝ≥0∞ => κ {0}) (map_apply_eq_poissonMeasure ν hB)
  rw [Measure.map_apply (Measure.measurable_coe hB) (measurableSet_singleton 0),
    Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    show ((↑) : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} by ext n; simp, poissonMeasure_singleton] at h1
  refine h1.trans ?_
  simp [measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

/- The probability that a Poisson point process has an isolated point in `S_a ∩ R_a`. -/
private theorem poisson_isolated (ν : Measure E) [IsFiniteMeasure ν] (hS : MeasurableSet S)
    (hR : MeasurableSet R) (hτ : Measurable τ) (hρ : 0 ≤ ρ) (a : A) :
    poissonPointProcess ν {m | finPart m (isolated S R τ ρ (a, m)) ≠ 0} =
      ∫⁻ q in {q | (a, q) ∈ S ∩ R},
        ENNReal.ofReal (Real.exp (-ν.real {z | (a, z) ∈ S ∧ τ z ≤ τ q + ρ})) ∂ν := by
  have hmeas : MeasurableSet {m : Measure E | finPart m (isolated S R τ ρ (a, m)) ≠ 0} :=
    measurableSet_preimage (f := fun m => (a, m)) measurable_prodMk_left
      (measurableSet_finPart_isolated_ne_zero hS hR hτ)
  let h : E → Measure E → ℝ≥0∞ := fun q m => (isolated S R τ ρ (a, m)).indicator 1 q
  have hh : Measurable (Function.uncurry h) :=
    (measurable_one.indicator (measurableSet_isolated (ρ := ρ) hS hR hτ)).comp
      (f := fun y : E × Measure E => ((a, y.2), y.1)) (by fun_prop)
  calc poissonPointProcess ν {m | finPart m (isolated S R τ ρ (a, m)) ≠ 0}
      = ∫⁻ m, {m | finPart m (isolated S R τ ρ (a, m)) ≠ 0}.indicator 1 m
          ∂poissonPointProcess ν := (lintegral_indicator_one hmeas).symm
    _ = ∫⁻ m, ∫⁻ q, h q m ∂m ∂poissonPointProcess ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_isCounting ν] with m hm
      have hfin := hm.isFiniteMeasure
      rw [lintegral_indicator_one (measurableSet_isolated_apply hS hR hτ (a, m))]
      by_cases h0 : finPart m (isolated S R τ ρ (a, m)) = 0
      · rw [indicator_of_notMem (by simpa using h0)]
        rw [finPart_apply] at h0
        exact h0.symm
      · obtain ⟨-, h1, hae⟩ := pick_spec (x := (a, m)) hm hS hR hτ hρ h0
        rw [indicator_of_mem h0, measure_congr hae, h1, Pi.one_apply]
    _ = ∫⁻ q, ∫⁻ m, h q (m + Measure.dirac q) ∂poissonPointProcess ν ∂ν :=
      lintegral_lintegral_mecke ν hh
    _ = ∫⁻ q, {q | (a, q) ∈ S ∩ R}.indicator (fun q => ENNReal.ofReal
          (Real.exp (-ν.real {z | (a, z) ∈ S ∧ τ z ≤ τ q + ρ}))) q ∂ν := by
      refine lintegral_congr fun q => ?_
      by_cases hq : (a, q) ∈ S ∩ R
      · set V : Set E := {z | (a, z) ∈ S ∧ τ z ≤ τ q + ρ}
        have hV : MeasurableSet V := (measurableSet_preimage measurable_prodMk_left hS).inter
          (measurableSet_le hτ measurable_const)
        have hV0 : MeasurableSet {m : Measure E | m V = 0} :=
          Measure.measurable_coe hV (measurableSet_singleton 0)
        rw [indicator_of_mem (by exact hq), ← poisson_void ν hV, ← lintegral_indicator_one hV0]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_isCounting ν] with m hm
        have hfin := hm.isFiniteMeasure
        have hiff : q ∈ isolated S R τ ρ (a, m + Measure.dirac q) ↔ m V = 0 := by
          change (a, q) ∈ S ∩ R ∧ finPart (m + Measure.dirac q) V = 1 ↔ _
          rw [finPart_apply, add_apply, Measure.dirac_apply' _ hV,
            indicator_of_mem (show q ∈ V from ⟨hq.1, by linarith⟩)]
          simp [hq.1, hq.2]
        by_cases h0 : m ∈ {m : Measure E | m V = 0}
        · exact (indicator_of_mem (hiff.2 h0) (1 : E → ℝ≥0∞)).trans
            (indicator_of_mem h0 (1 : Measure E → ℝ≥0∞)).symm
        · exact (indicator_of_notMem (mt hiff.1 h0) _).trans (indicator_of_notMem h0 _).symm
      · rw [indicator_of_notMem (by exact hq)]
        refine (lintegral_congr fun m => ?_).trans lintegral_zero
        exact indicator_of_notMem (fun h1 : q ∈ isolated S R τ ρ (a, _) => hq h1.1) _
    _ = _ := lintegral_indicator (measurableSet_preimage measurable_prodMk_left (hS.inter hR)) _

end Selection

/-! ### Volumes on the torus -/

variable {d : ℕ}

private theorem measurableSet_cube (d : ℕ) (L : ℝ) : MeasurableSet (cube d L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem continuous_torusDist (L : ℝ) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => torusDist L p.1 p.2 := by
  simp only [torusDist_eq]
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
  exact (continuous_norm.comp ((AddCircle.continuous_mk' L).comp (by fun_prop))).pow 2

/- A ball of radius `r < L / 2` in the torus has the volume of a Euclidean ball. -/
private theorem volume_torusBall {L : ℝ} (hL : 0 < L) (y : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hrL : r < L / 2) :
    volume (cube d L ∩ {x | torusDist L x y ≤ r}) = ENNReal.ofReal (unitBallVolume d * r ^ d) := by
  have : Fact (0 < L) := ⟨hL⟩
  let π : (Fin d → ℝ) → (Fin d → AddCircle L) := fun x i => (x i : AddCircle L)
  let A : Set (Fin d → AddCircle L) := {u | √(∑ i, ‖u i - (y i : AddCircle L)‖ ^ 2) ≤ r}
  let B : (Fin d → ℝ) → Set (Fin d → ℝ) := fun a => univ.pi fun i => Ioc (a i) (a i + L)
  have hA : MeasurableSet A := measurableSet_le (Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_norm.comp
      ((continuous_apply i).sub continuous_const)).pow 2)).measurable measurable_const
  -- The ball can be measured in any cube of side `L`.
  have hB : ∀ a, volume (B a ∩ π ⁻¹' A) = (Measure.pi fun _ : Fin d => volume) A := fun a => by
    have hπ : MeasurePreserving π
        (Measure.pi fun i => (volume : Measure ℝ).restrict (Ioc (a i) (a i + L)))
        (Measure.pi fun _ => volume) :=
      measurePreserving_pi _ _ fun i => AddCircle.measurePreserving_mk L (a i)
    rw [← hπ.measure_preimage hA.nullMeasurableSet, ← Measure.restrict_pi_pi, ← volume_pi,
      Measure.restrict_apply (hπ.measurable hA), inter_comm]
  have hpre : {x : Fin d → ℝ | torusDist L x y ≤ r} = π ⁻¹' A := by
    ext x
    simp only [mem_ofPred_eq, torusDist_eq, mem_preimage, A, π, AddCircle.coe_sub]
  have h0 : cube d L =ᵐ[volume] B 0 := by
    simp only [cube, B, Pi.zero_apply, zero_add]
    exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  have h1 : B (fun i => y i - L / 2) ∩ π ⁻¹' A =
      WithLp.toLp 2 ⁻¹' Metric.closedBall (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) r := by
    have hnorm : ∀ x : Fin d → ℝ, (∀ i, |x i - y i| ≤ L / 2) → √(∑ i, ‖π x i - y i‖ ^ 2) =
        dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) := by
      intro x hx
      rw [EuclideanSpace.dist_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.dist_eq, ← (AddCircle.norm_coe_eq_abs_iff L hL.ne').2
        (by rw [abs_of_pos hL]; exact hx i), AddCircle.coe_sub]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_Ioc, Metric.mem_closedBall, A, B,
      mem_ofPred_eq]
    constructor
    · rintro ⟨h2, h3⟩
      rwa [← hnorm x fun i => abs_le.2 ⟨by linarith [(h2 i).1], by linarith [(h2 i).2]⟩]
    · intro h2
      have h3 : ∀ i, |x i - y i| < L / 2 := fun i => by
        refine lt_of_le_of_lt ?_ (h2.trans_lt hrL)
        rw [← Real.dist_eq]
        exact PiLp.dist_apply_le (WithLp.toLp 2 x) (WithLp.toLp 2 y) i
      refine ⟨fun i => ?_, by rwa [hnorm x fun i => (h3 i).le]⟩
      have := abs_lt.1 (h3 i)
      constructor <;> linarith
  rw [hpre, measure_congr (h0.inter .rfl), hB, ← hB fun i => y i - L / 2, h1,
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, Measure.addHaar_closedBall _ _ hr,
    finrank_euclideanSpace_fin, unitBallVolume, measureReal_def, mul_comm (ENNReal.toReal _),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/- Integration of a function of time over `B`, by the volumes of the sections of `B`. -/
private theorem setLIntegral_horizonIntensity {L c H : ℝ} {B : Set (SpaceTime d)}
    (hB : MeasurableSet B) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q in B, f q.2 ∂horizonIntensity d L c H =
      ∫⁻ s in Icc 0 H, ENNReal.ofReal c * volume (cube d L ∩ {x | (x, s) ∈ B}) * f s := by
  have hf' : Measurable fun q : SpaceTime d => f q.2 := hf.comp measurable_snd
  have h1 : (Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Ico 0 L)) =
      volume.restrict (cube d L) := (Measure.restrict_pi_pi _ _).symm
  have h2 : ∀ s : ℝ, ∫⁻ x in cube d L, B.indicator (fun q : SpaceTime d => f q.2) (x, s) =
      volume (cube d L ∩ {x | (x, s) ∈ B}) * f s := by
    intro s
    have h3 : MeasurableSet {x : Fin d → ℝ | (x, s) ∈ B} :=
      measurableSet_preimage measurable_prodMk_right hB
    rw [inter_comm, ← Measure.restrict_apply h3, mul_comm, ← lintegral_indicator_const h3]
    rfl
  rw [← lintegral_indicator hB, horizonIntensity, h1, lintegral_smul_measure,
    lintegral_prod_symm' _ (hf'.indicator hB)]
  simp only [h2, mul_assoc]
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-! ### The success probability of one step -/

/- For a Poisson process whose rate at time `t` is the volume `γ_e t^e` of a growing ball in
dimension `e`, spread evenly over the ball: the probability that the first point comes before time
`K`, lies within distance `s` of the centre and is the only one for a further time `δ`. -/
private noncomputable def stepProb (e : ℕ) (K δ s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..K, unitBallVolume e * min t s ^ e *
    Real.exp (-(unitBallVolume e * (t + δ) ^ (e + 1) / (e + 1)))

private theorem stepProb_nonneg (e : ℕ) {K δ s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) :
    0 ≤ stepProb e K δ s := by
  refine intervalIntegral.integral_nonneg hK fun t ht => ?_
  have h1 : 0 ≤ min t s := le_min ht.1 hs
  have h2 := unitBallVolume_pos e
  positivity

private theorem lintegral_Icc_ofReal {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ s ∈ Icc a b, 0 ≤ g s) :
    ∫⁻ s in Icc a b, ENNReal.ofReal (g s) = ENNReal.ofReal (∫ s in a..b, g s) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall h0))]

private theorem setLIntegral_Icc_eq {F G : ℝ → ℝ≥0∞} {a b H : ℝ} (hsub : Icc a b ⊆ Icc 0 H)
    (h1 : ∀ s ∈ Icc a b, F s = G s) (h2 : ∀ s ∈ Icc 0 H, s ∉ Icc a b → F s = 0) :
    ∫⁻ s in Icc 0 H, F s = ∫⁻ s in Icc a b, G s := by
  have h3 : ∫⁻ s in Icc 0 H, F s = ∫⁻ s in Icc 0 H, (Icc a b).indicator G s := by
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    by_cases h : s ∈ Icc a b
    · rw [indicator_of_mem h, h1 s h]
    · rw [indicator_of_notMem h, h2 s hs h]
  rw [h3, setLIntegral_indicator measurableSet_Icc, inter_eq_left.2 hsub]

/- The success probability of a step started at `p`, when the volumes of the sections of `S` and
`S ∩ R` at time `p.2 + t` are proportional to `γ_e t^e` and `γ_e min(t, r θ)^e`, and `θ` is the
matching time scale. -/
private theorem poisson_step {L c H : ℝ} {S R : Set (SpaceTime d × SpaceTime d)}
    (hS : MeasurableSet S) (hR : MeasurableSet R) {p : SpaceTime d} {e : ℕ} {l θ K δ r : ℝ}
    (hθ : 0 < θ) (hl : l * θ ^ (e + 1) = 1) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (hp0 : 0 ≤ p.2) (hH : p.2 + (K + δ) * θ ≤ H)
    (hSv : ∀ s ∈ Icc p.2 (p.2 + (K + δ) * θ),
      ENNReal.ofReal c * volume (cube d L ∩ {x | (p, x, s) ∈ S}) =
        ENNReal.ofReal (l * unitBallVolume e * (s - p.2) ^ e))
    (hS0 : ∀ s ∈ Ico 0 p.2, volume (cube d L ∩ {x | (p, x, s) ∈ S}) = 0)
    (hRv : ∀ s ∈ Icc p.2 (p.2 + K * θ),
      ENNReal.ofReal c * volume (cube d L ∩ {x | (p, x, s) ∈ S ∩ R}) =
        ENNReal.ofReal (l * unitBallVolume e * min (s - p.2) (r * θ) ^ e))
    (hRt : ∀ z, (p, z) ∈ R → z.2 ∈ Icc p.2 (p.2 + K * θ)) :
    poissonPointProcess (horizonIntensity d L c H)
        {m | finPart m (isolated S R Prod.snd (δ * θ) (p, m)) ≠ 0} =
      ENNReal.ofReal (stepProb e K δ r) := by
  have hl0 : 0 < l := by
    by_contra h
    nlinarith [not_lt.1 h, pow_pos hθ (e + 1)]
  have hγ := unitBallVolume_pos e
  have hSp : MeasurableSet {z | (p, z) ∈ S} := measurableSet_preimage measurable_prodMk_left hS
  have hRp : MeasurableSet {z | (p, z) ∈ S ∩ R} :=
    measurableSet_preimage measurable_prodMk_left (hS.inter hR)
  -- the intensity of `S` up to time `t`
  have hν : ∀ t ∈ Icc p.2 (p.2 + (K + δ) * θ),
      (horizonIntensity d L c H).real {z | (p, z) ∈ S ∧ z.2 ≤ t} =
        l * unitBallVolume e * (t - p.2) ^ (e + 1) / (e + 1) := by
    intro t ht
    have h0 : MeasurableSet {z : SpaceTime d | (p, z) ∈ S ∧ z.2 ≤ t} :=
      hSp.inter (measurableSet_le measurable_snd measurable_const)
    have h1 : horizonIntensity d L c H {z | (p, z) ∈ S ∧ z.2 ≤ t} =
        ∫⁻ q in {z | (p, z) ∈ S}, (Iic t).indicator 1 q.2 ∂horizonIntensity d L c H := by
      rw [← lintegral_indicator_one h0, ← lintegral_indicator hSp]
      refine lintegral_congr fun q => ?_
      by_cases h2 : (p, q) ∈ S <;> by_cases h3 : q.2 ≤ t <;> simp [indicator_apply, h2, h3]
    rw [measureReal_def, h1, setLIntegral_horizonIntensity hSp
      (measurable_one.indicator measurableSet_Iic), setLIntegral_Icc_eq (a := p.2) (b := t)
      (G := fun s => ENNReal.ofReal (l * unitBallVolume e * (s - p.2) ^ e))]
    · rw [lintegral_Icc_ofReal (by fun_prop) ht.1 fun s hs => by
        have := sub_nonneg.2 hs.1
        positivity]
      have h2 : ∫ s in p.2..t, l * unitBallVolume e * (s - p.2) ^ e =
          l * unitBallVolume e * (t - p.2) ^ (e + 1) / (e + 1) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x => x ^ e), integral_pow]
        simp
        ring
      rw [h2, ENNReal.toReal_ofReal]
      have := sub_nonneg.2 ht.1
      positivity
    · exact Icc_subset_Icc hp0 (ht.2.trans hH)
    · intro s hs
      rw [indicator_of_mem (by exact hs.2), Pi.one_apply, mul_one]
      exact hSv s ⟨hs.1, hs.2.trans ht.2⟩
    · intro s hs hs'
      rcases lt_or_ge s p.2 with h2 | h2
      · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (hS0 s ⟨hs.1, h2⟩)) _
      · rw [indicator_of_notMem fun h3 => hs' ⟨h2, h3⟩, mul_zero]
  let f : ℝ → ℝ := fun s =>
    Real.exp (-(l * unitBallVolume e * (s + δ * θ - p.2) ^ (e + 1) / (e + 1)))
  calc poissonPointProcess (horizonIntensity d L c H)
        {m | finPart m (isolated S R Prod.snd (δ * θ) (p, m)) ≠ 0}
      = ∫⁻ q in {q | (p, q) ∈ S ∩ R}, ENNReal.ofReal (Real.exp (-(horizonIntensity d L c H).real
          {z | (p, z) ∈ S ∧ z.2 ≤ q.2 + δ * θ})) ∂horizonIntensity d L c H :=
        poisson_isolated _ hS hR measurable_snd (by positivity) p
    _ = ∫⁻ q in {q | (p, q) ∈ S ∩ R}, ENNReal.ofReal (f q.2) ∂horizonIntensity d L c H := by
        refine setLIntegral_congr_fun hRp fun q hq => ?_
        have h1 := hRt q hq.2
        simp only [f]
        rw [hν (q.2 + δ * θ) ⟨by nlinarith [h1.1, mul_nonneg hδ hθ.le], by nlinarith [h1.2]⟩]
    _ = ∫⁻ s in Icc p.2 (p.2 + K * θ),
          ENNReal.ofReal (l * unitBallVolume e * min (s - p.2) (r * θ) ^ e * f s) := by
        rw [setLIntegral_horizonIntensity (f := fun s => ENNReal.ofReal (f s)) hRp (by fun_prop)]
        refine setLIntegral_Icc_eq (Icc_subset_Icc hp0 ?_) (fun s hs => ?_) fun s _ hs' => ?_
        · nlinarith [mul_nonneg hδ hθ.le]
        · have h1 : 0 ≤ min (s - p.2) (r * θ) := le_min (sub_nonneg.2 hs.1) (by positivity)
          rw [ENNReal.ofReal_mul (by positivity), ← hRv s hs]
          rfl
        · have h1 : cube d L ∩ {x | (x, s) ∈ {q | (p, q) ∈ S ∩ R}} = ∅ :=
            eq_empty_of_forall_notMem fun x hx => hs' (hRt _ hx.2.2)
          rw [h1, measure_empty, mul_zero, zero_mul]
    _ = ENNReal.ofReal (stepProb e K δ r) := by
        have hKθ : 0 ≤ K * θ := by positivity
        rw [lintegral_Icc_ofReal (by fun_prop) (by linarith) fun s hs => by
          have h1 : 0 ≤ min (s - p.2) (r * θ) := le_min (sub_nonneg.2 hs.1) (by positivity)
          positivity]
        have h1 := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := K) (c := θ)
          (d := p.2) (f := fun s => l * unitBallVolume e * min (s - p.2) (r * θ) ^ e * f s)
        rw [mul_zero, zero_add, add_comm (θ * K), mul_comm θ K] at h1
        rw [← h1, stepProb, ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        have h2 : min (θ * t + p.2 - p.2) (r * θ) = θ * min t r := by
          rw [add_sub_cancel_right, mul_comm r, mul_min_of_nonneg _ _ hθ.le]
        have h3 : l * unitBallVolume e * (θ * t + p.2 + δ * θ - p.2) ^ (e + 1) =
            unitBallVolume e * (t + δ) ^ (e + 1) := by
          rw [show θ * t + p.2 + δ * θ - p.2 = θ * (t + δ) by ring, mul_pow]
          linear_combination unitBallVolume e * (t + δ) ^ (e + 1) * hl
        simp only [f, h2, h3]
        rw [mul_pow]
        linear_combination unitBallVolume e * min t r ^ e *
          Real.exp (-(unitBallVolume e * (t + δ) ^ (e + 1) / (e + 1))) * hl

/- `(p, z) ∈ region d L a i` when the region of sites of type at least `i` founded by the event `p`
contains the site of `z` at its time: the whole torus for `i = 0`, and the ball that grows from `p`
at speed `a` for `i ≥ 1`. -/
private def region (d : ℕ) (L a : ℝ) : ℕ → Set (SpaceTime d × SpaceTime d)
  | 0 => {y | y.2.1 ∈ cube d L}
  | _ + 1 => {y | y.2.1 ∈ cube d L ∧ y.1.2 ≤ y.2.2 ∧
      torusDist L y.2.1 y.1.1 ≤ a * (y.2.2 - y.1.2)}

/- `(p, z) ∈ window d w` when `z` comes at most a time `w` after `p`. -/
private def window (d : ℕ) (w : ℝ) : Set (SpaceTime d × SpaceTime d) :=
  {y | y.1.2 ≤ y.2.2 ∧ y.2.2 ≤ y.1.2 + w}

/- `(p, z) ∈ near d L r` when the sites of `p` and `z` are within distance `r`. -/
private def near (d : ℕ) (L r : ℝ) : Set (SpaceTime d × SpaceTime d) :=
  {y | torusDist L y.2.1 y.1.1 ≤ r}

private theorem measurableSet_window (d : ℕ) (w : ℝ) : MeasurableSet (window d w) := by
  have h1 : Measurable fun y : SpaceTime d × SpaceTime d => y.1.2 := by fun_prop
  have h2 : Measurable fun y : SpaceTime d × SpaceTime d => y.2.2 := by fun_prop
  exact (measurableSet_le h1 h2).inter (measurableSet_le h2 (h1.add_const w))

private theorem measurable_torusDist_pair (d : ℕ) (L : ℝ) :
    Measurable fun y : SpaceTime d × SpaceTime d => torusDist L y.2.1 y.1.1 := by
  have h1 : Measurable fun y : SpaceTime d × SpaceTime d => (y.2.1, y.1.1) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)
  have h2 := (continuous_torusDist (d := d) L).measurable.comp h1
  exact h2

private theorem measurableSet_near (d : ℕ) (L r : ℝ) : MeasurableSet (near d L r) :=
  measurableSet_le (measurable_torusDist_pair d L) measurable_const

private theorem measurableSet_region (d : ℕ) (L a : ℝ) (i : ℕ) :
    MeasurableSet (region d L a i) := by
  have h1 : MeasurableSet {y : SpaceTime d × SpaceTime d | y.2.1 ∈ cube d L} :=
    (measurable_fst.comp measurable_snd) (measurableSet_cube d L)
  cases i with
  | zero => exact h1
  | succ i =>
    have h2 : Measurable fun y : SpaceTime d × SpaceTime d => y.1.2 := by fun_prop
    have h3 : Measurable fun y : SpaceTime d × SpaceTime d => y.2.2 := by fun_prop
    exact h1.inter ((measurableSet_le h2 h3).inter
      (measurableSet_le (measurable_torusDist_pair d L) ((h3.sub h2).const_mul a)))

/- The step awaiting the first mutation: its rate is constant, as in dimension `0`. -/
private theorem poisson_step_zero {L a c H θ K δ : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hθ : 0 < θ) (hl : c * L ^ d * θ = 1) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hH : (K + δ) * θ ≤ H) :
    poissonPointProcess (horizonIntensity d L c H)
        {m | finPart m (isolated (region d L a 0) (window d (K * θ)) Prod.snd (δ * θ) (0, m)) ≠ 0} =
      ENNReal.ofReal (stepProb 0 K δ K) := by
  have hγ : unitBallVolume 0 = 1 := by
    rw [unitBallVolume, volume_euclideanSpace_eq_dirac, measureReal_def,
      Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
      indicator_of_mem (Metric.mem_ball_self one_pos), Pi.one_apply, ENNReal.toReal_one]
  have hcube : volume (cube d L) = ENNReal.ofReal (L ^ d) := by
    rw [cube, volume_pi_pi]
    simp [ENNReal.ofReal_pow hL.le]
  refine poisson_step (measurableSet_region d L a 0) (measurableSet_window d _) (l := c * L ^ d)
    hθ (by simpa using hl) hK hδ hK le_rfl (by simpa using hH) (fun s _ => ?_)
    (fun s hs => absurd hs.2 (not_lt.2 hs.1)) (fun s hs => ?_) fun z hz => hz
  · have h1 : cube d L ∩ {x | ((0 : SpaceTime d), x, s) ∈ region d L a 0} = cube d L :=
      inter_self _
    rw [h1, hcube, hγ, ← ENNReal.ofReal_mul hc.le]
    simp
  · have h1 : cube d L ∩ {x | ((0 : SpaceTime d), x, s) ∈ region d L a 0 ∩ window d (K * θ)} =
        cube d L := inter_eq_left.2 fun x hx => ⟨hx, hs⟩
    rw [h1, hcube, hγ, ← ENNReal.ofReal_mul hc.le]
    simp

/- A later step, from any event `p`, with its event within distance `r` of `p` in units of
`a θ`. -/
private theorem poisson_step_succ {L a c H θ K δ r : ℝ} (i : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hθ : 0 < θ) (hl : c * a ^ d * θ ^ (d + 1) = 1) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    {p : SpaceTime d} (hp0 : 0 ≤ p.2) (hH : p.2 + (K + δ) * θ ≤ H)
    (hL : a * ((K + δ) * θ) < L / 2) :
    poissonPointProcess (horizonIntensity d L c H)
        {m | finPart m (isolated (region d L a (i + 1)) (window d (K * θ) ∩ near d L (r * (a * θ)))
          Prod.snd (δ * θ) (p, m)) ≠ 0} = ENNReal.ofReal (stepProb d K δ r) := by
  have hL0 : 0 < L := by nlinarith [mul_nonneg ha.le (mul_nonneg (add_nonneg hK hδ) hθ.le)]
  refine poisson_step (measurableSet_region d L a (i + 1))
    ((measurableSet_window d _).inter (measurableSet_near d L _)) (l := c * a ^ d) hθ hl hK hδ hr
    hp0 hH (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) fun z hz => hz.1
  · have h0 := sub_nonneg.2 hs.1
    have h1 : cube d L ∩ {x | (p, x, s) ∈ region d L a (i + 1)} =
        cube d L ∩ {x | torusDist L x p.1 ≤ a * (s - p.2)} := by
      ext x
      exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, h.1, hs.1, h.2⟩⟩
    rw [h1, volume_torusBall hL0 _ (by positivity) (by nlinarith [hs.2]),
      ← ENNReal.ofReal_mul hc.le]
    congr 1
    rw [mul_pow]
    ring
  · have h1 : cube d L ∩ {x | (p, x, s) ∈ region d L a (i + 1)} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => absurd hx.2.2.1 (not_le.2 hs.2)
    rw [h1, measure_empty]
  · have h1 : cube d L ∩ {x | (p, x, s) ∈
        region d L a (i + 1) ∩ (window d (K * θ) ∩ near d L (r * (a * θ)))} =
          cube d L ∩ {x | torusDist L x p.1 ≤ a * min (s - p.2) (r * θ)} := by
      ext x
      rw [mul_min_of_nonneg _ _ ha.le, mul_left_comm a r θ]
      refine ⟨fun h => ⟨h.1, le_min h.2.1.2.2 h.2.2.2⟩, fun ⟨hx, hr⟩ => ?_⟩
      have h2 : torusDist L x p.1 ≤ min (a * (s - p.2)) (r * (a * θ)) := hr
      exact ⟨hx, ⟨hx, hs.1, h2.trans (min_le_left _ _)⟩, hs, h2.trans (min_le_right _ _)⟩
    have h2 : 0 ≤ min (s - p.2) (r * θ) := le_min (sub_nonneg.2 hs.1) (by positivity)
    have h3 : min (s - p.2) (r * θ) ≤ (K + δ) * θ :=
      (min_le_left _ _).trans (by nlinarith [hs.2, mul_nonneg hδ hθ.le])
    rw [h1, volume_torusBall hL0 _ (by positivity) (by nlinarith), ← ENNReal.ofReal_mul hc.le]
    congr 1
    rw [mul_pow]
    ring

/-! ### First mutations along a chain of events -/

private theorem volume_torusBall_pos {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (y : Fin d → ℝ) :
    0 < volume (cube d L ∩ {x | torusDist L x y ≤ r}) := by
  have h1 : 0 < min r (L / 4) := lt_min hr (by positivity)
  have h2 : cube d L ∩ {x | torusDist L x y ≤ min r (L / 4)} ⊆
      cube d L ∩ {x | torusDist L x y ≤ r} :=
    fun x hx => ⟨hx.1, le_trans (b := min r (L / 4)) hx.2 (min_le_left _ _)⟩
  refine lt_of_lt_of_le ?_ (measure_mono h2)
  rw [volume_torusBall hL y h1.le (lt_of_le_of_lt (min_le_right _ _) (by linarith)),
    ENNReal.ofReal_pos]
  exact mul_pos (unitBallVolume_pos d) (pow_pos h1 d)

/- If `p 1, p 2, …, p k` are successive events, each in the region founded by the one before and
the only event of its type there up to the time of `p k`, then they are the first mutations. -/
private theorem firstTime_firstSite_of_chain (hd : 1 ≤ d) {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    {pts : ℕ → Set (SpaceTime d)} {p : ℕ → SpaceTime d} {k : ℕ} (h0 : 0 ≤ (p 0).2)
    (hp : ∀ i < k, p (i + 1) ∈ pts (i + 1) ∧ (p i, p (i + 1)) ∈ region d L a i ∧
      (p i).2 ≤ (p (i + 1)).2)
    (huniq : ∀ i < k, ∀ z ∈ pts (i + 1), (p i, z) ∈ region d L a i → z.2 ≤ (p k).2 →
      z = p (i + 1)) {i : ℕ} (hi : i < k) :
    firstTime L a pts (i + 1) = (p (i + 1)).2 ∧ firstSite L a pts (i + 1) = (p (i + 1)).1 := by
  have hmono : ∀ i j, i ≤ j → j ≤ k → (p i).2 ≤ (p j).2 := by
    intro i j hij hjk
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hp j (by omega)).2.2
  -- up to the time of `p k`, the sites of type at least `i` are those of the region of `p i`
  have hreg : ∀ i ≤ k, ∀ t ≤ (p k).2, ∀ x,
      x ∈ typeAtLeast L a pts i t ↔ (p i, x, t) ∈ region d L a i := by
    intro i
    induction i with
    | zero => exact fun _ t _ x => Iff.rfl
    | succ i ih =>
      intro hik t ht x
      constructor
      · rintro ⟨hx, q, hq, hqt, hqi, hxq⟩
        obtain rfl := huniq i (by omega) q hq ((ih (by omega) q.2 (hqt.trans ht) q.1).1 hqi)
          (hqt.trans ht)
        exact ⟨hx, hqt, hxq⟩
      · rintro ⟨hx, hqt, hxq⟩
        exact ⟨hx, p (i + 1), (hp i (by omega)).1, hqt,
          (ih (by omega) _ (hmono _ _ hik le_rfl) _).2 (hp i (by omega)).2.1, hxq⟩
  have hpk : (p (i + 1)).2 ≤ (p k).2 := hmono _ _ hi le_rfl
  have hmem : (p (i + 1)).1 ∈ typeAtLeast L a pts i (p (i + 1)).2 :=
    (hreg i hi.le _ hpk _).2 (hp i hi).2.1
  have hT : firstTime L a pts (i + 1) = (p (i + 1)).2 := by
    have h1 : {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L a pts (i + 1) t)} =
        Ioi (p (i + 1)).2 := by
      ext t
      constructor
      · rintro ⟨-, ht⟩
        by_contra h2
        have h3 : t ≤ (p (i + 1)).2 := not_lt.1 h2
        refine ht.ne' (measure_mono_null (t := cube d L ∩
          {x | torusDist L x (p (i + 1)).1 ≤ 0}) (fun x hx => ?_) ?_)
        · have h4 := (hreg (i + 1) hi t (h3.trans hpk) x).1 hx
          exact ⟨h4.1, h4.2.2.trans (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.2 h3))⟩
        · rw [volume_torusBall hL _ le_rfl (by positivity), zero_pow (by omega), mul_zero,
            ENNReal.ofReal_zero]
      · intro (ht : (p (i + 1)).2 < t)
        refine ⟨(h0.trans (hmono 0 (i + 1) (by omega) hi)).trans_lt ht, ?_⟩
        refine lt_of_lt_of_le (volume_torusBall_pos hL (mul_pos ha (sub_pos.2 ht))
          (p (i + 1)).1) (measure_mono fun x hx => ?_)
        exact ⟨hx.1, p (i + 1), (hp i hi).1, ht.le, hmem, hx.2⟩
    rw [firstTime, h1, csInf_Ioi]
  refine ⟨hT, ?_⟩
  have h1 : ∃ y, (y, firstTime L a pts (i + 1)) ∈ pts (i + 1) ∧
      y ∈ typeAtLeast L a pts (i + 1 - 1) (firstTime L a pts (i + 1)) := by
    rw [hT]
    exact ⟨(p (i + 1)).1, (hp i hi).1, hmem⟩
  have h2 := Classical.epsilon_spec h1
  change (firstSite L a pts (i + 1), _) ∈ _ ∧ firstSite L a pts (i + 1) ∈ _ at h2
  rw [hT, add_tsub_cancel_right] at h2
  exact congrArg Prod.fst (huniq i hi _ h2.1 ((hreg i hi.le _ hpk _).1 h2.2) hpk)

/-! ### The chain of isolated points -/

section Chain

/- The chain of a sequence of configurations: `chain … m (i + 1)` is the isolated point of `m i`
in the region founded by `chain … m i`, awaited for a time `w i` and alone for a time `ρ i`. -/
private noncomputable def chain (d : ℕ) (L a : ℝ) (w ρ : ℕ → ℝ)
    (m : ℕ → Measure (SpaceTime d)) : ℕ → SpaceTime d
  | 0 => 0
  | i + 1 => pick (region d L a i) (window d (w i)) Prod.snd (ρ i) (chain d L a w ρ m i, m i)

/- The step `i` of the chain succeeds: there is an isolated point. -/
private def Succeeds (d : ℕ) (L a : ℝ) (w ρ : ℕ → ℝ) (m : ℕ → Measure (SpaceTime d)) (i : ℕ) :
    Prop :=
  finPart (m i) (isolated (region d L a i) (window d (w i)) Prod.snd (ρ i)
    (chain d L a w ρ m i, m i)) ≠ 0

variable {L a : ℝ} {w ρ : ℕ → ℝ}

private theorem Succeeds.chain_spec {m : ℕ → Measure (SpaceTime d)} {i : ℕ}
    (hm : IsCounting (m i)) (hρ : 0 ≤ ρ i) (h : Succeeds d L a w ρ m i) :
    chain d L a w ρ m (i + 1) ∈ isolated (region d L a i) (window d (w i)) Prod.snd (ρ i)
      (chain d L a w ρ m i, m i) ∧ m i {chain d L a w ρ m (i + 1)} ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := pick_spec (x := (chain d L a w ρ m i, m i)) hm
    (measurableSet_region d L a i) (measurableSet_window d _) measurable_snd hρ h
  exact ⟨h1, by rw [chain, h2]; exact one_ne_zero⟩

private theorem chain_time {m : ℕ → Measure (SpaceTime d)} (hm : ∀ i, IsCounting (m i))
    (hw : ∀ i, 0 ≤ w i) (hρ : ∀ i, 0 ≤ ρ i) (i : ℕ) :
    0 ≤ (chain d L a w ρ m i).2 ∧ (chain d L a w ρ m i).2 ≤ ∑ l ∈ Finset.range i, w l := by
  induction i with
  | zero => simp [chain]
  | succ i ih =>
    by_cases h : Succeeds d L a w ρ m i
    · have h1 := (h.chain_spec (hm i) (hρ i)).1.1.2
      rw [Finset.sum_range_succ]
      exact ⟨ih.1.trans h1.1, h1.2.trans (by linarith [ih.2])⟩
    · have h1 : chain d L a w ρ m (i + 1) = 0 :=
        pick_eq_zero (x := (chain d L a w ρ m i, m i)) (not_not.1 h)
      rw [h1]
      exact ⟨le_rfl, Finset.sum_nonneg fun l _ => hw l⟩

/- If all steps succeed, the points of the chain are the first mutations, and `D_{j,k}` is close
to the distance between the `j`-th and the `(j + 1)`-th. -/
private theorem abs_mutationDistance_sub_le (hd : 1 ≤ d) (hL : 0 < L) (ha : 0 < a)
    {η m : ℕ → Measure (SpaceTime d)} {H : ℝ} {j k : ℕ} (hm : ∀ i, IsCounting (m i))
    (hmη : ∀ i, m i = (η (i + 1)).restrict {p | p.2 ≤ H}) (hw : ∀ i, 0 ≤ w i)
    (hρ : ∀ i, ρ i = ∑ l ∈ Finset.Ico (i + 1) k, w l) (hH : H = ∑ l ∈ Finset.range k, w l)
    (hs : ∀ i < k, Succeeds d L a w ρ m i) (hj : 1 ≤ j) (hjk : j < k) :
    |mutationDistance L a (fun i => atoms (η i)) j k -
      torusDist L (chain d L a w ρ m (j + 1)).1 (chain d L a w ρ m j).1| ≤ a * ρ j := by
  set p := chain d L a w ρ m with hp
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i => by rw [hρ]; exact Finset.sum_nonneg fun l _ => hw l
  have hspec := fun i (hi : i < k) => (hs i hi).chain_spec (hm i) (hρ0 i)
  -- time and distance along the chain
  have htime : ∀ i i', i ≤ i' → i' ≤ k → (p i').2 ≤ (p i).2 + ∑ l ∈ Finset.Ico i i', w l := by
    intro i i' hii' hi'
    induction i', hii' using Nat.le_induction with
    | base => simp
    | succ i' h ih =>
      rw [Finset.sum_Ico_succ_top h]
      linarith [ih (by omega), (hspec i' (by omega)).1.1.2.2]
  have hdist : ∀ i i', i ≤ i' → 1 ≤ i → i' ≤ k →
      torusDist L (p i').1 (p i).1 ≤ a * ∑ l ∈ Finset.Ico i i', w l := by
    intro i i' hii' hi1 hi'
    induction i', hii' using Nat.le_induction with
    | base => simp [torusDist]
    | succ i' h ih =>
      obtain ⟨n, rfl⟩ : ∃ n, i' = n + 1 := ⟨i' - 1, by omega⟩
      obtain ⟨⟨h1, h2⟩, -⟩ := (hspec (n + 1) (by omega)).1
      have h3 : a * ((p (n + 1 + 1)).2 - (p (n + 1)).2) ≤ a * w (n + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [h2.2]) ha.le
      rw [Finset.sum_Ico_succ_top h, mul_add]
      linarith [ih (by omega), h1.2.2,
        torusDist_triangle L (p (n + 1 + 1)).1 (p (n + 1)).1 (p i).1]
  have hpH : (p k).2 ≤ H := by
    have h1 := htime 0 k (Nat.zero_le _) le_rfl
    rw [hH, Finset.range_eq_Ico]
    simpa [hp, chain] using h1
  have hsite : ∀ i < k, firstSite L a (fun i => atoms (η i)) (i + 1) = (p (i + 1)).1 := by
    intro i hi
    refine (firstTime_firstSite_of_chain hd hL ha (k := k) (by simp [hp, chain])
      (fun i hi => ?_) (fun i hi z hz hzi hzk => ?_) hi).2
    · refine ⟨fun h0 => (hspec i hi).2 ?_, (hspec i hi).1.1.1, (hspec i hi).1.1.2.1⟩
      rw [hmη]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) zero_le
    · refine eq_of_mem_isolated (x := (p i, m i)) (hm i) (hρ0 i) (hspec i hi).1 (hspec i hi).2
        hzi (hzk.trans ?_) ?_
      · rw [hρ]
        exact htime (i + 1) k hi le_rfl
      · rw [hmη, Measure.restrict_apply (measurableSet_singleton z),
          inter_eq_left.2 (singleton_subset_iff.2 (hzk.trans hpH))]
        exact hz
  have h1 := hdist (j + 1) k hjk (by omega) le_rfl
  rw [← hρ] at h1
  have h2 := hsite (j - 1) (by omega)
  have h3 := hsite (k - 1) (by omega)
  rw [Nat.sub_add_cancel hj] at h2
  rw [Nat.sub_add_cancel (by omega)] at h3
  have hsymm : ∀ x y : Fin d → ℝ, torusDist L x y = torusDist L y x := fun x y => dist_comm _ _
  rw [mutationDistance, h2, h3, hsymm (p j).1, abs_le]
  have h4 := torusDist_triangle L (p (j + 1)).1 (p k).1 (p j).1
  have h5 := torusDist_triangle L (p k).1 (p (j + 1)).1 (p j).1
  rw [hsymm (p (j + 1)).1 (p k).1] at h4
  constructor <;> linarith

end Chain

/-! ### The law of the chain -/

section Law

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/- The `i`-th point of the chain depends only on the configurations before the `i`-th. -/
private theorem measurable_chain_iSup {L a : ℝ} {w ρ : ℕ → ℝ}
    {M : ℕ → Ω → Measure (SpaceTime d)} (i : ℕ) :
    @Measurable Ω (SpaceTime d) (⨆ l ∈ Iio i, MeasurableSpace.comap (M l) inferInstance) _
      fun ω => chain d L a w ρ (fun l => M l ω) i := by
  induction i with
  | zero => exact @measurable_const _ _ _ (_) _
  | succ i ih =>
    have h1 := ih.mono (biSup_mono (f := fun l => MeasurableSpace.comap (M l) inferInstance)
      fun l (hl : l < i) => (hl.trans (Nat.lt_succ_self i) : l < i + 1)) le_rfl
    have h2 : @Measurable Ω (Measure (SpaceTime d))
        (⨆ l ∈ Iio (i + 1), MeasurableSpace.comap (M l) inferInstance) _ (M i) :=
      (comap_measurable (M i)).mono (le_iSup₂ (f := fun l (_ : l ∈ Iio (i + 1)) =>
        MeasurableSpace.comap (M l) inferInstance) i (Nat.lt_succ_self i)) le_rfl
    exact (measurable_pick (measurableSet_region d L a i) (measurableSet_window d _)
      measurable_snd).comp (@Measurable.prodMk _ _ _ _ _ (_) _ _ h1 h2)

/- Let `T` be an event for the `i`-th point of the chain and the `i`-th configuration. If it has the
same probability `q` for almost every fixed value of the point, it has probability `q`. -/
private theorem measure_chain_eq {L a : ℝ} {w ρ : ℕ → ℝ} {M : ℕ → Ω → Measure (SpaceTime d)}
    (hM : ∀ i, Measurable (M i)) (hind : iIndepFun M P) {i : ℕ}
    {T : Set (SpaceTime d × Measure (SpaceTime d))} (hT : MeasurableSet T) {q : ℝ≥0∞}
    (h : ∀ᵐ ω ∂P, P.map (M i) {m | (chain d L a w ρ (fun l => M l ω) i, m) ∈ T} = q) :
    P {ω | (chain d L a w ρ (fun l => M l ω) i, M i ω) ∈ T} = q := by
  have hY : Measurable fun ω => chain d L a w ρ (fun l => M l ω) i :=
    (measurable_chain_iSup i).mono (iSup₂_le fun l _ => (hM l).comap_le) le_rfl
  have hindep : IndepFun (fun ω => chain d L a w ρ (fun l => M l ω) i) (M i) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (indep_iSup_of_disjoint (fun l => (hM l).comap_le) hind.iIndep (S := Iio i) (T := {i})
        (by simp)) (measurable_chain_iSup i).comap_le) ?_
    exact le_iSup₂ (f := fun l (_ : l ∈ ({i} : Set ℕ)) =>
      MeasurableSpace.comap (M l) inferInstance) i rfl
  have : IsProbabilityMeasure (P.map (M i)) :=
    (Measure.isProbabilityMeasure_map_iff (hM i).aemeasurable).2 inferInstance
  have h2 := Measure.map_apply (μ := P) (hY.prodMk (hM i)) hT
  rw [hindep.map_prod_eq_prod_map_map hY.aemeasurable (hM i).aemeasurable,
    Measure.prod_apply hT, lintegral_map (measurable_measure_prodMk_left hT) hY] at h2
  exact h2.symm.trans ((lintegral_congr_ae (g := fun _ => q) h).trans (by simp))

/- A mutation process of positive rate is almost everywhere measurable up to a horizon: otherwise
`Measure.map` would give it a Dirac mass as law, which charges the empty configuration with
probability `0` or `1`. -/
private theorem aemeasurable_restrict {L c H : ℝ} {η : Ω → Measure (SpaceTime d)}
    (hη : IsMutationProcess P L c η) (hL : 0 < L) (hc : 0 < c) (hH : 0 < H) :
    AEMeasurable (fun ω => (η ω).restrict {p | p.2 ≤ H}) P := by
  by_contra h
  have h1 := hη H
  have h2 := poisson_void (horizonIntensity d L c H) .univ
  have h3 : 0 < (horizonIntensity d L c H).real univ := by
    rw [measureReal_def, horizonIntensity, smul_apply, ← univ_prod_univ, Measure.prod_prod,
      Measure.pi_univ]
    refine ENNReal.toReal_pos ?_ ?_
    · simp [ENNReal.smul_def, hL, hc, hH]
    · simp [ENNReal.smul_def, ENNReal.mul_eq_top, ENNReal.pow_eq_top_iff]
  have h4 : MeasurableSet {m : Measure (SpaceTime d) | m univ = 0} :=
    Measure.measurable_coe .univ (measurableSet_singleton 0)
  rw [← h1, Measure.map_of_not_aemeasurable_of_ne_zero h (IsProbabilityMeasure.ne_zero P),
    Measure.dirac_apply' _ h4, indicator_apply] at h2
  split_ifs at h2
  · exact (ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 (by linarith))).ne h2.symm
  · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne h2

/- Measurable versions of independent mutation processes, up to a time horizon. -/
private theorem exists_measurable_version {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {c : ℕ → ℝ}
    (hc : ∀ i, 0 < c i) {η : ℕ → Ω → Measure (SpaceTime d)}
    (hη : ∀ i, IsMutationProcess P L (c i) (η i)) (hind : iIndepFun η P) :
    ∃ M : ℕ → Ω → Measure (SpaceTime d), (∀ i, Measurable (M i)) ∧ iIndepFun M P ∧
      (∀ i, P.map (M i) = poissonPointProcess (horizonIntensity d L (c i) H)) ∧
      ∀ᵐ ω ∂P, ∀ i, IsCounting (M i ω) ∧ M i ω = (η i ω).restrict {p | p.2 ≤ H} := by
  have hres : Measurable fun m : Measure (SpaceTime d) => m.restrict {p | p.2 ≤ H} := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.restrict_apply hs]
    exact Measure.measurable_coe (hs.inter (measurableSet_le measurable_snd measurable_const))
  have hae : ∀ i, AEMeasurable (fun ω => (η i ω).restrict {p | p.2 ≤ H}) P := fun i =>
    aemeasurable_restrict (hη i) hL (hc i) hH
  have hmap : ∀ i, P.map ((hae i).mk _) = poissonPointProcess (horizonIntensity d L (c i) H) :=
    fun i => (Measure.map_congr (hae i).ae_eq_mk.symm).trans (hη i H)
  refine ⟨fun i => (hae i).mk _, fun i => (hae i).measurable_mk,
    (hind.comp (fun _ m => m.restrict {p | p.2 ≤ H}) fun _ => hres).congr
      fun i => (hae i).ae_eq_mk, hmap, ae_all_iff.2 fun i => ?_⟩
  have h1 : ∀ᵐ m ∂P.map ((hae i).mk _), IsCounting m := by
    rw [hmap]
    exact ae_isCounting _
  filter_upwards [ae_of_ae_map (hae i).measurable_mk.aemeasurable h1, (hae i).ae_eq_mk]
    with ω h2 h3
  exact ⟨h2, h3.symm⟩

/- Bounds for the law of `D_{j,k}` on a torus of fixed size: up to the probability that some step
fails, it is the law `stepProb` of the distance in a single step, at a slightly different
distance. -/
private theorem chain_bounds (hd : 1 ≤ d) {L a : ℝ} (hL : 0 < L) (ha : 0 < a) {c : ℕ → ℝ}
    (hc : ∀ i, 0 < c i) {η : ℕ → Ω → Measure (SpaceTime d)}
    (hη : ∀ i, IsMutationProcess P L (c i) (η (i + 1))) (hind : iIndepFun (fun i => η (i + 1)) P)
    {θ δ : ℕ → ℝ} {K r : ℝ} {j k : ℕ} (hK : 0 < K) (hr : 0 ≤ r) (hθ : ∀ i, 0 < θ i)
    (hl0 : c 0 * L ^ d * θ 0 = 1) (hl : ∀ i, 1 ≤ i → c i * a ^ d * θ i ^ (d + 1) = 1)
    (hδ : ∀ i, δ i * θ i = ∑ l ∈ Finset.Ico (i + 1) k, K * θ l)
    (hsmall : ∀ i, 1 ≤ i → i < k → a * ((K + δ i) * θ i) < L / 2) (hj : 1 ≤ j) (hjk : j < k) :
    stepProb d K (δ j) r - ∑ i ∈ Finset.range k, (1 - stepProb (if i = 0 then 0 else d) K (δ i) K)
        ≤ P.real {ω | mutationDistance L a (fun i => atoms (η i ω)) j k ≤ (r + δ j) * (a * θ j)} ∧
      P.real {ω | mutationDistance L a (fun i => atoms (η i ω)) j k ≤ (r - δ j) * (a * θ j)} ≤
        stepProb d K (δ j) r +
          ∑ i ∈ Finset.range k, (1 - stepProb (if i = 0 then 0 else d) K (δ i) K) := by
  set w : ℕ → ℝ := fun i => K * θ i with hw
  set ρ : ℕ → ℝ := fun i => δ i * θ i with hρ
  set H : ℝ := ∑ l ∈ Finset.range k, w l with hH
  have hw0 : ∀ i, 0 ≤ w i := fun i => mul_nonneg hK.le (hθ i).le
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i => (Finset.sum_nonneg fun l _ => hw0 l).trans_eq (hδ i).symm
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => nonneg_of_mul_nonneg_left (hρ0 i) (hθ i)
  have hHsum : ∀ i < k, ∑ l ∈ Finset.range i, w l + (K + δ i) * θ i = H := fun i hi => by
    rw [hH, ← Finset.sum_range_add_sum_Ico w (Nat.succ_le_of_lt hi), Finset.sum_range_succ,
      add_mul, hδ]
    ring
  obtain ⟨M, hM, hMind, hMlaw, hMae⟩ := exists_measurable_version hL (Finset.sum_pos
    (fun l _ => mul_pos hK (hθ l)) ⟨0, Finset.mem_range.2 (by omega)⟩ : 0 < H) hc hη hind
  let p : Ω → ℕ → SpaceTime d := fun ω => chain d L a w ρ fun l => M l ω
  -- A step `i ≥ 1` succeeds within distance `r`, in units of `a θ_i`, with probability `stepProb`.
  have hnear : ∀ i, 1 ≤ i → i < k → ∀ r, 0 ≤ r → P {ω | Succeeds d L a w ρ (fun l => M l ω) i ∧
      (p ω i, p ω (i + 1)) ∈ near d L (r * (a * θ i))} =
        ENNReal.ofReal (stepProb d K (δ i) r) := by
    intro i hi1 hik r hr
    refine (measure_congr ?_).trans (measure_chain_eq (L := L) (a := a) (w := w) (ρ := ρ) hM hMind
      (measurableSet_finPart_isolated_ne_zero (ρ := ρ i) (measurableSet_region d L a i)
        ((measurableSet_window d (w i)).inter (measurableSet_near d L (r * (a * θ i))))
        measurable_snd) (i := i) ?_)
    · filter_upwards [hMae] with ω hω
      exact (isolated_inter_ne_zero_iff (x := (p ω i, M i ω)) (hω i).1
        (measurableSet_region d L a i) (measurableSet_window d _) measurable_snd (hρ0 i)).symm
    · filter_upwards [hMae] with ω hω
      obtain ⟨h1, h2⟩ := chain_time (L := L) (a := a) (fun l => (hω l).1) hw0 hρ0 i
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      rw [hMlaw]
      exact poisson_step_succ n ha (hc _) (hθ _) (hl _ hi1) hK.le (hδ0 _) hr h1
        (by linarith [hHsum _ hik]) (hsmall _ hi1 hik)
  have hstep : ∀ i < k, P.real {ω | Succeeds d L a w ρ (fun l => M l ω) i} =
      stepProb (if i = 0 then 0 else d) K (δ i) K := by
    intro i hik
    refine (congrArg ENNReal.toReal ?_).trans
      (ENNReal.toReal_ofReal (stepProb_nonneg _ hK.le hK.le))
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · refine measure_chain_eq (L := L) (a := a) (w := w) (ρ := ρ) hM hMind
        (measurableSet_finPart_isolated_ne_zero (ρ := ρ 0) (measurableSet_region d L a 0)
          (measurableSet_window d (w 0)) measurable_snd) (i := 0) (Eventually.of_forall fun ω => ?_)
      have h1 := hHsum 0 hik
      rw [Finset.sum_range_zero, zero_add] at h1
      rw [hMlaw]
      exact poisson_step_zero hL (hc 0) (hθ 0) hl0 hK.le (hδ0 0) h1.le
    · rw [ite_eq_right (by omega), ← hnear i hi1 hik K hK.le]
      refine measure_congr ?_
      filter_upwards [hMae] with ω hω
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      obtain ⟨h1, h2⟩ := (h.chain_spec (hω _).1 (hρ0 _)).1.1
      refine h1.2.2.trans ?_
      nlinarith [h2.2]
  have hmeas : ∀ i, MeasurableSet {ω | Succeeds d L a w ρ (fun l => M l ω) i} := fun i =>
    measurableSet_preimage ((((measurable_chain_iSup i).mono
      (iSup₂_le fun l _ => (hM l).comap_le) le_rfl)).prodMk (hM i))
      (measurableSet_finPart_isolated_ne_zero (measurableSet_region d L a i)
        (measurableSet_window d _) measurable_snd)
  -- the event that some step fails
  let bad : Set Ω := ⋃ i ∈ Finset.range k, {ω | Succeeds d L a w ρ (fun l => M l ω) i}ᶜ
  have hbad : P.real bad ≤
      ∑ i ∈ Finset.range k, (1 - stepProb (if i = 0 then 0 else d) K (δ i) K) := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [probReal_compl_eq_one_sub (hmeas i), hstep i (Finset.mem_range.1 hi)]
  have hdist : ∀ᵐ ω ∂P, ω ∉ bad → Succeeds d L a w ρ (fun l => M l ω) j ∧
      |mutationDistance L a (fun i => atoms (η i ω)) j k -
        torusDist L (p ω (j + 1)).1 (p ω j).1| ≤ δ j * (a * θ j) := by
    filter_upwards [hMae] with ω hω hωb
    have h1 : ∀ i < k, Succeeds d L a w ρ (fun l => M l ω) i := by simpa [bad] using hωb
    refine ⟨h1 j hjk, (abs_mutationDistance_sub_le hd hL ha (η := fun i => η i ω)
      (fun i => (hω i).1) (fun i => (hω i).2) hw0 hδ rfl h1 hj hjk).trans_eq
        (mul_left_comm _ _ _)⟩
  have hnearj : P.real {ω | Succeeds d L a w ρ (fun l => M l ω) j ∧
      (p ω j, p ω (j + 1)) ∈ near d L (r * (a * θ j))} = stepProb d K (δ j) r := by
    rw [measureReal_def, hnear j hj hjk r hr, ENNReal.toReal_ofReal (stepProb_nonneg _ hK.le hr)]
  rw [← hnearj, sub_le_iff_le_add]
  constructor
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      ((measureReal_union_le _ bad).trans (add_le_add le_rfl hbad))
    filter_upwards [hdist] with ω hω h1
    by_cases hωb : ω ∈ bad
    · exact Or.inr hωb
    · have h2 : torusDist L (p ω (j + 1)).1 (p ω j).1 ≤ r * (a * θ j) := h1.2
      refine Or.inl (?_ : _ ≤ _)
      linarith [(abs_le.1 (hω hωb).2).2]
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      ((measureReal_union_le _ bad).trans (add_le_add le_rfl hbad))
    filter_upwards [hdist] with ω hω h1
    by_cases hωb : ω ∈ bad
    · exact Or.inr hωb
    · have h2 : mutationDistance L a (fun i => atoms (η i ω)) j k ≤ (r - δ j) * (a * θ j) := h1
      refine Or.inl ⟨(hω hωb).1, (?_ : _ ≤ _)⟩
      linarith [(abs_le.1 (hω hωb).2).1]

end Law

/-! ### Limits -/

private theorem continuous_stepProb (e : ℕ) (K : ℝ) :
    Continuous fun x : ℝ × ℝ => stepProb e K x.1 x.2 := by
  unfold stepProb
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 K
  fun_prop

private theorem tendsto_stepProb (e : ℕ) (K : ℝ) {u v : ℕ → ℝ} {s : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun N => stepProb e K (u N) (v N)) atTop (𝓝 (stepProb e K 0 s)) :=
  ((continuous_stepProb e K).tendsto (0, s)).comp (hu.prodMk_nhds hv)

private theorem integrableOn_density (e : ℕ) :
    IntegrableOn (fun t : ℝ => unitBallVolume e * t ^ e *
      Real.exp (-(unitBallVolume e * t ^ (e + 1) / (e + 1)))) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [integral_radiusDensity]; exact one_ne_zero)

/- With `δ = 0`, `stepProb` tends to the limit law as the time window grows. -/
private theorem tendsto_stepProb_radiusCDF (e : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun K => stepProb e K 0 s) atTop (𝓝 (radiusCDF e s)) := by
  have h1 : IntegrableOn (fun t : ℝ => unitBallVolume e * min t s ^ e *
      Real.exp (-(unitBallVolume e * t ^ (e + 1) / (e + 1)))) (Ioi 0) := by
    refine (integrableOn_density e).mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have h2 : 0 ≤ min t s := le_min (le_of_lt ht) hs
    have h3 := unitBallVolume_pos e
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact min_le_left _ _
  refine (intervalIntegral_tendsto_integral_Ioi (b := fun K : ℝ => K) 0 h1 tendsto_id).congr
    fun K => ?_
  simp only [stepProb, add_zero]

/- With `δ = 0`, the success probability of a step tends to `1` as the time window grows. -/
private theorem tendsto_stepProb_one (e : ℕ) :
    Tendsto (fun K => stepProb e K 0 K) atTop (𝓝 1) := by
  rw [← integral_radiusDensity e]
  refine (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_density e) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with K hK
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [id, uIcc_of_le hK] at ht
  simp only [min_eq_left ht.2, add_zero]

/- A squeeze with bounds that depend on a second parameter `K → ∞`. -/
private theorem tendsto_of_bounds {u : ℕ → ℝ} {F : ℝ} {lo hi : ℝ → ℕ → ℝ} {Lo Hi : ℝ → ℝ}
    (h : ∀ K, 0 < K → ∀ᶠ N in atTop, lo K N ≤ u N ∧ u N ≤ hi K N)
    (hlo : ∀ K, 0 < K → Tendsto (lo K) atTop (𝓝 (Lo K)))
    (hhi : ∀ K, 0 < K → Tendsto (hi K) atTop (𝓝 (Hi K)))
    (hLo : Tendsto Lo atTop (𝓝 F)) (hHi : Tendsto Hi atTop (𝓝 F)) : Tendsto u atTop (𝓝 F) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨K, hK, hK0⟩ := ((hLo.eventually (lt_mem_nhds hb)).and (eventually_gt_atTop 0)).exists
    filter_upwards [h K hK0, (hlo K hK0).eventually (lt_mem_nhds hK)] with N h1 h2
    exact h2.trans_le h1.1
  · obtain ⟨K, hK, hK0⟩ := ((hHi.eventually (gt_mem_nhds hb)).and (eventually_gt_atTop 0)).exists
    filter_upwards [h K hK0, (hhi K hK0).eventually (gt_mem_nhds hK)] with N h1 h2
    exact h1.2.trans_lt h2

/-! ### Time scales -/

private theorem torusSide_pow {N : ℕ} (hd : 1 ≤ d) : torusSide d N ^ d = N := by
  rw [torusSide, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
    inv_mul_cancel₀ (by exact_mod_cast (by omega : d ≠ 0)), Real.rpow_one]

variable {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ}

private theorem kappa_pow {i N : ℕ} (hα : 0 < α N) (hμ : 0 < μ N i) :
    μ N i * α N ^ d * kappa d α μ i N ^ (d + 1) = 1 := by
  have hc : 0 < μ N i * α N ^ d := by positivity
  rw [kappa, neg_div, one_div, Real.rpow_neg hc.le, inv_pow, ← Nat.cast_add_one,
    Real.rpow_inv_natCast_pow hc.le (Nat.succ_ne_zero d), mul_inv_cancel₀ hc.ne']

private theorem kappa_pos {i N : ℕ} (hα : 0 < α N) (hμ : 0 < μ N i) : 0 < kappa d α μ i N :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem tendsto_zero_of_pow {x : ℕ → ℝ} (n : ℕ) (hx : ∀ N, 0 ≤ x N)
    (h : Tendsto (fun N => x N ^ (n + 1)) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have h1 := h.rpow_const (p := ((n + 1 : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at h1
  exact h1.congr fun N => Real.pow_rpow_inv_natCast (hx N) (Nat.succ_ne_zero n)

/- The time scale of the `i`-th step: `1 / (N μ_1)` for the first mutation, `κ_{i+1}` later. -/
private noncomputable def scale (d : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ) (N i : ℕ) : ℝ :=
  if i = 0 then ((N : ℝ) * μ N 1)⁻¹ else kappa d α μ (i + 1) N

private theorem scale_pos (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) {N : ℕ}
    (hN : 0 < N) (i : ℕ) : 0 < scale d α μ N i := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [scale]
  split_ifs
  · have := hμ N 1 le_rfl
    positivity
  · exact kappa_pos (hα N) (hμ N _ (by omega))

/- Each step is much faster than the one before. -/
private theorem tendsto_scale_succ_div (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hsep : ∀ i, 2 ≤ i → MuchLess (fun N => μ N i) (fun N => μ N (i + 1)))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) (i : ℕ) :
    Tendsto (fun N => scale d α μ N (i + 1) / scale d α μ N i) atTop (𝓝 0) := by
  have hnn : ∀ N i, 0 ≤ scale d α μ N i := fun N i => by
    rw [scale]
    split_ifs
    · have := hμ N 1 le_rfl
      positivity
    · exact (kappa_pos (hα N) (hμ N _ (by omega))).le
  refine tendsto_zero_of_pow d (fun N => div_nonneg (hnn N _) (hnn N _)) ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine hsweep.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 := hμ N 1 le_rfl
    have h3 := hμ N 2 (by omega)
    have h4 := hα N
    have h5 := kappa_pow (d := d) (i := 2) h4 h3
    have h6 : 0 < ((N : ℝ) * μ N 1) ^ (d + 1) := by positivity
    simp only [Pi.inv_apply, scale, sweepThreshold, zero_add, one_ne_zero, ite_false, ite_true,
      Nat.reduceAdd]
    rw [div_inv_eq_mul, mul_pow, inv_div, div_div, div_eq_iff (by positivity)]
    linear_combination -((N : ℝ) * μ N 1) ^ (d + 1) * h5
  · refine (hsep (i + 1) (by omega)).congr fun N => ?_
    have h1 := kappa_pow (d := d) (hα N) (hμ N (i + 1) (by omega))
    have h2 := kappa_pow (d := d) (hα N) (hμ N (i + 1 + 1) (by omega))
    have h3 := hα N
    have h4 := hμ N (i + 1) (by omega)
    have h5 := hμ N (i + 1 + 1) (by omega)
    have h6 := kappa_pos (d := d) h3 h4
    rw [scale, scale, ite_eq_right (by omega), ite_eq_right (by omega), div_pow,
      div_eq_div_iff h5.ne' (by positivity)]
    exact mul_left_cancel₀ (pow_pos h3 d).ne' (by linear_combination h1 - h2)

private theorem tendsto_scale_div (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hsep : ∀ i, 2 ≤ i → MuchLess (fun N => μ N i) (fun N => μ N (i + 1)))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) {i l : ℕ} (hil : i < l) :
    Tendsto (fun N => scale d α μ N l / scale d α μ N i) atTop (𝓝 0) := by
  induction l, hil using Nat.le_induction with
  | base => exact tendsto_scale_succ_div hα hμ hsep hsweep i
  | succ l hl ih =>
    have h1 := (tendsto_scale_succ_div hα hμ hsep hsweep l).mul ih
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_mul_div_cancel₀ (scale_pos hα hμ hN l).ne'

/- A ball growing for a time of order `scale … i`, `i ≥ 1`, stays small compared with the torus. -/
private theorem tendsto_mul_scale_div (hd : 1 ≤ d) (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hsep : ∀ i, 2 ≤ i → MuchLess (fun N => μ N i) (fun N => μ N (i + 1)))
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun N => α N * scale d α μ N i / torusSide d N) atTop (𝓝 0) := by
  have h1 := hfill.inv_tendsto_atTop.mul (tendsto_scale_div hα hμ hsep hsweep (i := 0) hi)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h2 : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 := hμ N 1 le_rfl
  have h4 := hα N
  have h5 : (N : ℝ) ^ (((d : ℝ) + 1) / d) = N * torusSide d N := by
    have h6 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [torusSide, add_div, div_self h6, Real.rpow_add h2, Real.rpow_one, one_div]
  have h6 : 0 < torusSide d N := Real.rpow_pos_of_pos h2 _
  have h7 : scale d α μ N 0 = ((N : ℝ) * μ N 1)⁻¹ := by simp [scale]
  simp only [Pi.inv_apply, fillingThreshold]
  rw [h5, h7]
  field_simp

/-- **Distance between first mutations when later mutations are fast** (Theorem 5 of the
source). Let `d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a
spatial mutation model under the probability measure `P` (`IsSpatialMutationModel`) whose rates
increase asymptotically (`AsympIncreasing`, equation (2)), let `μ_2 ≪ μ_3 ≪ μ_4 ≪ ⋯`
(equation (10)), and let `μ_1 ≫ α / N^{(d+1)/d}` and `μ_2 ≫ (N μ_1)^{d+1} / α^d`. Let
`1 ≤ j < k`. Then for every `s > 0`, `P(D_{j,k} / (α κ_{j+1}) ≤ s)` converges to
`∫_0^∞ γ_d min(t, s)^d exp(-γ_d t^{d+1} / (d+1)) dt` (`radiusCDF`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 5. -/
theorem tendsto_firstMutationDistance_fast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ)
    (hsep : ∀ i, 2 ≤ i → MuchLess (fun N => μ N i) (fun N => μ N (i + 1)))
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) {j k : ℕ} (hj : 1 ≤ j)
    (hjk : j < k) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N => P.real {ω | firstMutationDistance α η N j k ω /
      (α N * kappa d α μ (j + 1) N) ≤ s}) atTop (𝓝 (radiusCDF d s)) := by
  -- `hinc` is not needed: it follows from the other conditions on the rates.
  have _ := hinc
  -- the further time for which the event of the step `i` must be alone, in units of `scale … i`
  let δ : ℝ → ℕ → ℕ → ℝ := fun K N i =>
    (∑ l ∈ Finset.Ico (i + 1) k, K * scale d α μ N l) / scale d α μ N i
  have hδ : ∀ K i, Tendsto (fun N => δ K N i) atTop (𝓝 0) := by
    intro K i
    have h1 : Tendsto (fun N => ∑ l ∈ Finset.Ico (i + 1) k,
        K * (scale d α μ N l / scale d α μ N i)) atTop (𝓝 (∑ l ∈ Finset.Ico (i + 1) k, K * 0)) :=
      tendsto_finsetSum _ fun l hl =>
        (tendsto_scale_div hα hμ hsep hsweep (Finset.mem_Ico.1 hl).1).const_mul K
    simp only [mul_zero, Finset.sum_const_zero] at h1
    refine h1.congr fun N => ?_
    simp only [δ, Finset.sum_div, mul_div_assoc]
  let dim : ℕ → ℕ := fun i => if i = 0 then 0 else d
  let err : ℝ → ℕ → ℝ := fun K N =>
    ∑ i ∈ Finset.range k, (1 - stepProb (dim i) K (δ K N i) K)
  let Err : ℝ → ℝ := fun K => ∑ i ∈ Finset.range k, (1 - stepProb (dim i) K 0 K)
  have herr : ∀ K, Tendsto (err K) atTop (𝓝 (Err K)) := fun K =>
    tendsto_finsetSum _ fun i _ =>
      (tendsto_stepProb _ K (hδ K i) tendsto_const_nhds).const_sub 1
  have hErr : Tendsto Err atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.range k) fun i _ =>
      (tendsto_stepProb_one (dim i)).const_sub 1
    rwa [sub_self, Finset.sum_const_zero] at h1
  have hlim := tendsto_stepProb_radiusCDF d hs.le
  refine tendsto_of_bounds
    (lo := fun K N => stepProb d K (δ K N j) (s - δ K N j) - err K N)
    (hi := fun K N => stepProb d K (δ K N j) (s + δ K N j) + err K N)
    (Lo := fun K => stepProb d K 0 s - Err K) (Hi := fun K => stepProb d K 0 s + Err K)
    ?_ ?_ ?_ (by simpa using hlim.sub hErr) (by simpa using hlim.add hErr)
  · intro K hK
    have hsmall : ∀ᶠ N in atTop, ∀ i ∈ Finset.Ico 1 k,
        (K + δ K N i) * (α N * scale d α μ N i / torusSide d N) < 1 / 2 := by
      refine (Finset.eventually_all _).2 fun i hi => ?_
      have h1 := ((hδ K i).const_add K).mul (tendsto_mul_scale_div hd hα hμ hsep hfill hsweep
        (Finset.mem_Ico.1 hi).1)
      rw [mul_zero] at h1
      exact h1.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [eventually_gt_atTop 0, (hδ K j).eventually (gt_mem_nhds hs), hsmall]
      with N hN hδs hNsmall
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hL : 0 < torusSide d N := Real.rpow_pos_of_pos hN' _
    have hθ := scale_pos (d := d) hα hμ hN
    have hδ0 : 0 ≤ δ K N j :=
      div_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg hK.le (hθ l).le) (hθ j).le
    have key := fun r (hr : 0 ≤ r) => chain_bounds hd hL (hα N) (c := fun i => μ N (i + 1))
      (fun i => hμ N _ (by omega)) (fun i => hM.poisson N (i + 1) (by omega)) (hM.indep N)
      (θ := scale d α μ N) (δ := δ K N) hK hr hθ
      (by
        have h1 := hμ N 1 le_rfl
        rw [torusSide_pow hd, scale, ite_eq_left rfl, zero_add, mul_comm (μ N 1),
          mul_inv_cancel₀ (by positivity)])
      (fun i hi => by
        rw [scale, ite_eq_right (by omega)]
        exact kappa_pow (hα N) (hμ N _ (by omega)))
      (fun i => div_mul_cancel₀ _ (hθ i).ne')
      (fun i hi1 hik => by
        have h1 := hNsmall i (Finset.mem_Ico.2 ⟨hi1, hik⟩)
        rw [mul_div_assoc', div_lt_iff₀ hL] at h1
        linarith) hj hjk
    have hset : {ω | firstMutationDistance α η N j k ω / (α N * kappa d α μ (j + 1) N) ≤ s} =
        {ω | mutationDistance (torusSide d N) (α N) (fun i => atoms (η N i ω)) j k ≤
          s * (α N * scale d α μ N j)} := by
      ext ω
      rw [mem_ofPred_eq, mem_ofPred_eq, scale, ite_eq_right (by omega),
        div_le_iff₀ (mul_pos (hα N) (kappa_pos (hα N) (hμ N _ (by omega))))]
      rfl
    rw [hset]
    constructor
    · have h1 := (key (s - δ K N j) (by linarith)).1
      rwa [sub_add_cancel] at h1
    · have h1 := (key (s + δ K N j) (by linarith)).2
      rwa [add_sub_cancel_right] at h1
  · intro K _
    exact (tendsto_stepProb d K (hδ K j) (by simpa using (hδ K j).const_sub s)).sub (herr K)
  · intro K _
    exact (tendsto_stepProb d K (hδ K j) (by simpa using (hδ K j).const_add s)).add (herr K)

end WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted
