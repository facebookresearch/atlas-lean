/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SpatialMutationModel

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Distance between first mutations in the mixed regime

For the spatial mutation model of `Domains.Biology.CancerGenomics.SpatialMutationModel` with
asymptotically increasing rates and `μ_1 ≫ α / N^{(d+1)/d}`, let `l ≥ 2` be the largest nucleation
index, let `μ_{l+1} ≫ 1 / (α^d β_l^{d+1})` and let `μ_{l+1} ≪ μ_{l+2} ≪ ⋯`. For `l ≤ j < k`, let
`D_{j,k}` be the torus distance between the first type-`j` and the first type-`k` mutation. This
file proves that `P(D_{j,k} / (α κ_{j+1}) ≤ s)` converges to `radiusCDF d s` for every `s > 0`.

## Main results

* `tendsto_firstMutationDistance_mixed`: the limit of `P(D_{j,k} / (α κ_{j+1}) ≤ s)` for `s > 0`.

## Implementation notes

The auxiliary declarations are private. Restricted to the times up to a horizon `H`, a mutation
process is a random element of `Config d L H`, the configurations of finitely many events at
distinct times. `chain` counts the chains of events of types `1, …, i` that lead to a space-time
point, and `mean` and `corr` are its first and second moments. `firsts` lists the successive
first events: the first type-`l` mutation, then the first event of each next process in the
future of the previous one. On the event `AllGood` these are the first mutations of the types
`l, …, k`. `hitLaw` is the probability that the first event in the future of a given event comes
within a given time and at most at a given distance.

The waiting time `σ_l` enters only through a bound in probability for `σ_l / β_l`, obtained from
the first two moments of `chain`; its limit law is not used.

## References

* B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
  J. Appl. Probab. 60(4) (2023) 1157–1180, <https://doi.org/10.1017/jpr.2022.120>; numbering as
  in arXiv:2108.09590v1, Theorem 6.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Nat
open MathlibExt.Probability.PoissonPointProcess
open Domains.Biology.CancerGenomics.SpatialMutationModel
open EuclideanLaplacian (unitBallVolume)

namespace Domains.Biology.CancerGenomics.SpatialMutationDistanceMixed

/-! ### Poisson processes: second moments, pairs, voids and first points -/

section

section Param
variable {E : Type*} [MeasurableSpace E]

/-- The kernel that sends a finite measure to itself and an infinite measure to `0`. -/
private noncomputable def finiteKernel (E : Type*) [MeasurableSpace E] : Kernel (Measure E) E :=
  ⟨fun η => if η univ < ∞ then η else 0,
    Measurable.ite (measurableSet_lt (Measure.measurable_coe .univ) measurable_const)
      measurable_id measurable_const⟩

private theorem finiteKernel_apply (η : Measure E) (h : η univ < ∞) : finiteKernel E η = η := by
  change (if η univ < ∞ then η else 0) = η
  rw [ite_eq_left h]

private instance instIsSFiniteKernelFiniteKernel : IsSFiniteKernel (finiteKernel E) := by
  have hm : ∀ n : ℕ, MeasurableSet {η : Measure E | η univ < ∞ ∧ ⌊(η univ).toReal⌋₊ = n} :=
    fun n => (measurableSet_lt (Measure.measurable_coe .univ) measurable_const).inter
      ((Measure.measurable_coe MeasurableSet.univ).ennreal_toReal.nat_floor
        (measurableSet_singleton n))
  classical
  let κ : ℕ → Kernel (Measure E) E := fun n =>
    ⟨fun η => if η univ < ∞ ∧ ⌊(η univ).toReal⌋₊ = n then η else 0,
      Measurable.ite (hm n) measurable_id measurable_const⟩
  have hκ : ∀ n, IsFiniteKernel (κ n) := fun n => ⟨(n : ℝ≥0∞) + 1, by finiteness, fun η => by
    change (if η univ < ∞ ∧ ⌊(η univ).toReal⌋₊ = n then η else 0) univ ≤ _
    split_ifs with h
    · have h1 := (Nat.lt_floor_add_one (η univ).toReal).le
      rw [h.2] at h1
      rw [← ENNReal.ofReal_toReal h.1.ne]
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      simp
    · simp⟩
  refine ⟨κ, hκ, ?_⟩
  ext η s hs
  rw [Kernel.sum_apply' _ _ hs]
  change (if η univ < ∞ then η else 0) s =
    ∑' n, (if η univ < ∞ ∧ ⌊(η univ).toReal⌋₊ = n then η else 0) s
  by_cases h : η univ < ∞
  · rw [ite_eq_left h, tsum_eq_single ⌊(η univ).toReal⌋₊]
    · rw [ite_eq_left ⟨h, rfl⟩]
    · intro n hn
      rw [ite_eq_right (fun h' => hn h'.2.symm)]
      simp
  · simp [h]

/-- Integrals against a measurable family of finite measures depend measurably on parameters. -/
private theorem measurable_lintegral_of_finite {X : Type*} [MeasurableSpace X] {ξ : X → Measure E}
    (hξ : Measurable ξ) (hfin : ∀ x, ξ x univ < ∞) {g : X → E → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    Measurable fun x => ∫⁻ p, g x p ∂(ξ x) := by
  have h := Measurable.lintegral_kernel_prod_right (κ := (finiteKernel E).comap ξ hξ) hg
  have he : ∀ x, (finiteKernel E).comap ξ hξ x = ξ x := fun x => by
    rw [Kernel.comap_apply, finiteKernel_apply _ (hfin x)]
  simpa only [he] using h

private theorem measurable_lintegral_finiteKernel {X : Type*} [MeasurableSpace X]
    {ξ : X → Measure E} (hξ : Measurable ξ) {g : X → E → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    Measurable fun x => ∫⁻ p, g x p ∂(finiteKernel E (ξ x)) :=
  Measurable.lintegral_kernel_prod_right (κ := (finiteKernel E).comap ξ hξ) hg

variable (μ : Measure E) [IsFiniteMeasure μ]

/-- Almost every sample of a Poisson process is a finite measure: its total mass has the law of a
natural number. -/
private theorem ae_poisson_finite : ∀ᵐ η ∂poissonPointProcess μ, η univ < ∞ := by
  refine ae_of_ae_map (p := (· < ∞)) (Measure.measurable_coe .univ).aemeasurable ?_
  rw [map_apply_eq_poissonMeasure μ .univ,
    ae_map_iff Measurable.of_discrete.aemeasurable measurableSet_Iio]
  exact ae_of_all _ ENNReal.natCast_lt_top

/-- Second moments of a Poisson process: `E[∫ f dη ∫ g dη] = ∫ f dμ ∫ g dμ + ∫ f g dμ`. -/
private theorem poisson_lintegral_mul {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ η, (∫⁻ p, f p ∂η) * (∫⁻ p, g p ∂η) ∂(poissonPointProcess μ) =
      (∫⁻ p, f p ∂μ) * (∫⁻ p, g p ∂μ) + ∫⁻ p, f p * g p ∂μ := by
  have hG : Measurable fun η : Measure E => ∫⁻ p, g p ∂η := Measure.measurable_lintegral hg
  calc ∫⁻ η, (∫⁻ p, f p ∂η) * (∫⁻ p, g p ∂η) ∂(poissonPointProcess μ)
      = ∫⁻ η, ∫⁻ x, f x * (∫⁻ p, g p ∂η) ∂η ∂(poissonPointProcess μ) := by
        refine lintegral_congr fun η => ?_
        rw [lintegral_mul_const _ hf]
    _ = ∫⁻ x, ∫⁻ η, f x * (∫⁻ p, g p ∂(η + Measure.dirac x)) ∂(poissonPointProcess μ) ∂μ :=
        lintegral_lintegral_mecke μ (h := fun x η => f x * (∫⁻ p, g p ∂η))
          ((hf.comp measurable_fst).mul (hG.comp measurable_snd))
    _ = ∫⁻ x, f x * ((∫⁻ p, g p ∂μ) + g x) ∂μ := by
        refine lintegral_congr fun x => ?_
        simp_rw [lintegral_add_measure, lintegral_dirac' x hg]
        rw [lintegral_const_mul _ (hG.add_const _), lintegral_add_right _ measurable_const,
          lintegral_lintegral μ hg, lintegral_const, measure_univ, mul_one]
    _ = _ := by
        simp_rw [mul_add]
        rw [lintegral_add_left (hf.mul_const _), lintegral_mul_const _ hf]

/-- The mean sum of `g` over the ordered pairs of distinct points of a Poisson process is at most
the double integral of `g` against the intensity. -/
private theorem poisson_lintegral_pairs_le [MeasurableEq E] {g : E → E → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ η, ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set E).indicator (g p) q ∂η ∂η ∂(poissonPointProcess μ) ≤
      ∫⁻ p, ∫⁻ q, g p q ∂μ ∂μ := by
  have hg' : Measurable (Function.uncurry fun p q : E => ({p}ᶜ : Set E).indicator (g p) q) :=
    hg.indicator (s := {z : E × E | z.2 = z.1}ᶜ)
      (measurableSet_eq_fun measurable_snd measurable_fst).compl
  have hgp : ∀ p, Measurable fun q => ({p}ᶜ : Set E).indicator (g p) q := fun p =>
    hg'.comp (measurable_const.prodMk measurable_id)
  let H : E → Measure E → ℝ≥0∞ := fun p η =>
    ∫⁻ q, ({p}ᶜ : Set E).indicator (g p) q ∂(finiteKernel E η)
  have hH : Measurable (Function.uncurry H) :=
    measurable_lintegral_finiteKernel (X := E × Measure E) (ξ := Prod.snd) measurable_snd
      (g := fun z q => ({z.1}ᶜ : Set E).indicator (g z.1) q)
      (hg'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  calc ∫⁻ η, ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set E).indicator (g p) q ∂η ∂η ∂(poissonPointProcess μ)
      = ∫⁻ η, ∫⁻ p, H p η ∂η ∂(poissonPointProcess μ) := by
        refine lintegral_congr_ae ((ae_poisson_finite μ).mono fun η hη => ?_)
        simp only [H, finiteKernel_apply η hη]
    _ = ∫⁻ p, ∫⁻ η, H p (η + Measure.dirac p) ∂(poissonPointProcess μ) ∂μ :=
        lintegral_lintegral_mecke μ hH
    _ ≤ ∫⁻ p, ∫⁻ η, ∫⁻ q, g p q ∂η ∂(poissonPointProcess μ) ∂μ := by
        refine lintegral_mono fun p => lintegral_mono_ae ((ae_poisson_finite μ).mono fun η hη => ?_)
        have hfin : (η + Measure.dirac p) univ < ∞ := by
          rw [add_apply]
          exact ENNReal.add_lt_top.2 ⟨hη, by simp⟩
        simp only [H, finiteKernel_apply _ hfin]
        rw [lintegral_add_measure, lintegral_dirac' p (hgp p)]
        simp only [mem_compl_iff, mem_singleton_iff, not_true_eq_false, not_false_eq_true,
          indicator_of_notMem, add_zero]
        exact lintegral_mono fun q => indicator_le_self _ _ _
    _ = ∫⁻ p, ∫⁻ q, g p q ∂μ ∂μ :=
        lintegral_congr fun p =>
          lintegral_lintegral μ (hg.comp (measurable_const.prodMk measurable_id))

/-- Void probabilities: `P(η(B) = 0) = exp(-μ(B))`. -/
private theorem poisson_void {B : Set E} (hB : MeasurableSet B) :
    poissonPointProcess μ {η | η B = 0} = ENNReal.ofReal (Real.exp (-(μ B).toReal)) :=
  calc poissonPointProcess μ {η | η B = 0}
      = (poissonPointProcess μ).map (fun η => η B) {0} :=
        (Measure.map_apply (Measure.measurable_coe hB) (measurableSet_singleton 0)).symm
    _ = poissonMeasure (μ B).toNNReal {n | (n : ℝ≥0∞) = 0} := by
        rw [map_apply_eq_poissonMeasure μ hB]
        exact Measure.map_apply .of_discrete (measurableSet_singleton 0)
    _ = poissonMeasure (μ B).toNNReal {0} := by simp only [Nat.cast_eq_zero, ofPred_eq_eq_singleton]
    _ = _ := by rw [poissonMeasure_singleton]; simp [ENNReal.toReal]

/-- Mean number of points of `B` that no point of `C` precedes, for the time function `t`. -/
private theorem poisson_first {B C : Set E} (hB : MeasurableSet B) (hC : MeasurableSet C)
    {t : E → ℝ} (ht : Measurable t) :
    ∫⁻ η, η {p | p ∈ B ∧ η (C ∩ {q | t q < t p}) = 0} ∂(poissonPointProcess μ) =
      ∫⁻ p in B, ENNReal.ofReal (Real.exp (-(μ (C ∩ {q | t q < t p})).toReal)) ∂μ := by
  classical
  have hCt : ∀ p, MeasurableSet (C ∩ {q | t q < t p}) := fun p =>
    hC.inter (measurableSet_lt ht measurable_const)
  have hN : Measurable fun z : E × Measure E => finiteKernel E z.2 (C ∩ {q | t q < t z.1}) := by
    have h := measurable_lintegral_finiteKernel (X := E × Measure E) (ξ := Prod.snd) measurable_snd
      (g := fun z q => (C ∩ {q | t q < t z.1}).indicator 1 q) (by
        have hs : MeasurableSet {w : (E × Measure E) × E | w.2 ∈ C ∧ t w.2 < t w.1.1} :=
          (measurable_snd hC).inter
            (measurableSet_lt (ht.comp measurable_snd)
              (ht.comp (measurable_fst.comp measurable_fst)))
        exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
    simpa only [lintegral_indicator_one (hCt _)] using h
  let G : Set (E × Measure E) := {z | z.1 ∈ B ∧ finiteKernel E z.2 (C ∩ {q | t q < t z.1}) = 0}
  have hG : MeasurableSet G := (measurable_fst hB).inter (hN (measurableSet_singleton 0))
  let h : E → Measure E → ℝ≥0∞ := fun p η => G.indicator 1 (p, η)
  have hh : Measurable (Function.uncurry h) := (measurable_const (a := (1 : ℝ≥0∞))).indicator hG
  have hGη : ∀ η : Measure E, MeasurableSet {p | (p, η) ∈ G} := fun η =>
    hG.preimage measurable_prodMk_right
  calc _ = ∫⁻ η, ∫⁻ p, h p η ∂η ∂(poissonPointProcess μ) := by
        refine lintegral_congr_ae ((ae_poisson_finite μ).mono fun η hη => ?_)
        simp only
        have h1 : ∫⁻ p, h p η ∂η = η {p | (p, η) ∈ G} := lintegral_indicator_one (hGη η)
        rw [h1]
        simp only [G, mem_ofPred_eq, finiteKernel_apply η hη]
    _ = ∫⁻ p, ∫⁻ η, h p (η + Measure.dirac p) ∂(poissonPointProcess μ) ∂μ :=
        lintegral_lintegral_mecke μ hh
    _ = ∫⁻ p, B.indicator (fun p =>
          ENNReal.ofReal (Real.exp (-(μ (C ∩ {q | t q < t p})).toReal))) p ∂μ := by
        refine lintegral_congr fun p => ?_
        by_cases hp : p ∈ B
        · have hms : MeasurableSet {η : Measure E | η (C ∩ {q | t q < t p}) = 0} :=
            Measure.measurable_coe (hCt p) (measurableSet_singleton 0)
          rw [indicator_of_mem hp, ← poisson_void μ (hCt p), ← lintegral_indicator_one hms]
          refine lintegral_congr_ae ((ae_poisson_finite μ).mono fun η hη => ?_)
          have hfin : (η + Measure.dirac p) univ < ∞ := by
            rw [add_apply]
            exact ENNReal.add_lt_top.2 ⟨hη, by simp⟩
          have h0 : (Measure.dirac p : Measure E) (C ∩ {q | t q < t p}) = 0 := by
            rw [Measure.dirac_apply' _ (hCt p)]
            simp
          simp only [h, G, finiteKernel_apply _ hfin, hp, true_and, add_apply, h0, add_zero,
            indicator, mem_ofPred_eq, Pi.one_apply]
        · simp [h, G, hp]
    _ = _ := by rw [lintegral_indicator hB]

end Param

end

/-! ### The mutation processes almost surely have finitely many events at distinct times -/

section

variable {d : ℕ}

/-- Finitely many events in `[0, L)ᵈ × (0, H]` at distinct times. -/
private def IsConfig (L H : ℝ) (m : Measure (SpaceTime d)) : Prop :=
  ∃ S : Finset (SpaceTime d), (∀ p ∈ S, p.1 ∈ cube d L ∧ 0 < p.2 ∧ p.2 ≤ H) ∧
    Set.InjOn Prod.snd (S : Set (SpaceTime d)) ∧ m = ∑ p ∈ S, Measure.dirac p

private theorem measurableSet_cube (d : ℕ) (L : ℝ) : MeasurableSet (cube d L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- A finite measure on `[0, L)ᵈ × (0, H]` that takes integer values on a countable basis and gives
mass `1` to the time of almost every one of its points is a sum of finitely many point masses at
distinct times. -/
private theorem isConfig_of {L H : ℝ} {m : Measure (SpaceTime d)} (hfin : m univ < ∞)
    (hint : ∀ B ∈ TopologicalSpace.countableBasis (SpaceTime d), ∃ n : ℕ, m B = n)
    (hbox : m {p | p.1 ∈ cube d L ∧ 0 < p.2 ∧ p.2 ≤ H}ᶜ = 0)
    (htime : ∀ᵐ p ∂m, m {q | q.2 = p.2} = 1) : IsConfig L H m := by
  classical
  have : IsFiniteMeasure m := ⟨hfin⟩
  have hbasis := TopologicalSpace.isBasis_countableBasis (SpaceTime d)
  have hnull : ∀ x, m {x} < 1 → ∃ B ∈ TopologicalSpace.countableBasis (SpaceTime d),
      x ∈ B ∧ m B = 0 := by
    intro x hx
    obtain ⟨U, hU, hUo, hUm⟩ := Set.exists_isOpen_lt_of_lt {x} 1 hx
    obtain ⟨B, hB, hxB, hBU⟩ := hbasis.exists_subset_of_mem_open (hU rfl) hUo
    refine ⟨B, hB, hxB, ?_⟩
    obtain ⟨n, hn⟩ := hint B hB
    have h1 : (n : ℝ≥0∞) < 1 := hn ▸ (measure_mono hBU).trans_lt hUm
    have h2 : n = 0 := by
      have : n < 1 := by exact_mod_cast h1
      omega
    rw [hn, h2, Nat.cast_zero]
  have hSfin : {x : SpaceTime d | 1 ≤ m {x}}.Finite :=
    Measure.finite_const_le_meas_of_disjoint_iUnion m one_pos
      (As := fun x : SpaceTime d => {x}) (fun x => measurableSet_singleton x)
      (fun x y hxy => by simpa using hxy) (measure_ne_top m _)
  set S := hSfin.toFinset with hS
  have hmS : ∀ x, x ∈ S ↔ 1 ≤ m {x} := fun x => by simp [hS]
  have hScompl : m (S : Set (SpaceTime d))ᶜ = 0 := by
    have hsub : (S : Set (SpaceTime d))ᶜ ⊆
        ⋃ B ∈ {B ∈ TopologicalSpace.countableBasis (SpaceTime d) | m B = 0}, B := by
      intro x hx
      have hx' : m {x} < 1 := by
        rw [mem_compl_iff, Finset.mem_coe, hmS, not_le] at hx
        exact hx
      obtain ⟨B, hB, hxB, hB0⟩ := hnull x hx'
      exact mem_iUnion₂.2 ⟨B, ⟨hB, hB0⟩, hxB⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff ?_).2 fun B hB => hB.2)
    exact (TopologicalSpace.countable_countableBasis _).mono fun B hB => hB.1
  have hatom : ∀ x ∈ S, m {q : SpaceTime d | q.2 = x.2} = 1 := by
    intro x hx
    by_contra hne
    have h0 : m {p : SpaceTime d | ¬ m {q | q.2 = p.2} = 1} = 0 := ae_iff.1 htime
    have h1 : m {x} = 0 := measure_mono_null (by rintro _ rfl; exact hne) h0
    have := (hmS x).1 hx
    rw [h1] at this
    simp at this
  have hone : ∀ x ∈ S, m {x} = 1 := fun x hx =>
    le_antisymm ((measure_mono (by rintro _ rfl; rfl)).trans (hatom x hx).le) ((hmS x).1 hx)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    by_contra hne
    have h1 : m {p} = 0 := measure_mono_null (by rintro _ rfl; exact hne) hbox
    rw [hone p hp] at h1
    exact one_ne_zero h1
  · intro x hx y hy hxy
    by_contra hne
    have h2 : m ({x, y} : Set (SpaceTime d)) ≤ 1 := by
      rw [← hatom x hx]
      refine measure_mono ?_
      rintro z (rfl | rfl)
      · rfl
      · exact hxy.symm
    have h3 : m ({x, y} : Set (SpaceTime d)) = 2 := by
      rw [insert_eq, measure_union (by simpa using hne) (measurableSet_singleton y),
        hone x hx, hone y hy]
      norm_num
    rw [h3] at h2
    norm_num at h2
  · ext A hA
    have h1 : m A = m (A ∩ S) := by
      refine le_antisymm ?_ (measure_mono inter_subset_left)
      calc m A ≤ m (A ∩ S) + m (A \ S) := measure_le_inter_add_sdiff m A S
        _ ≤ m (A ∩ S) + 0 := by
            gcongr
            exact (measure_mono (s := A \ (S : Set (SpaceTime d)))
              (t := (S : Set (SpaceTime d))ᶜ) fun x hx => hx.2).trans hScompl.le
        _ = _ := add_zero _
    have h2 : (A ∩ S : Set (SpaceTime d)) =
        ((S.filter (· ∈ A) : Finset _) : Set (SpaceTime d)) := by
      ext x
      simp [and_comm]
    rw [h1, h2, ← sum_measure_singleton, Finset.sum_filter, sum_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Measure.dirac_apply' _ hA, hone x hx]
    by_cases hxA : x ∈ A <;> simp [hxA]

/-- The intensity up to the horizon `H` is `c` times the volume on `[0, L)ᵈ × [0, H]`. -/
private theorem horizonIntensity_eq (d : ℕ) (L c H : ℝ) : horizonIntensity d L c H =
    c.toNNReal • (volume.restrict (cube d L)).prod (volume.restrict (Icc 0 H)) := by
  rw [cube, volume_pi, Measure.restrict_pi_pi, horizonIntensity]

private theorem horizonIntensity_time_eq (d : ℕ) (L c H s : ℝ) :
    horizonIntensity d L c H {q | q.2 = s} = 0 := by
  have h : {q : SpaceTime d | q.2 = s} = univ ×ˢ {s} := by
    ext q
    simp
  rw [horizonIntensity, smul_apply, h, Measure.prod_prod]
  simp

private theorem horizonIntensity_box_compl (d : ℕ) (L c H : ℝ) :
    horizonIntensity d L c H {p | p.1 ∈ cube d L ∧ 0 < p.2 ∧ p.2 ≤ H}ᶜ = 0 := by
  have hsub : {p : SpaceTime d | p.1 ∈ cube d L ∧ 0 < p.2 ∧ p.2 ≤ H}ᶜ ⊆
      ((cube d L)ᶜ ×ˢ univ) ∪ (univ ×ˢ (Ioc 0 H)ᶜ) := by
    rintro p hp
    by_cases h1 : p.1 ∈ cube d L
    · exact Or.inr ⟨mem_univ _, fun h2 => hp ⟨h1, h2.1, h2.2⟩⟩
    · exact Or.inl ⟨h1, mem_univ _⟩
  have h1 : volume.restrict (cube d L) (cube d L)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_cube d L).compl, compl_inter_self, measure_empty]
  have h2 : (volume : Measure ℝ).restrict (Icc 0 H) (Ioc 0 H)ᶜ = 0 := by
    rw [← restrict_Ioc_eq_restrict_Icc, Measure.restrict_apply measurableSet_Ioc.compl,
      compl_inter_self, measure_empty]
  rw [horizonIntensity_eq, smul_apply]
  refine smul_eq_zero_of_right _ (measure_mono_null hsub (measure_union_null ?_ ?_))
  · rw [Measure.prod_prod, h1, zero_mul]
  · rw [Measure.prod_prod, h2, mul_zero]

/-- Almost every sample of a Poisson mutation process on `[0, L)ᵈ × [0, H]` consists of finitely
many events at distinct positive times. -/
private theorem ae_isConfig (d : ℕ) (L c H : ℝ) :
    ∀ᵐ η ∂poissonPointProcess (horizonIntensity d L c H), IsConfig L H η := by
  set μ := horizonIntensity d L c H with hμ
  have h1 : ∀ᵐ η ∂poissonPointProcess μ, ∀ B ∈ TopologicalSpace.countableBasis (SpaceTime d),
      ∃ n : ℕ, η B = (n : ℝ≥0∞) := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis _)).2 fun B hB => ?_
    have hBm : MeasurableSet B := (TopologicalSpace.isOpen_of_mem_countableBasis hB).measurableSet
    have h2 : ∀ᵐ y ∂(poissonPointProcess μ).map (fun η => η B), ∃ n : ℕ, y = (n : ℝ≥0∞) := by
      rw [map_apply_eq_poissonMeasure μ hBm]
      have hr : MeasurableSet {y : ℝ≥0∞ | ∃ n : ℕ, y = n} := by
        have : {y : ℝ≥0∞ | ∃ n : ℕ, y = n} = range (Nat.cast : ℕ → ℝ≥0∞) := by
          ext y; simp [eq_comm]
        rw [this]
        exact (countable_range _).measurableSet
      exact (ae_map_iff Measurable.of_discrete.aemeasurable hr).2 (ae_of_all _ fun n => ⟨n, rfl⟩)
    exact ae_of_ae_map (Measure.measurable_coe hBm).aemeasurable h2
  have hbox : MeasurableSet {p : SpaceTime d | p.1 ∈ cube d L ∧ 0 < p.2 ∧ p.2 ≤ H} :=
    (measurable_fst (measurableSet_cube d L)).inter
      (measurable_snd (measurableSet_Ioc (a := (0 : ℝ)) (b := H)))
  have h3 : ∀ᵐ η ∂poissonPointProcess μ,
      η {p : SpaceTime d | p.1 ∈ cube d L ∧ 0 < p.2 ∧ p.2 ≤ H}ᶜ = 0 := by
    rw [ae_iff]
    have hv := poisson_void μ hbox.compl
    rw [show μ _ = 0 from horizonIntensity_box_compl d L c H] at hv
    simp only [ENNReal.toReal_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at hv
    have hm : MeasurableSet {η : Measure (SpaceTime d) |
        η {p : SpaceTime d | p.1 ∈ cube d L ∧ 0 < p.2 ∧ p.2 ≤ H}ᶜ = 0} :=
      Measure.measurable_coe hbox.compl (measurableSet_singleton 0)
    exact (prob_compl_eq_zero_iff hm).2 hv
  have hS : ∀ s : ℝ, MeasurableSet {q : SpaceTime d | q.2 = s} := fun s =>
    measurable_snd (measurableSet_singleton s)
  have h4 : ∀ᵐ η ∂poissonPointProcess μ, ∀ᵐ p ∂η, η {q | q.2 = p.2} = 1 := by
    classical
    have hN : Measurable fun z : SpaceTime d × Measure (SpaceTime d) =>
        finiteKernel (SpaceTime d) z.2 {q | q.2 = z.1.2} := by
      have h := measurable_lintegral_finiteKernel (X := SpaceTime d × Measure (SpaceTime d))
        (ξ := Prod.snd) measurable_snd
        (g := fun z q => {q : SpaceTime d | q.2 = z.1.2}.indicator 1 q) (by
          have hs : MeasurableSet {w : (SpaceTime d × Measure (SpaceTime d)) × SpaceTime d |
              w.2.2 = w.1.1.2} :=
            measurableSet_eq_fun (measurable_snd.comp measurable_snd)
              (measurable_snd.comp (measurable_fst.comp measurable_fst))
          exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
      simpa only [lintegral_indicator_one (hS _)] using h
    let h : SpaceTime d → Measure (SpaceTime d) → ℝ≥0∞ := fun p η =>
      if finiteKernel (SpaceTime d) η {q | q.2 = p.2} = 1 then 0 else 1
    have hh : Measurable (Function.uncurry h) :=
      Measurable.ite (hN (measurableSet_singleton 1)) measurable_const measurable_const
    have hzero : ∫⁻ η, ∫⁻ p, h p η ∂η ∂(poissonPointProcess μ) = 0 := by
      rw [lintegral_lintegral_mecke μ hh]
      refine (lintegral_congr fun p => ?_).trans lintegral_zero
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      have hv := poisson_void μ (hS p.2)
      rw [show μ _ = 0 from horizonIntensity_time_eq d L c H p.2] at hv
      simp only [ENNReal.toReal_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at hv
      have hm : MeasurableSet {η : Measure (SpaceTime d) | η {q : SpaceTime d | q.2 = p.2} = 0} :=
        Measure.measurable_coe (hS p.2) (measurableSet_singleton 0)
      have hv' : ∀ᵐ η ∂poissonPointProcess μ, η {q : SpaceTime d | q.2 = p.2} = 0 :=
        (prob_compl_eq_zero_iff hm).2 hv
      filter_upwards [ae_poisson_finite μ, hv'] with η hη h0
      have hfin : (η + Measure.dirac p) univ < ∞ := by
        rw [add_apply]
        exact ENNReal.add_lt_top.2 ⟨hη, by simp⟩
      simp only [h, finiteKernel_apply _ hfin, add_apply, h0, Measure.dirac_apply' _ (hS p.2)]
      simp
    have hmeas : Measurable fun η : Measure (SpaceTime d) =>
        ∫⁻ p, h p η ∂(finiteKernel (SpaceTime d) η) :=
      measurable_lintegral_finiteKernel (ξ := id) measurable_id (g := fun η p => h p η)
        (hh.comp measurable_swap)
    have hzero' : ∫⁻ η, ∫⁻ p, h p η ∂(finiteKernel (SpaceTime d) η)
        ∂(poissonPointProcess μ) = 0 := by
      rw [← hzero]
      exact lintegral_congr_ae ((ae_poisson_finite μ).mono fun η hη => by
        simp only [finiteKernel_apply η hη])
    rw [lintegral_eq_zero_iff hmeas] at hzero'
    filter_upwards [hzero', ae_poisson_finite μ] with η hη hfin
    simp only [Pi.zero_apply, finiteKernel_apply η hfin] at hη
    have hhη : Measurable fun p => h p η := hh.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_eq_zero_iff hhη] at hη
    filter_upwards [hη] with p hp
    simp only [h, Pi.zero_apply, finiteKernel_apply η hfin] at hp
    by_contra hne
    simp [hne] at hp
  filter_upwards [ae_poisson_finite μ, h1, h3, h4] with η a b c d
  exact isConfig_of a b c d

end

/-! ### Configurations of finitely many events -/

section

variable {d : ℕ} {L H : ℝ}

/-- Configurations: finitely many events in `[0, L)ᵈ × (0, H]` at distinct times, as measures. -/
private abbrev Config (d : ℕ) (L H : ℝ) : Type := {m : Measure (SpaceTime d) // IsConfig L H m}

/-- The events of a configuration. -/
private noncomputable def pts (m : Config d L H) : Finset (SpaceTime d) := m.2.choose

private theorem pts_box (m : Config d L H) {p : SpaceTime d} (hp : p ∈ pts m) :
    p.1 ∈ cube d L ∧ 0 < p.2 ∧ p.2 ≤ H := m.2.choose_spec.1 p hp

private theorem pts_injOn (m : Config d L H) : Set.InjOn Prod.snd (pts m : Set (SpaceTime d)) :=
  m.2.choose_spec.2.1

private theorem config_eq_sum (m : Config d L H) : m.1 = ∑ p ∈ pts m, Measure.dirac p :=
  m.2.choose_spec.2.2

private theorem lintegral_config (m : Config d L H) (f : SpaceTime d → ℝ≥0∞) :
    ∫⁻ p, f p ∂m.1 = ∑ p ∈ pts m, f p := by
  rw [config_eq_sum m, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun p _ => lintegral_dirac p f

private theorem config_apply (m : Config d L H) (A : Set (SpaceTime d)) [DecidablePred (· ∈ A)] :
    m.1 A = ((pts m).filter (· ∈ A)).card := by
  rw [config_eq_sum m]
  simp [indicator_apply]

private theorem config_eq_zero_iff (m : Config d L H) (A : Set (SpaceTime d)) :
    m.1 A = 0 ↔ ∀ p ∈ pts m, p ∉ A := by
  classical
  rw [config_apply, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

private theorem config_finite (m : Config d L H) : m.1 univ < ∞ := by
  classical
  exact config_apply m univ ▸ ENNReal.natCast_lt_top _

private theorem atoms_config (m : Config d L H) : atoms m.1 = pts m := by
  ext p
  simp [atoms, config_eq_zero_iff]

private theorem measurable_lintegral_config {X : Type*} [MeasurableSpace X] {ξ : X → Config d L H}
    (hξ : Measurable ξ) {g : X → SpaceTime d → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    Measurable fun x => ∫⁻ p, g x p ∂(ξ x).1 :=
  measurable_lintegral_of_finite hξ.subtype_val (fun x => config_finite (ξ x)) hg

private theorem measurable_config_apply {X : Type*} [MeasurableSpace X] {ξ : X → Config d L H}
    (hξ : Measurable ξ) {R : X → Set (SpaceTime d)}
    (hR : MeasurableSet {z : X × SpaceTime d | z.2 ∈ R z.1}) :
    Measurable fun x => (ξ x).1 (R x) := by
  have hRx : ∀ x, MeasurableSet (R x) := fun x => hR.preimage measurable_prodMk_left
  have h := measurable_lintegral_config hξ (g := fun x p => (R x).indicator 1 p)
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hR)
  simpa only [lintegral_indicator_one (hRx _)] using h

private theorem isConfig_restrict {m : Measure (SpaceTime d)} (h : IsConfig L H m)
    (R : Set (SpaceTime d)) : IsConfig L H (m.restrict R) := by
  classical
  obtain ⟨S, h1, h2, rfl⟩ := h
  refine ⟨S.filter (· ∈ R), fun p hp => h1 p (Finset.mem_filter.1 hp).1,
    h2.mono fun p hp => (Finset.mem_filter.1 hp).1, ?_⟩
  rw [← Measure.restrictₗ_apply, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by
    rw [Measure.restrictₗ_apply, MeasureTheory.restrict_dirac]

/-- The events of a configuration that lie in a region. -/
private noncomputable def cut (m : Config d L H) (R : Set (SpaceTime d)) : Config d L H :=
  ⟨m.1.restrict R, isConfig_restrict m.2 R⟩

private theorem mem_pts_cut {m : Config d L H} {R : Set (SpaceTime d)} {p : SpaceTime d} :
    p ∈ pts (cut m R) ↔ p ∈ pts m ∧ p ∈ R := by
  have h1 : p ∈ pts (cut m R) ↔ (cut m R).1 {p} ≠ 0 := by
    rw [← Finset.mem_coe, ← atoms_config]; rfl
  have h2 : p ∈ pts m ↔ m.1 {p} ≠ 0 := by
    rw [← Finset.mem_coe, ← atoms_config]; rfl
  rw [h1, h2]
  change m.1.restrict R {p} ≠ 0 ↔ _
  rw [Measure.restrict_apply (measurableSet_singleton p)]
  by_cases hp : p ∈ R
  · rw [inter_eq_left.2 (singleton_subset_iff.2 hp)]
    simp [hp]
  · rw [singleton_inter_eq_empty.2 hp]
    simp [hp]

private theorem measurable_cut {X : Type*} [MeasurableSpace X] {ξ : X → Config d L H}
    (hξ : Measurable ξ) {R : X → Set (SpaceTime d)}
    (hR : MeasurableSet {z : X × SpaceTime d | z.2 ∈ R z.1}) :
    Measurable fun x => cut (ξ x) (R x) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
  simp_rw [Measure.restrict_apply hs]
  exact measurable_config_apply hξ (R := fun x => s ∩ R x) ((measurable_snd hs).inter hR)

/-- The first event of a configuration, an arbitrary point when there is none. -/
private noncomputable def firstPt (m : Config d L H) : SpaceTime d :=
  Classical.epsilon fun p => p ∈ pts m ∧ ∀ q ∈ pts m, q ≠ p → p.2 < q.2

private theorem firstPt_spec {m : Config d L H} (h : (pts m).Nonempty) :
    firstPt m ∈ pts m ∧ ∀ q ∈ pts m, q ≠ firstPt m → (firstPt m).2 < q.2 := by
  refine Classical.epsilon_spec (p := fun p => p ∈ pts m ∧ ∀ q ∈ pts m, q ≠ p → p.2 < q.2) ?_
  obtain ⟨p, hp, hmin⟩ := (pts m).exists_min_image Prod.snd h
  exact ⟨p, hp, fun q hq hne => lt_of_le_of_ne (hmin q hq) fun he =>
    hne (pts_injOn m hq hp he.symm)⟩

private theorem firstPt_eq {m : Config d L H} {p : SpaceTime d} (hp : p ∈ pts m)
    (h : ∀ q ∈ pts m, q ≠ p → p.2 < q.2) : firstPt m = p := by
  by_contra hne
  have hs := firstPt_spec (m := m) ⟨p, hp⟩
  exact lt_asymm (h _ hs.1 hne) (hs.2 p hp fun h' => hne h'.symm)

/-- The first event depends measurably on the configuration. -/
private theorem measurable_firstPt : Measurable (firstPt : Config d L H → SpaceTime d) := by
  classical
  intro B hB
  have hle : ∀ q : ℚ, MeasurableSet {p : SpaceTime d | p.2 ≤ q} := fun q =>
    measurableSet_le measurable_snd measurable_const
  have hc : ∀ A : Set (SpaceTime d), MeasurableSet A →
      Measurable fun m : Config d L H => m.1 A := fun A hA =>
    (Measure.measurable_coe hA).comp measurable_subtype_coe
  have hempty : ∀ m : Config d L H, pts m = ∅ → firstPt m =
      Classical.epsilon (fun _ : SpaceTime d => False) := fun m hm => by
    rw [firstPt, hm]; simp
  have hset : firstPt ⁻¹' B = {m : Config d L H | m.1 univ = 0 ∧
        Classical.epsilon (fun _ : SpaceTime d => False) ∈ B} ∪
      ⋃ q : ℚ, {m : Config d L H | m.1 {p | p.2 ≤ q} = 1 ∧ m.1 ({p | p.2 ≤ q} ∩ B) = 1} := by
    ext m
    simp only [mem_preimage, mem_union, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hm
      rcases (pts m).eq_empty_or_nonempty with h0 | h0
      · refine Or.inl ⟨?_, by rwa [← hempty m h0]⟩
        rw [config_eq_zero_iff, h0]
        simp
      · obtain ⟨h1, h2⟩ := firstPt_spec h0
        have h3 : ∀ᶠ r in 𝓝 (firstPt m).2, ∀ q ∈ (pts m).erase (firstPt m), r < q.2 :=
          (eventually_all_finset _).2 fun q hq =>
            Iio_mem_nhds (h2 q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
        obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h3
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlu.2
        have h4 := hsub (⟨hlu.1.trans hq1, hq2⟩ : (q : ℝ) ∈ Ioo l u)
        have h5 : ∀ A : Set (SpaceTime d), firstPt m ∈ A →
            m.1 ({p | p.2 ≤ q} ∩ A) = 1 := by
          intro A hA
          rw [config_apply]
          have : (pts m).filter (· ∈ {p : SpaceTime d | p.2 ≤ q} ∩ A) = {firstPt m} := by
            ext p
            simp only [Finset.mem_filter, mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton]
            constructor
            · rintro ⟨hp, hpq, -⟩
              by_contra hne
              exact absurd hpq (not_le.2 (h4 p (Finset.mem_erase.2 ⟨hne, hp⟩)))
            · rintro rfl
              exact ⟨h1, hq1.le, hA⟩
          rw [this]; simp
        exact Or.inr ⟨q, by simpa using h5 univ (mem_univ _), h5 B hm⟩
    · rintro (⟨h1, h2⟩ | ⟨q, h1, h2⟩)
      · rw [config_eq_zero_iff] at h1
        rw [hempty m (Finset.eq_empty_of_forall_notMem fun p hp => h1 p hp (mem_univ _))]
        exact h2
      · rw [config_apply, Nat.cast_eq_one, Finset.card_eq_one] at h1 h2
        obtain ⟨p, hp⟩ := h1
        obtain ⟨p', hp'⟩ := h2
        have hp1 : p' ∈ pts m ∧ p' ∈ {p : SpaceTime d | p.2 ≤ q} ∩ B := by
          have : p' ∈ ({p'} : Finset (SpaceTime d)) := Finset.mem_singleton_self _
          rwa [← hp', Finset.mem_filter] at this
        have h3 : ∀ r ∈ pts m, r.2 ≤ q → r = p := fun r hr hrq => by
          have : r ∈ (pts m).filter (· ∈ {p : SpaceTime d | p.2 ≤ q}) :=
            Finset.mem_filter.2 ⟨hr, hrq⟩
          rwa [hp, Finset.mem_singleton] at this
        have h4 : firstPt m = p' := firstPt_eq hp1.1 fun r hr hne => by
          by_contra hlt
          have h5 : r.2 ≤ q := (not_lt.1 hlt).trans hp1.2.1
          exact hne ((h3 r hr h5).trans (h3 p' hp1.1 hp1.2.1).symm)
        rw [h4]
        exact hp1.2.2
  rw [hset]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun q => ?_)
  · exact ((hc _ .univ) (measurableSet_singleton 0)).inter (MeasurableSet.const _)
  · exact ((hc _ (hle q)) (measurableSet_singleton 1)).inter
      ((hc _ ((hle q).inter hB)) (measurableSet_singleton 1))

end

/-! ### Laws of random configurations -/

section

variable {d : ℕ} {L H : ℝ}

/-- A law on configurations whose underlying random measure is the Poisson process of rate `c`. -/
private def IsPoissonLaw (π : Measure (Config d L H)) (c : ℝ) : Prop :=
  π.map Subtype.val = poissonPointProcess (horizonIntensity d L c H)

section law

variable {π : Measure (Config d L H)} {c : ℝ}

private theorem lintegral_law (hπ : IsPoissonLaw π c) {Φ : Measure (SpaceTime d) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ m, Φ m.1 ∂π = ∫⁻ η, Φ η ∂poissonPointProcess (horizonIntensity d L c H) := by
  rw [← hπ, lintegral_map hΦ measurable_subtype_coe]

private theorem law_lintegral (hπ : IsPoissonLaw π c) {f : SpaceTime d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ m, ∫⁻ p, f p ∂m.1 ∂π = ∫⁻ p, f p ∂horizonIntensity d L c H := by
  rw [lintegral_law hπ (Φ := fun η => ∫⁻ p, f p ∂η) (Measure.measurable_lintegral hf),
    lintegral_lintegral _ hf]

private theorem law_mul (hπ : IsPoissonLaw π c) {f g : SpaceTime d → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ m, (∫⁻ p, f p ∂m.1) * (∫⁻ p, g p ∂m.1) ∂π =
      (∫⁻ p, f p ∂horizonIntensity d L c H) * (∫⁻ p, g p ∂horizonIntensity d L c H) +
        ∫⁻ p, f p * g p ∂horizonIntensity d L c H := by
  rw [lintegral_law hπ (Φ := fun η => (∫⁻ p, f p ∂η) * (∫⁻ p, g p ∂η))
    ((Measure.measurable_lintegral hf).mul (Measure.measurable_lintegral hg)),
    poisson_lintegral_mul _ hf hg]

private theorem law_pairs (hπ : IsPoissonLaw π c) {g : SpaceTime d → SpaceTime d → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ m, ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (g p) q ∂m.1 ∂m.1 ∂π ≤
      ∫⁻ p, ∫⁻ q, g p q ∂horizonIntensity d L c H ∂horizonIntensity d L c H := by
  have hg' : Measurable (Function.uncurry fun p q : SpaceTime d =>
      ({p}ᶜ : Set (SpaceTime d)).indicator (g p) q) :=
    hg.indicator (s := {z : SpaceTime d × SpaceTime d | z.2 = z.1}ᶜ)
      (measurableSet_eq_fun measurable_snd measurable_fst).compl
  let Φ : Measure (SpaceTime d) → ℝ≥0∞ := fun η =>
    ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (g p) q ∂finiteKernel _ η ∂finiteKernel _ η
  have hΦ : Measurable Φ := by
    refine measurable_lintegral_finiteKernel (ξ := id) measurable_id (g := fun η p =>
      ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (g p) q ∂finiteKernel _ η) ?_
    exact measurable_lintegral_finiteKernel (X := Measure (SpaceTime d) × SpaceTime d)
      (ξ := Prod.fst) measurable_fst
      (g := fun z q => ({z.2}ᶜ : Set (SpaceTime d)).indicator (g z.2) q)
      (hg'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  calc _ = ∫⁻ m, Φ m.1 ∂π := lintegral_congr fun m => by
        simp only [Φ, finiteKernel_apply _ (config_finite m)]
    _ = ∫⁻ η, Φ η ∂poissonPointProcess (horizonIntensity d L c H) := lintegral_law hπ hΦ
    _ = ∫⁻ η, ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (g p) q ∂η ∂η
          ∂poissonPointProcess (horizonIntensity d L c H) :=
        lintegral_congr_ae ((ae_poisson_finite _).mono fun η hη => by
          simp only [Φ, finiteKernel_apply _ hη])
    _ ≤ _ := poisson_lintegral_pairs_le _ hg

private theorem law_void (hπ : IsPoissonLaw π c) {B : Set (SpaceTime d)} (hB : MeasurableSet B) :
    π {m | m.1 B = 0} =
      ENNReal.ofReal (Real.exp (-(horizonIntensity d L c H B).toReal)) := by
  have hm : MeasurableSet {η : Measure (SpaceTime d) | η B = 0} :=
    Measure.measurable_coe hB (measurableSet_singleton 0)
  rw [← poisson_void _ hB, ← hπ, Measure.map_apply measurable_subtype_coe hm]
  rfl

private theorem law_first (hπ : IsPoissonLaw π c) {B C : Set (SpaceTime d)} (hB : MeasurableSet B)
    (hC : MeasurableSet C) :
    ∫⁻ m, m.1 {p | p ∈ B ∧ m.1 (C ∩ {q | q.2 < p.2}) = 0} ∂π =
      ∫⁻ p in B, ENNReal.ofReal
        (Real.exp (-(horizonIntensity d L c H (C ∩ {q | q.2 < p.2})).toReal))
          ∂horizonIntensity d L c H := by
  rw [← poisson_first _ hB hC measurable_snd]
  have hCt : ∀ p : SpaceTime d, MeasurableSet (C ∩ {q | q.2 < p.2}) := fun p =>
    hC.inter (measurableSet_lt measurable_snd measurable_const)
  have hN : Measurable fun z : Measure (SpaceTime d) × SpaceTime d =>
      finiteKernel (SpaceTime d) z.1 (C ∩ {q | q.2 < z.2.2}) := by
    have h := measurable_lintegral_finiteKernel (X := Measure (SpaceTime d) × SpaceTime d)
      (ξ := Prod.fst) measurable_fst (g := fun z q => (C ∩ {q | q.2 < z.2.2}).indicator 1 q) (by
        have hs : MeasurableSet {w : (Measure (SpaceTime d) × SpaceTime d) × SpaceTime d |
            w.2 ∈ C ∧ w.2.2 < w.1.2.2} :=
          (measurable_snd hC).inter (measurableSet_lt (measurable_snd.comp measurable_snd)
            (measurable_snd.comp (measurable_snd.comp measurable_fst)))
        exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
    simpa only [lintegral_indicator_one (hCt _)] using h
  let G : Set (Measure (SpaceTime d) × SpaceTime d) :=
    {z | z.2 ∈ B ∧ finiteKernel (SpaceTime d) z.1 (C ∩ {q | q.2 < z.2.2}) = 0}
  have hG : MeasurableSet G := (measurable_snd hB).inter (hN (measurableSet_singleton 0))
  let Φ : Measure (SpaceTime d) → ℝ≥0∞ := fun η => finiteKernel _ η {p | (η, p) ∈ G}
  have hGη : ∀ η : Measure (SpaceTime d), MeasurableSet {p | (η, p) ∈ G} := fun η =>
    hG.preimage measurable_prodMk_left
  have hΦ : Measurable Φ := by
    have h := measurable_lintegral_finiteKernel (X := Measure (SpaceTime d)) (ξ := id) measurable_id
      (g := fun η p => {p | (η, p) ∈ G}.indicator 1 p)
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hG)
    simp only [lintegral_indicator_one (hGη _), id] at h
    exact h
  have hΦfin : ∀ η : Measure (SpaceTime d), η univ < ∞ →
      Φ η = η {p | p ∈ B ∧ η (C ∩ {q | q.2 < p.2}) = 0} := fun η hη => by
    simp only [Φ, G, mem_ofPred_eq, finiteKernel_apply η hη]
  calc _ = ∫⁻ m, Φ m.1 ∂π := lintegral_congr fun m => (hΦfin _ (config_finite m)).symm
    _ = ∫⁻ η, Φ η ∂poissonPointProcess (horizonIntensity d L c H) := lintegral_law hπ hΦ
    _ = _ := lintegral_congr_ae ((ae_poisson_finite _).mono fun η hη => hΦfin η hη)

end law

/-- The mean of `Ψ(U, V)` for independent `U` and `V`, integrating first over the law of `V`. -/
private theorem lintegral_freeze {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : Measurable U) (hV : Measurable V) (h : IndepFun U V P) {Ψ : X → Y → ℝ≥0∞}
    (hΨ : Measurable (Function.uncurry Ψ)) :
    ∫⁻ ω, Ψ (U ω) (V ω) ∂P = ∫⁻ ω, ∫⁻ y, Ψ (U ω) y ∂P.map V ∂P := by
  calc ∫⁻ ω, Ψ (U ω) (V ω) ∂P = ∫⁻ z, Function.uncurry Ψ z ∂P.map (fun ω => (U ω, V ω)) := by
        rw [lintegral_map hΨ (hU.prodMk hV)]
        rfl
    _ = ∫⁻ x, ∫⁻ y, Ψ x y ∂P.map V ∂P.map U := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 h,
          lintegral_prod _ hΨ.aemeasurable]
        rfl
    _ = _ := lintegral_map hΨ.lintegral_prod_right' hU

/-- The restriction of a Poisson mutation process to the times up to `H` agrees almost surely with a
random configuration. -/
private theorem exists_config {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) (hL : 0 < L) (hH : 0 < H)
    {η : Ω → Measure (SpaceTime d)}
    (h : IsMutationProcess P L c η) :
    ∃ ζ : Ω → Config d L H, Measurable ζ ∧
      (∀ᵐ ω ∂P, (ζ ω).1 = (η ω).restrict {p | p.2 ≤ H}) ∧ IsPoissonLaw (P.map ζ) c := by
  classical
  have hlaw := h H
  have hf : AEMeasurable (fun ω => (η ω).restrict {p | p.2 ≤ H}) P := by
    by_contra hf
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hf (IsProbabilityMeasure.ne_zero P)] at hlaw
    have hA : MeasurableSet {m : Measure (SpaceTime d) | m univ = 0} :=
      Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)
    have h1 := congrArg (fun m => m {m : Measure (SpaceTime d) | m univ = 0}) hlaw
    simp only [poisson_void _ MeasurableSet.univ, Measure.dirac_apply' _ hA] at h1
    have hpos : 0 < (horizonIntensity d L c H univ).toReal := by
      refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
      rw [horizonIntensity, smul_apply, ← univ_prod_univ, Measure.prod_prod, Measure.pi_univ]
      simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico,
        Real.volume_Icc, sub_zero, Finset.prod_const, ENNReal.smul_def, smul_eq_mul]
      refine mul_ne_zero (by simpa using hc) (mul_ne_zero (pow_ne_zero _ (by simpa using hL))
        (by simpa using hH))
    have h2 : Real.exp (-(horizonIntensity d L c H univ).toReal) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    by_cases h3 : (Classical.ofNonempty : Measure (SpaceTime d)) univ = 0
    · rw [indicator_of_mem (by exact h3)] at h1
      have h4 := ENNReal.ofReal_eq_one.1 h1.symm
      exact h2.ne h4
    · rw [indicator_of_notMem (by exact h3)] at h1
      exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne h1
  have hnice : ∀ᵐ m ∂P.map (fun ω => (η ω).restrict {p | p.2 ≤ H}), IsConfig L H m := by
    rw [hlaw]; exact ae_isConfig d L c H
  obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hnice)
  have h0 : IsConfig L H (0 : Measure (SpaceTime d)) := ⟨∅, by simp, by simp, by simp⟩
  let g : Ω → Measure (SpaceTime d) := fun ω => if hf.mk _ ω ∈ T then 0 else hf.mk _ ω
  have hgm : Measurable g :=
    Measurable.ite (hf.measurable_mk hTm) measurable_const hf.measurable_mk
  have hgn : ∀ ω, IsConfig L H (g ω) := fun ω => by
    by_cases hω : hf.mk _ ω ∈ T
    · simp only [g, hω, ite_true]; exact h0
    · simp only [g, hω, ite_false]
      by_contra hne
      exact hω (hTsub hne)
  have hae : ∀ᵐ ω ∂P, g ω = (η ω).restrict {p | p.2 ≤ H} := by
    have h1 : ∀ᵐ ω ∂P, (η ω).restrict {p | p.2 ≤ H} ∉ T := by
      refine ae_of_ae_map hf (p := fun m => m ∉ T) ?_
      exact measure_eq_zero_iff_ae_notMem.1 hT0
    filter_upwards [h1, hf.ae_eq_mk] with ω h1 h2
    rw [h2] at h1
    simp only [g, h1, ite_false]
    exact h2.symm
  refine ⟨fun ω => ⟨g ω, hgn ω⟩, hgm.subtype_mk, hae, ?_⟩
  rw [IsPoissonLaw, Measure.map_map measurable_subtype_coe hgm.subtype_mk, ← hlaw]
  exact Measure.map_congr hae

/-- Independent processes have independent restrictions to the times up to `H`. -/
private theorem iIndepFun_config {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℕ → Ω → Measure (SpaceTime d)} (hind : iIndepFun η P) {ζ : ℕ → Ω → Config d L H}
    (hζ : ∀ i, ∀ᵐ ω ∂P, (ζ i ω).1 = (η i ω).restrict {p | p.2 ≤ H}) : iIndepFun ζ P := by
  have hm : MeasurableSet {p : SpaceTime d | p.2 ≤ H} :=
    measurableSet_le measurable_snd measurable_const
  have h1 := hind.comp (fun _ m => m.restrict {p : SpaceTime d | p.2 ≤ H})
    (fun _ => Measure.measurable_of_measurable_coe _ fun s hs => by
      simp_rw [Measure.restrict_apply hs]
      exact Measure.measurable_coe (hs.inter hm))
  have h2 : iIndepFun (fun i ω => (ζ i ω).1) P := h1.congr fun i => (hζ i).mono fun ω h => h.symm
  rw [iIndepFun_iff_iIndep] at h2 ⊢
  convert h2 using 2 with i
  exact MeasurableSpace.comap_comp

end

/-! ### Volumes of small balls of the torus -/

section

variable {d : ℕ} {L H : ℝ}

private theorem torusDist_comm (L : ℝ) (x y : Fin d → ℝ) : torusDist L x y = torusDist L y x :=
  dist_comm _ _

private theorem torusDist_nonneg (L : ℝ) (x y : Fin d → ℝ) : 0 ≤ torusDist L x y := dist_nonneg

private theorem continuous_torusDist (L : ℝ) :
    Continuous fun z : (Fin d → ℝ) × (Fin d → ℝ) => torusDist L z.1 z.2 := by
  have h : ∀ i, Continuous fun x : Fin d → ℝ => ((x i : ℝ) : AddCircle L) := fun i =>
    (AddCircle.continuous_mk' L).comp (continuous_apply i)
  have h1 : Continuous fun x : Fin d → ℝ =>
      (WithLp.toLp 2 fun i => (x i : AddCircle L) : PiLp 2 fun _ : Fin d => AddCircle L) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi h)
  exact (h1.comp continuous_fst).dist (h1.comp continuous_snd)

/-- Small balls of the torus have the Euclidean volume. -/
private theorem volume_torusBall {r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hr : r < L / 2)
    (x : Fin d → ℝ) :
    volume.restrict (cube d L) {y | torusDist L y x ≤ r} =
      ENNReal.ofReal (unitBallVolume d * r ^ d) := by
  have : Fact (0 < L) := ⟨hL⟩
  let mk : (Fin d → ℝ) → Fin d → AddCircle L := fun y i => (y i : AddCircle L)
  have hmk : ∀ t : Fin d → ℝ, MeasurePreserving mk
      (Measure.pi fun i => (volume : Measure ℝ).restrict (Ioc (t i) (t i + L)))
      (Measure.pi fun _ => (volume : Measure (AddCircle L))) := fun t =>
    measurePreserving_pi _ _ fun i => AddCircle.measurePreserving_mk L (t i)
  let B : Set (Fin d → AddCircle L) := {z | √(∑ i, ‖z i - (x i : AddCircle L)‖ ^ 2) ≤ r}
  have hB : MeasurableSet B := by
    refine (isClosed_le ?_ continuous_const).measurableSet
    fun_prop
  have hset : {y | torusDist L y x ≤ r} = mk ⁻¹' B := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, B, mk, torusDist_eq, AddCircle.coe_sub]
  have h0 : volume.restrict (cube d L) =
      Measure.pi fun i : Fin d => (volume : Measure ℝ).restrict
        (Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + L)) := by
    rw [cube, volume_pi, Measure.restrict_pi_pi]
    congr 1
    funext i
    simp only [Pi.zero_apply, zero_add]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [hset, h0, (hmk 0).measure_preimage hB.nullMeasurableSet,
    ← (hmk fun i => x i - L / 2).measure_preimage hB.nullMeasurableSet,
    ← Measure.restrict_pi_pi, Measure.restrict_apply ((hmk 0).measurable hB)]
  have hset2 : mk ⁻¹' B ∩ univ.pi (fun i => Ioc (x i - L / 2) (x i - L / 2 + L)) =
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        Metric.closedBall (WithLp.toLp 2 x) r := by
    have hnorm : ∀ u : ℝ, |u| ≤ L / 2 → ‖((u : ℝ) : AddCircle L)‖ = |u| := fun u hu =>
      (AddCircle.norm_coe_eq_abs_iff L hL.ne').2 (by rwa [abs_of_pos hL])
    ext y
    simp only [mem_inter_iff, mem_preimage, B, mk, mem_ofPred_eq, mem_univ_pi,
      Metric.mem_closedBall, EuclideanSpace.dist_eq, ← AddCircle.coe_sub, Real.dist_eq]
    constructor
    · rintro ⟨h1, h2⟩
      convert h1 using 4 with i
      rw [hnorm _ (abs_le.2 ⟨by linarith [(h2 i).1], by linarith [(h2 i).2]⟩)]
    · intro h1
      have h3 : ∀ i, |y i - x i| ≤ r := fun i => by
        refine le_trans ?_ h1
        refine Real.le_sqrt_of_sq_le ?_
        exact Finset.single_le_sum (f := fun i => |y i - x i| ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      refine ⟨?_, fun i => ?_⟩
      · convert h1 using 4 with i
        rw [hnorm _ ((h3 i).trans hr.le)]
      · have := abs_le.1 (h3 i)
        constructor <;> linarith [this.1, this.2]
  rw [hset2]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hmp' : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      volume volume := hmp.symm
  rw [← volume_pi, hmp'.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Measure.addHaar_closedBall _ _ hr0, finrank_euclideanSpace_fin, unitBallVolume,
    mul_comm, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal measure_ball_lt_top.ne]

/-- Integrals against the intensity are computed from the integrals `G t` over the sites at the
times `t ∈ [0, H]`. -/
private theorem lintegral_intensity {c : ℝ} {F : SpaceTime d → ℝ≥0∞} (hF : Measurable F)
    {G : ℝ → ℝ≥0∞} (hG : ∀ t ∈ Icc 0 H, ∫⁻ y in cube d L, F (y, t) = G t) :
    ∫⁻ p, F p ∂horizonIntensity d L c H = ENNReal.ofReal c * ∫⁻ t in Icc 0 H, G t := by
  rw [← setLIntegral_congr_fun measurableSet_Icc hG, horizonIntensity_eq,
    ← lintegral_prod_symm F hF.aemeasurable]
  exact lintegral_smul_measure _ _

private theorem intensity_apply {c : ℝ} {A : Set (SpaceTime d)} (hA : MeasurableSet A) :
    horizonIntensity d L c H A =
      ENNReal.ofReal c * ∫⁻ t in Icc 0 H, volume.restrict (cube d L) {y | (y, t) ∈ A} := by
  rw [← lintegral_indicator_one hA]
  exact lintegral_intensity (measurable_one.indicator hA) fun t _ =>
    lintegral_indicator_one (hA.preimage measurable_prodMk_right)

private theorem volume_cube (d : ℕ) (hL : 0 ≤ L) : volume (cube d L) = ENNReal.ofReal (L ^ d) := by
  simp [cube, Real.volume_pi_Ico, ENNReal.ofReal_pow hL]

end

/-! ### Chains of events and their moments -/

section

variable {d : ℕ} {L H : ℝ}

/-- The events from which the event `q` can be reached at speed `a`. -/
private def past (L a : ℝ) (q : SpaceTime d) : Set (SpaceTime d) :=
  {p | torusDist L q.1 p.1 ≤ a * (q.2 - p.2)}

private theorem measurableSet_prec (L a : ℝ) :
    MeasurableSet {z : SpaceTime d × SpaceTime d | z.2 ∈ past L a z.1} := by
  change MeasurableSet {z : SpaceTime d × SpaceTime d |
    torusDist L z.1.1 z.2.1 ≤ a * (z.1.2 - z.2.2)}
  refine measurableSet_le ?_ ?_
  · have h : Continuous fun z : SpaceTime d × SpaceTime d => (z.1.1, z.2.1) := by fun_prop
    exact ((continuous_torusDist L).comp h).measurable
  · fun_prop

private theorem past_time_le {a : ℝ} (ha : 0 < a) {p q : SpaceTime d} (h : p ∈ past L a q) :
    p.2 ≤ q.2 := by
  have h1 : 0 ≤ a * (q.2 - p.2) := (torusDist_nonneg _ _ _).trans h
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 ha)

private theorem past_trans {a : ℝ} {p q r : SpaceTime d} (h1 : p ∈ past L a q)
    (h2 : q ∈ past L a r) : p ∈ past L a r := by
  have h3 : torusDist L q.1 p.1 ≤ a * (q.2 - p.2) := h1
  have h4 : torusDist L r.1 q.1 ≤ a * (r.2 - q.2) := h2
  change torusDist L r.1 p.1 ≤ a * (r.2 - p.2)
  refine (torusDist_triangle L r.1 q.1 p.1).trans ((add_le_add h4 h3).trans (le_of_eq ?_))
  ring

private theorem measurableSet_past (L a : ℝ) (q : SpaceTime d) : MeasurableSet (past L a q) := by
  have h : Measurable fun p : SpaceTime d => (q, p) := measurable_const.prodMk measurable_id
  exact h (measurableSet_prec L a)

/-- `chain a x i q` is the number of sequences `p₁, …, p_i`, with `p_j` an event of the
configuration `x (j - 1)`, in which every event lies in the past of the next one and the last one
in the past of `q`; it is `0` when the site of `q` is not in the cube. -/
private noncomputable def chain (a : ℝ) (x : ℕ → Config d L H) : ℕ → SpaceTime d → ℝ≥0∞
  | 0, q => (cube d L).indicator 1 q.1
  | i + 1, q => (cube d L).indicator 1 q.1 *
      ∫⁻ p, (past L a q).indicator 1 p * chain a x i p ∂(x i).1

private theorem measurable_cube_ind : Measurable fun q : SpaceTime d =>
    (cube d L).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) q.1 :=
  (measurable_one.indicator (measurableSet_cube d L)).comp measurable_fst

private theorem measurable_past_ind (L a : ℝ) : Measurable fun z : SpaceTime d × SpaceTime d =>
    (past L a z.1).indicator (1 : SpaceTime d → ℝ≥0∞) z.2 :=
  (measurable_const (a := (1 : ℝ≥0∞))).indicator (measurableSet_prec L a)

private theorem measurable_chain (a : ℝ) (i : ℕ) :
    Measurable fun z : (ℕ → Config d L H) × SpaceTime d => chain a z.1 i z.2 := by
  induction i with
  | zero => exact measurable_cube_ind.comp measurable_snd
  | succ i ih =>
    refine (measurable_cube_ind.comp measurable_snd).mul ?_
    refine measurable_lintegral_config (X := (ℕ → Config d L H) × SpaceTime d) (ξ := fun z => z.1 i)
      ((measurable_pi_apply i).comp measurable_fst)
      (g := fun z p => (past L a z.2).indicator 1 p * chain a z.1 i p) ?_
    exact ((measurable_past_ind L a).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- `chain a x i` depends only on the first `i` processes. -/
private theorem chain_congr {a : ℝ} {x y : ℕ → Config d L H} :
    ∀ {i : ℕ}, (∀ j < i, x j = y j) → chain a x i = chain a y i
  | 0, _ => rfl
  | i + 1, h => funext fun q => by
    simp only [chain, h i i.lt_succ_self, chain_congr fun j hj => h j (Nat.lt_succ_of_lt hj)]

/-- The configuration without events. -/
private noncomputable def emptyConfig (d : ℕ) (L H : ℝ) : Config d L H :=
  ⟨0, ∅, by simp, by simp, by simp⟩

/-- The first `i` processes. -/
private noncomputable def trunc (i : ℕ) (x : ℕ → Config d L H) : ℕ → Config d L H :=
  fun j => if j < i then x j else emptyConfig d L H

private theorem chain_trunc (a : ℝ) (x : ℕ → Config d L H) (i : ℕ) :
    chain a (trunc i x) i = chain a x i :=
  chain_congr fun j hj => by simp [trunc, hj]

private theorem measurable_trunc (i : ℕ) : Measurable (trunc i : (ℕ → Config d L H) → _) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j < i
  · simpa only [trunc, h, ite_true] using measurable_pi_apply j
  · simp only [trunc, h, ite_false]; exact measurable_const

section random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : ℕ → Ω → Config d L H} {c : ℕ → ℝ} {a : ℝ}

omit [IsProbabilityMeasure P] in
/-- The first `i` processes are independent of process `i`. -/
private theorem indep_trunc (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P) (i : ℕ) :
    IndepFun (fun ω => trunc i fun j => ζ j ω) (ζ i) P := by
  classical
  have h := hind.indepFun_finset (Finset.range i) {i} (by simp) hm
  have hφ : Measurable fun (f : (Finset.range i) → Config d L H) (j : ℕ) =>
      if h : j ∈ Finset.range i then f ⟨j, h⟩ else emptyConfig d L H := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j ∈ Finset.range i
    · simpa only [h, dite_true] using measurable_pi_apply (⟨j, h⟩ : Finset.range i)
    · simp only [h, dite_false]; exact measurable_const
  have hψ : Measurable fun (f : ({i} : Finset ℕ) → Config d L H) =>
      f ⟨i, Finset.mem_singleton_self i⟩ := measurable_pi_apply _
  have h2 := h.comp hφ hψ
  have h3 : (fun ω => trunc i fun j => ζ j ω) = (fun (f : (Finset.range i) → Config d L H)
      (j : ℕ) => if h : j ∈ Finset.range i then f ⟨j, h⟩ else emptyConfig d L H) ∘
        fun ω (j : Finset.range i) => ζ j ω := by
    funext ω j
    by_cases h : j < i <;> simp [trunc, h, Function.comp]
  rw [h3]
  exact h2

variable (P ζ a) in
/-- Mean of `chain` at `q` over the random configurations `ζ`. -/
private noncomputable def mean (i : ℕ) (q : SpaceTime d) : ℝ≥0∞ :=
  ∫⁻ ω, chain a (fun j => ζ j ω) i q ∂P

variable (P ζ a) in
/-- Mean of the product of `chain` at `q` and `chain` at `r` over the random configurations `ζ`. -/
private noncomputable def corr (i : ℕ) (q r : SpaceTime d) : ℝ≥0∞ :=
  ∫⁻ ω, chain a (fun j => ζ j ω) i q * chain a (fun j => ζ j ω) i r ∂P

private theorem measurable_chain_random (hm : ∀ i, Measurable (ζ i)) (i : ℕ) :
    Measurable fun z : Ω × SpaceTime d => chain a (fun j => ζ j z.1) i z.2 :=
  (measurable_chain a i).comp
    ((Measurable.of_eval fun j => (hm j).comp measurable_fst).prodMk measurable_snd)

private theorem measurable_mean (hm : ∀ i, Measurable (ζ i)) (i : ℕ) : Measurable (mean P ζ a i) :=
  ((measurable_chain_random hm i).comp measurable_swap).lintegral_prod_right'

private theorem measurable_corr (hm : ∀ i, Measurable (ζ i)) (i : ℕ) :
    Measurable (Function.uncurry (corr P ζ a i)) := by
  have h : Measurable fun z : (SpaceTime d × SpaceTime d) × Ω =>
      chain a (fun j => ζ j z.2) i z.1.1 * chain a (fun j => ζ j z.2) i z.1.2 :=
    ((measurable_chain_random hm i).comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
    ((measurable_chain_random hm i).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact h.lintegral_prod_right'

private theorem measurable_corr_diag (hm : ∀ i, Measurable (ζ i)) (i : ℕ) :
    Measurable fun p => corr P ζ a i p p := by
  have h : Measurable fun z : SpaceTime d × Ω =>
      chain a (fun j => ζ j z.2) i z.1 * chain a (fun j => ζ j z.2) i z.1 :=
    ((measurable_chain_random hm i).comp measurable_swap).mul
    ((measurable_chain_random hm i).comp measurable_swap)
  exact h.lintegral_prod_right'

/-- Mean of a weighted sum of `chain` over the events of process `i`. -/
private theorem first_moment_chain (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) (i : ℕ) {f : SpaceTime d → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ p, f p * chain a (fun j => ζ j ω) i p ∂(ζ i ω).1 ∂P =
      ∫⁻ p, f p * mean P ζ a i p ∂horizonIntensity d L (c i) H := by
  have hU : Measurable fun ω => trunc i fun j => ζ j ω :=
    (measurable_trunc i).comp (Measurable.of_eval hm)
  have hΨ : Measurable (Function.uncurry fun (x : ℕ → Config d L H) (m : Config d L H) =>
      ∫⁻ p, f p * chain a x i p ∂m.1) :=
    measurable_lintegral_config (X := (ℕ → Config d L H) × Config d L H) (ξ := Prod.snd)
      measurable_snd (g := fun z p => f p * chain a z.1 i p)
      ((hf.comp measurable_snd).mul ((measurable_chain a i).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  calc _ = ∫⁻ ω, ∫⁻ p, f p * chain a (trunc i fun j => ζ j ω) i p ∂(ζ i ω).1 ∂P := by
        simp_rw [chain_trunc]
    _ = ∫⁻ ω, ∫⁻ p, f p * chain a (fun j => ζ j ω) i p ∂horizonIntensity d L (c i) H ∂P := by
        rw [lintegral_freeze hU (hm i) (indep_trunc hm hind i) hΨ]
        refine lintegral_congr fun ω => ?_
        have h1 : Measurable fun p => f p * chain a (trunc i fun j => ζ j ω) i p :=
          hf.mul ((measurable_chain a i).comp (measurable_const.prodMk measurable_id))
        rw [law_lintegral (hlaw i) h1]
        simp_rw [chain_trunc]
    _ = _ := by
        rw [lintegral_lintegral_swap ((hf.comp measurable_snd).mul
          (measurable_chain_random hm i)).aemeasurable]
        refine lintegral_congr fun p => ?_
        have h1 : Measurable fun ω => chain a (fun j => ζ j ω) i p :=
          (measurable_chain_random hm i).comp (measurable_id.prodMk measurable_const)
        rw [mean, lintegral_const_mul _ h1]

/-- Mean of the product of two weighted sums of `chain` over the events of process `i`. -/
private theorem second_moment_chain (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) (i : ℕ) {f g : SpaceTime d → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ p, f p * chain a (fun j => ζ j ω) i p ∂(ζ i ω).1) *
        (∫⁻ p, g p * chain a (fun j => ζ j ω) i p ∂(ζ i ω).1) ∂P =
      (∫⁻ p, ∫⁻ q, f p * g q * corr P ζ a i p q ∂horizonIntensity d L (c i) H
          ∂horizonIntensity d L (c i) H) +
        ∫⁻ p, f p * g p * corr P ζ a i p p ∂horizonIntensity d L (c i) H := by
  set ν := horizonIntensity d L (c i) H with hν
  have hU : Measurable fun ω => trunc i fun j => ζ j ω :=
    (measurable_trunc i).comp (Measurable.of_eval hm)
  have hΨ1 : ∀ {f : SpaceTime d → ℝ≥0∞}, Measurable f →
      Measurable (Function.uncurry fun (x : ℕ → Config d L H) (m : Config d L H) =>
        ∫⁻ p, f p * chain a x i p ∂m.1) := fun hf =>
    measurable_lintegral_config (X := (ℕ → Config d L H) × Config d L H) (ξ := Prod.snd)
      measurable_snd (g := fun z p => _ * chain a z.1 i p)
      ((hf.comp measurable_snd).mul ((measurable_chain a i).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hch : ∀ {f : SpaceTime d → ℝ≥0∞}, Measurable f → ∀ x : ℕ → Config d L H,
      Measurable fun p => f p * chain a x i p := fun hf x =>
    hf.mul ((measurable_chain a i).comp (measurable_const.prodMk measurable_id))
  have hchω : Measurable fun z : Ω × SpaceTime d => chain a (fun j => ζ j z.1) i z.2 :=
    measurable_chain_random hm i
  calc _ = ∫⁻ ω, (∫⁻ p, f p * chain a (trunc i fun j => ζ j ω) i p ∂(ζ i ω).1) *
        (∫⁻ p, g p * chain a (trunc i fun j => ζ j ω) i p ∂(ζ i ω).1) ∂P := by
        simp_rw [chain_trunc]
    _ = ∫⁻ ω, ((∫⁻ p, f p * chain a (fun j => ζ j ω) i p ∂ν) *
          (∫⁻ p, g p * chain a (fun j => ζ j ω) i p ∂ν) +
          ∫⁻ p, f p * chain a (fun j => ζ j ω) i p * (g p * chain a (fun j => ζ j ω) i p) ∂ν)
            ∂P := by
        rw [lintegral_freeze hU (hm i) (indep_trunc hm hind i)
          (Ψ := fun x m => (∫⁻ p, f p * chain a x i p ∂m.1) * (∫⁻ p, g p * chain a x i p ∂m.1))
          ((hΨ1 hf).mul (hΨ1 hg))]
        refine lintegral_congr fun ω => ?_
        rw [law_mul (hlaw i) (hch hf _) (hch hg _)]
        simp_rw [chain_trunc]
        rfl
    _ = (∫⁻ ω, ∫⁻ p, ∫⁻ q, f p * g q * (chain a (fun j => ζ j ω) i p *
          chain a (fun j => ζ j ω) i q) ∂ν ∂ν ∂P) +
        ∫⁻ ω, ∫⁻ p, f p * g p * (chain a (fun j => ζ j ω) i p *
          chain a (fun j => ζ j ω) i p) ∂ν ∂P := by
        rw [← lintegral_add_right]
        · refine lintegral_congr fun ω => ?_
          congr 1
          · rw [← lintegral_mul_const _ (hch hf _)]
            refine lintegral_congr fun p => ?_
            rw [← lintegral_const_mul _ (hch hg _)]
            exact lintegral_congr fun q => by ring
          · exact lintegral_congr fun q => by ring
        · refine Measurable.lintegral_prod_right' (f := fun z : Ω × SpaceTime d =>
            f z.2 * g z.2 * (chain a (fun j => ζ j z.1) i z.2 *
              chain a (fun j => ζ j z.1) i z.2)) ?_
          exact ((hf.comp measurable_snd).mul (hg.comp measurable_snd)).mul (hchω.mul hchω)
    _ = _ := by
        have h3 : Measurable fun z : (Ω × SpaceTime d) × SpaceTime d =>
            f z.1.2 * g z.2 * (chain a (fun j => ζ j z.1.1) i z.1.2 *
              chain a (fun j => ζ j z.1.1) i z.2) :=
          ((hf.comp (measurable_snd.comp measurable_fst)).mul (hg.comp measurable_snd)).mul
            ((hchω.comp measurable_fst).mul
              (hchω.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        congr 1
        · rw [lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable]
          refine lintegral_congr fun p => ?_
          rw [lintegral_lintegral_swap (f := fun ω q => f p * g q *
            (chain a (fun j => ζ j ω) i p * chain a (fun j => ζ j ω) i q))
            (h3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable]
          refine lintegral_congr fun q => ?_
          rw [corr, lintegral_const_mul]
          exact (hchω.comp (measurable_id.prodMk measurable_const)).mul
            (hchω.comp (measurable_id.prodMk measurable_const))
        · rw [lintegral_lintegral_swap (((hf.comp measurable_snd).mul
            (hg.comp measurable_snd)).mul (hchω.mul hchω)).aemeasurable]
          refine lintegral_congr fun p => ?_
          rw [corr, lintegral_const_mul]
          exact (hchω.comp (measurable_id.prodMk measurable_const)).mul
            (hchω.comp (measurable_id.prodMk measurable_const))

/-- Mean of a weighted sum of products of `chain` over the pairs of distinct events of process
`i`. -/
private theorem pairs_moment_chain (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) (i : ℕ) {h : SpaceTime d → SpaceTime d → ℝ≥0∞}
    (hh : Measurable (Function.uncurry h)) :
    ∫⁻ ω, ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (fun q => h p q *
        (chain a (fun j => ζ j ω) i p * chain a (fun j => ζ j ω) i q)) q ∂(ζ i ω).1 ∂(ζ i ω).1 ∂P ≤
      ∫⁻ p, ∫⁻ q, h p q * corr P ζ a i p q ∂horizonIntensity d L (c i) H
          ∂horizonIntensity d L (c i) H := by
  set ν := horizonIntensity d L (c i) H with hν
  have hU : Measurable fun ω => trunc i fun j => ζ j ω :=
    (measurable_trunc i).comp (Measurable.of_eval hm)
  have hchω : Measurable fun z : Ω × SpaceTime d => chain a (fun j => ζ j z.1) i z.2 :=
    measurable_chain_random hm i
  have hg : Measurable fun z : (ℕ → Config d L H) × (SpaceTime d × SpaceTime d) =>
      h z.2.1 z.2.2 * (chain a z.1 i z.2.1 * chain a z.1 i z.2.2) :=
    (hh.comp measurable_snd).mul (((measurable_chain a i).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).mul ((measurable_chain a i).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hg' : Measurable fun z : (ℕ → Config d L H) × (SpaceTime d × SpaceTime d) =>
      ({z.2.1}ᶜ : Set (SpaceTime d)).indicator (fun q => h z.2.1 q *
        (chain a z.1 i z.2.1 * chain a z.1 i q)) z.2.2 :=
    hg.indicator (s := {z : (ℕ → Config d L H) × (SpaceTime d × SpaceTime d) |
      z.2.2 = z.2.1}ᶜ) (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
        (measurable_fst.comp measurable_snd)).compl
  have hΨ : Measurable (Function.uncurry fun (x : ℕ → Config d L H) (m : Config d L H) =>
      ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (fun q => h p q *
        (chain a x i p * chain a x i q)) q ∂m.1 ∂m.1) := by
    refine measurable_lintegral_config (X := (ℕ → Config d L H) × Config d L H) (ξ := Prod.snd)
      measurable_snd (g := fun z p => ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (fun q =>
        h p q * (chain a z.1 i p * chain a z.1 i q)) q ∂z.2.1) ?_
    refine measurable_lintegral_config (X := ((ℕ → Config d L H) × Config d L H) × SpaceTime d)
      (ξ := fun z => z.1.2) (measurable_snd.comp measurable_fst) (g := fun z q =>
        ({z.2}ᶜ : Set (SpaceTime d)).indicator (fun q =>
          h z.2 q * (chain a z.1.1 i z.2 * chain a z.1.1 i q)) q) ?_
    exact hg'.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  calc _ = ∫⁻ ω, ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (fun q => h p q *
        (chain a (trunc i fun j => ζ j ω) i p * chain a (trunc i fun j => ζ j ω) i q)) q
          ∂(ζ i ω).1 ∂(ζ i ω).1 ∂P := by
        simp_rw [chain_trunc]
    _ ≤ ∫⁻ ω, ∫⁻ p, ∫⁻ q, h p q * (chain a (fun j => ζ j ω) i p *
          chain a (fun j => ζ j ω) i q) ∂ν ∂ν ∂P := by
        rw [lintegral_freeze hU (hm i) (indep_trunc hm hind i) hΨ]
        refine lintegral_mono fun ω => ?_
        refine (law_pairs (hlaw i) (g := fun p q => h p q * (chain a (trunc i fun j => ζ j ω) i p *
          chain a (trunc i fun j => ζ j ω) i q))
          (hg.comp (measurable_const.prodMk measurable_id))).trans (le_of_eq ?_)
        simp_rw [chain_trunc]
        rfl
    _ = _ := by
        have h3 : Measurable fun z : (Ω × SpaceTime d) × SpaceTime d =>
            h z.1.2 z.2 * (chain a (fun j => ζ j z.1.1) i z.1.2 *
              chain a (fun j => ζ j z.1.1) i z.2) :=
          (hh.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
            ((hchω.comp measurable_fst).mul
              (hchω.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        rw [lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun p => ?_
        rw [lintegral_lintegral_swap (f := fun ω q => h p q *
          (chain a (fun j => ζ j ω) i p * chain a (fun j => ζ j ω) i q))
          (h3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable]
        refine lintegral_congr fun q => ?_
        rw [corr, lintegral_const_mul]
        exact (hchω.comp (measurable_id.prodMk measurable_const)).mul
          (hchω.comp (measurable_id.prodMk measurable_const))

end random

end

/-! ### Bounds on the two-point function of the chains -/

section

variable {d : ℕ} {L H : ℝ}

private theorem ennreal_two_mul_le (x y : ℝ≥0∞) : 2 * (x * y) ≤ x * x + y * y := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  rcases eq_or_ne y ∞ with rfl | hy
  · simp
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((x : ℝ) - y)]

private theorem cube_ind_mul_self (x : Fin d → ℝ) (b : ℝ≥0∞) :
    (cube d L).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) x *
      ((cube d L).indicator 1 x * b) = (cube d L).indicator 1 x * b := by
  by_cases h : x ∈ cube d L <;> simp [h]

private theorem ae_intensity (d : ℕ) (L c H : ℝ) :
    ∀ᵐ p ∂horizonIntensity d L c H, p.1 ∈ cube d L ∧ 0 < p.2 ∧ p.2 ≤ H := by
  rw [ae_iff]
  exact horizonIntensity_box_compl d L c H

section random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : ℕ → Ω → Config d L H} {c : ℕ → ℝ} {a : ℝ}

private theorem measurable_chain_at (hm : ∀ i, Measurable (ζ i)) (i : ℕ) (q : SpaceTime d) :
    Measurable fun ω => chain a (fun j => ζ j ω) i q :=
  (measurable_chain_random hm i).comp (measurable_id.prodMk measurable_const)

private theorem measurable_past_ind_right (q : SpaceTime d) :
    Measurable ((past L a q).indicator (1 : SpaceTime d → ℝ≥0∞)) :=
  measurable_one.indicator (measurableSet_past L a q)

private theorem mean_zero (q : SpaceTime d) : mean P ζ a 0 q = (cube d L).indicator 1 q.1 := by
  simp [mean, chain]

private theorem mean_succ (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) (i : ℕ) (q : SpaceTime d) :
    mean P ζ a (i + 1) q = (cube d L).indicator 1 q.1 *
      ∫⁻ p, (past L a q).indicator 1 p * mean P ζ a i p ∂horizonIntensity d L (c i) H := by
  rw [← first_moment_chain hm hind hlaw i (measurable_past_ind_right q), mean]
  simp only [chain]
  refine lintegral_const_mul _ (measurable_lintegral_config (hm i) (g := fun ω p =>
    (past L a q).indicator 1 p * chain a (fun j => ζ j ω) i p) ?_)
  exact ((measurable_past_ind_right q).comp measurable_snd).mul (measurable_chain_random hm i)

private theorem corr_succ (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) (i : ℕ) (q r : SpaceTime d) :
    corr P ζ a (i + 1) q r = (cube d L).indicator 1 q.1 * ((cube d L).indicator 1 r.1 *
      ((∫⁻ p, ∫⁻ p', (past L a q).indicator 1 p * (past L a r).indicator 1 p' *
          corr P ζ a i p p' ∂horizonIntensity d L (c i) H ∂horizonIntensity d L (c i) H) +
        ∫⁻ p, (past L a q).indicator 1 p * (past L a r).indicator 1 p * corr P ζ a i p p
          ∂horizonIntensity d L (c i) H)) := by
  rw [← second_moment_chain hm hind hlaw i (measurable_past_ind_right q)
    (measurable_past_ind_right r), corr]
  simp only [chain]
  have h : ∀ q : SpaceTime d, Measurable fun ω => ∫⁻ p, (past L a q).indicator 1 p *
      chain a (fun j => ζ j ω) i p ∂(ζ i ω).1 := fun q =>
    measurable_lintegral_config (hm i) (g := fun ω p =>
      (past L a q).indicator 1 p * chain a (fun j => ζ j ω) i p)
      (((measurable_past_ind_right q).comp measurable_snd).mul (measurable_chain_random hm i))
  rw [← lintegral_const_mul _ ((h q).fun_mul (h r)), ← lintegral_const_mul _
    (((h q).fun_mul (h r)).const_mul _)]
  exact lintegral_congr fun ω => by ring

omit [IsProbabilityMeasure P] in
private theorem two_mul_corr_le (hm : ∀ i, Measurable (ζ i)) (i : ℕ) (q r : SpaceTime d) :
    2 * corr P ζ a i q r ≤ corr P ζ a i q q + corr P ζ a i r r := by
  have hq := measurable_chain_at (a := a) hm i q
  have hr := measurable_chain_at (a := a) hm i r
  rw [corr, corr, corr, ← lintegral_const_mul _ (hq.fun_mul hr),
    ← lintegral_add_left (hq.fun_mul hq)]
  exact lintegral_mono fun ω => ennreal_two_mul_le _ _

private theorem corr_zero (q r : SpaceTime d) : corr P ζ a 0 q r =
    (cube d L).indicator 1 q.1 * (cube d L).indicator 1 r.1 := by
  simp [corr, chain]

attribute [local irreducible] corr mean

/-- A sum of the two-point function against a symmetric kernel is at most the sum of its diagonal
against the marginal of the kernel. -/
private theorem lintegral_kernel_corr_le (hm : ∀ i, Measurable (ζ i)) (i : ℕ)
    (ν : Measure (SpaceTime d)) [SFinite ν] {K : SpaceTime d → SpaceTime d → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hsymm : ∀ p q, K p q = K q p) :
    ∫⁻ p, ∫⁻ q, K p q * corr P ζ a i p q ∂ν ∂ν ≤
      ∫⁻ p, (∫⁻ q, K p q ∂ν) * corr P ζ a i p p ∂ν := by
  have hb : Measurable (Function.uncurry (corr P ζ a i)) := measurable_corr hm i
  have hbp : ∀ p, Measurable (corr P ζ a i p) := fun p =>
    hb.comp (measurable_const.prodMk measurable_id)
  have hd : Measurable fun p => corr P ζ a i p p := measurable_corr_diag hm i
  have hKp : ∀ p, Measurable (K p) := fun p => hK.comp (measurable_const.prodMk measurable_id)
  have h1 : 2 * ∫⁻ p, ∫⁻ q, K p q * corr P ζ a i p q ∂ν ∂ν ≤
      2 * ∫⁻ p, (∫⁻ q, K p q ∂ν) * corr P ζ a i p p ∂ν := by
    calc 2 * ∫⁻ p, ∫⁻ q, K p q * corr P ζ a i p q ∂ν ∂ν
        = ∫⁻ p, ∫⁻ q, K p q * (2 * corr P ζ a i p q) ∂ν ∂ν := by
          have h : Measurable fun p => ∫⁻ q, K p q * corr P ζ a i p q ∂ν :=
            (hK.mul hb).lintegral_prod_right'
          rw [← lintegral_const_mul _ h]
          refine lintegral_congr fun p => ?_
          rw [← lintegral_const_mul _ ((hKp p).fun_mul (hbp p))]
          exact lintegral_congr fun q => by ring
      _ ≤ ∫⁻ p, ∫⁻ q, (K p q * corr P ζ a i p p + K p q * corr P ζ a i q q) ∂ν ∂ν := by
          refine lintegral_mono fun p => lintegral_mono fun q => ?_
          rw [← mul_add]
          exact mul_le_mul_right (two_mul_corr_le hm i p q) _
      _ = (∫⁻ p, ∫⁻ q, K p q * corr P ζ a i p p ∂ν ∂ν) +
            ∫⁻ p, ∫⁻ q, K p q * corr P ζ a i q q ∂ν ∂ν := by
          have h : Measurable fun p => ∫⁻ q, K p q * corr P ζ a i p p ∂ν :=
            (hK.mul (hd.comp measurable_fst)).lintegral_prod_right'
          rw [← lintegral_add_left h]
          refine lintegral_congr fun p => ?_
          rw [lintegral_add_left ((hKp p).mul_const _)]
      _ = (∫⁻ p, ∫⁻ q, K p q * corr P ζ a i p p ∂ν ∂ν) +
            ∫⁻ q, ∫⁻ p, K q p * corr P ζ a i q q ∂ν ∂ν := by
          congr 1
          rw [lintegral_lintegral_swap (hK.mul (hd.comp measurable_snd)).aemeasurable]
          exact lintegral_congr fun q => lintegral_congr fun p => by rw [hsymm]
      _ = 2 * ∫⁻ p, (∫⁻ q, K p q ∂ν) * corr P ζ a i p p ∂ν := by
          rw [two_mul]
          congr 1 <;>
          exact lintegral_congr fun p => lintegral_mul_const _ (hKp p)
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h1

/-- If the past of every event before time `T` has intensity at most `1`, the second moment of the
number of chains is at most `2 ^ i` times the first. -/
private theorem corr_self_le (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) (ha : 0 < a) {T : ℝ} {i : ℕ}
    (hpast : ∀ j < i, ∀ q : SpaceTime d, q.2 ≤ T →
      horizonIntensity d L (c j) H (past L a q) ≤ 1) {q : SpaceTime d} (hq : q.2 ≤ T) :
    corr P ζ a i q q ≤ 2 ^ i * mean P ζ a i q := by
  induction i generalizing q with
  | zero =>
    rw [corr_zero, mean_zero, pow_zero, one_mul]
    by_cases h : q.1 ∈ cube d L <;> simp [h]
  | succ i ih =>
    set ν := horizonIntensity d L (c i) H with hν
    have hi : Measurable ((past L a q).indicator (1 : SpaceTime d → ℝ≥0∞)) :=
      measurable_past_ind_right q
    have h1 : ∫⁻ p, ∫⁻ p', (past L a q).indicator 1 p * (past L a q).indicator 1 p' *
        corr P ζ a i p p' ∂ν ∂ν ≤ ∫⁻ p, (past L a q).indicator 1 p * corr P ζ a i p p ∂ν := by
      refine (lintegral_kernel_corr_le hm i ν
        (K := fun p p' => (past L a q).indicator 1 p * (past L a q).indicator 1 p')
        ((hi.comp measurable_fst).mul (hi.comp measurable_snd))
        (fun p p' => mul_comm _ _)).trans (lintegral_mono fun p => ?_)
      gcongr
      rw [lintegral_const_mul _ hi, lintegral_indicator_one (measurableSet_past L a q)]
      exact mul_le_of_le_one_right' (hpast i (Nat.lt_succ_self i) q hq)
    have h2 : ∫⁻ p, (past L a q).indicator 1 p * (past L a q).indicator 1 p *
        corr P ζ a i p p ∂ν = ∫⁻ p, (past L a q).indicator 1 p * corr P ζ a i p p ∂ν :=
      lintegral_congr fun p => by by_cases h : p ∈ past L a q <;> simp [h]
    have h3 : ∫⁻ p, (past L a q).indicator 1 p * corr P ζ a i p p ∂ν ≤
        2 ^ i * ∫⁻ p, (past L a q).indicator 1 p * mean P ζ a i p ∂ν := by
      rw [← lintegral_const_mul _ (hi.fun_mul (measurable_mean hm i))]
      refine lintegral_mono fun p => ?_
      by_cases h : p ∈ past L a q
      · simp only [h, indicator_of_mem, Pi.one_apply, one_mul]
        exact ih (fun j hj => hpast j (by omega)) ((past_time_le ha h).trans hq)
      · simp [h]
    rw [corr_succ hm hind hlaw, mean_succ hm hind hlaw, cube_ind_mul_self, h2, pow_succ]
    calc _ ≤ (cube d L).indicator 1 q.1 * (2 ^ i * (∫⁻ p, (past L a q).indicator 1 p *
          mean P ζ a i p ∂ν) + 2 ^ i * (∫⁻ p, (past L a q).indicator 1 p * mean P ζ a i p ∂ν)) :=
          mul_le_mul_right (add_le_add (h1.trans h3) h3) _
      _ = _ := by ring

/-- Chains ending at events with disjoint pasts are uncorrelated. -/
private theorem corr_far (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) {i : ℕ} {q r : SpaceTime d}
    (hfar : ∀ p : SpaceTime d, 0 ≤ p.2 → p ∈ past L a q → p ∉ past L a r) :
    corr P ζ a i q r = mean P ζ a i q * mean P ζ a i r := by
  induction i generalizing q r with
  | zero => rw [corr_zero, mean_zero, mean_zero]
  | succ i ih =>
    have hν := ae_intensity d L (c i) H
    set ν := horizonIntensity d L (c i) H with hνdef
    have hi : ∀ q : SpaceTime d, Measurable ((past L a q).indicator (1 : SpaceTime d → ℝ≥0∞)) :=
      fun q => measurable_past_ind_right q
    have h2 : ∫⁻ p, (past L a q).indicator 1 p * (past L a r).indicator 1 p *
        corr P ζ a i p p ∂ν = 0 := by
      refine (lintegral_congr_ae (hν.mono fun p hp => ?_)).trans lintegral_zero
      by_cases h : p ∈ past L a q
      · simp [hfar p hp.2.1.le h]
      · simp [h]
    have h1 : ∫⁻ p, ∫⁻ p', (past L a q).indicator 1 p * (past L a r).indicator 1 p' *
        corr P ζ a i p p' ∂ν ∂ν = (∫⁻ p, (past L a q).indicator 1 p * mean P ζ a i p ∂ν) *
          ∫⁻ p, (past L a r).indicator 1 p * mean P ζ a i p ∂ν := by
      rw [← lintegral_mul_const _ ((hi q).fun_mul (measurable_mean hm i))]
      refine lintegral_congr fun p => ?_
      rw [← lintegral_const_mul _ ((hi r).fun_mul (measurable_mean hm i))]
      refine lintegral_congr fun p' => ?_
      by_cases h : p ∈ past L a q
      · by_cases h' : p' ∈ past L a r
        · rw [ih fun s hs h3 h4 => hfar s hs (past_trans h3 h) (past_trans h4 h')]
          ring
        · simp [h']
      · simp [h]
    rw [corr_succ hm hind hlaw, mean_succ hm hind hlaw, mean_succ hm hind hlaw, h1, h2, add_zero]
    ring

/-- A sum of the two-point function over pairs of events before time `T` is at most the same sum
for uncorrelated chains plus a sum over the pairs at distance at most `2 a T`. -/
private theorem kernel_corr_le (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) (ha : 0 < a) {T : ℝ} {i : ℕ}
    (hpast : ∀ j < i, ∀ q : SpaceTime d, q.2 ≤ T →
      horizonIntensity d L (c j) H (past L a q) ≤ 1)
    (ν : Measure (SpaceTime d)) [SFinite ν] {K : SpaceTime d → SpaceTime d → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hsymm : ∀ p q, K p q = K q p)
    (hKT : ∀ p q, K p q ≠ 0 → p.2 ≤ T ∧ q.2 ≤ T) :
    ∫⁻ p, ∫⁻ q, K p q * corr P ζ a i p q ∂ν ∂ν ≤
      (∫⁻ p, ∫⁻ q, K p q * (mean P ζ a i p * mean P ζ a i q) ∂ν ∂ν) +
        2 ^ i * ∫⁻ p, (∫⁻ q, {q : SpaceTime d | torusDist L p.1 q.1 ≤ 2 * a * T}.indicator (K p) q
          ∂ν) * mean P ζ a i p ∂ν := by
  have hb : Measurable (Function.uncurry (corr P ζ a i)) := measurable_corr hm i
  have hmn := measurable_mean (P := P) (a := a) hm i
  have hN : MeasurableSet {z : SpaceTime d × SpaceTime d |
      torusDist L z.1.1 z.2.1 ≤ 2 * a * T} := by
    have h : Continuous fun z : SpaceTime d × SpaceTime d => (z.1.1, z.2.1) := by fun_prop
    exact measurableSet_le ((continuous_torusDist L).comp h).measurable measurable_const
  let K' : SpaceTime d → SpaceTime d → ℝ≥0∞ := fun p q =>
    {q : SpaceTime d | torusDist L p.1 q.1 ≤ 2 * a * T}.indicator (K p) q
  have hK' : Measurable (Function.uncurry K') := hK.indicator hN
  have hsymm' : ∀ p q, K' p q = K' q p := fun p q => by
    by_cases h : torusDist L p.1 q.1 ≤ 2 * a * T
    · have h' : torusDist L q.1 p.1 ≤ 2 * a * T := by rwa [torusDist_comm]
      simp only [K', indicator, mem_ofPred_eq, h, h', ite_true, hsymm p q]
    · have h' : ¬ torusDist L q.1 p.1 ≤ 2 * a * T := by rwa [torusDist_comm]
      simp only [K', indicator, mem_ofPred_eq, h, h', ite_false]
  have hpt : ∀ p q, K p q * corr P ζ a i p q ≤
      K p q * (mean P ζ a i p * mean P ζ a i q) + K' p q * corr P ζ a i p q := by
    intro p q
    by_cases h : torusDist L p.1 q.1 ≤ 2 * a * T
    · have : K' p q = K p q := by simp only [K', indicator, mem_ofPred_eq, h, ite_true]
      rw [this]
      exact le_add_self
    · by_cases h0 : K p q = 0
      · simp [h0]
      · obtain ⟨hp, hq⟩ := hKT p q h0
        rw [corr_far hm hind hlaw]
        · exact le_self_add
        · intro r hr h1 h2
          refine h ?_
          have h3 : torusDist L p.1 r.1 ≤ a * (p.2 - r.2) := h1
          have h4 : torusDist L r.1 q.1 ≤ a * (q.2 - r.2) := by rw [torusDist_comm]; exact h2
          have h5 := torusDist_triangle L p.1 r.1 q.1
          have h6 : a * (p.2 - r.2) ≤ a * T := by gcongr; linarith
          have h7 : a * (q.2 - r.2) ≤ a * T := by gcongr; linarith
          linarith
  have hprod : Measurable fun z : SpaceTime d × SpaceTime d =>
      K z.1 z.2 * (mean P ζ a i z.1 * mean P ζ a i z.2) :=
    hK.mul ((hmn.comp measurable_fst).mul (hmn.comp measurable_snd))
  calc ∫⁻ p, ∫⁻ q, K p q * corr P ζ a i p q ∂ν ∂ν
      ≤ ∫⁻ p, ∫⁻ q, (K p q * (mean P ζ a i p * mean P ζ a i q) +
          K' p q * corr P ζ a i p q) ∂ν ∂ν :=
        lintegral_mono fun p => lintegral_mono fun q => hpt p q
    _ = (∫⁻ p, ∫⁻ q, K p q * (mean P ζ a i p * mean P ζ a i q) ∂ν ∂ν) +
          ∫⁻ p, ∫⁻ q, K' p q * corr P ζ a i p q ∂ν ∂ν := by
        rw [← lintegral_add_left hprod.lintegral_prod_right']
        refine lintegral_congr fun p => ?_
        exact lintegral_add_left (hprod.comp (measurable_const.prodMk measurable_id)) _
    _ ≤ _ := by
        gcongr
        refine (lintegral_kernel_corr_le hm i ν hK' hsymm').trans ?_
        have h8 : Measurable fun p => ∫⁻ q, K' p q ∂ν := hK'.lintegral_prod_right'
        rw [← lintegral_const_mul _ (h8.fun_mul hmn)]
        refine lintegral_mono fun p => ?_
        by_cases hp : p.2 ≤ T
        · calc (∫⁻ q, K' p q ∂ν) * corr P ζ a i p p
              ≤ (∫⁻ q, K' p q ∂ν) * (2 ^ i * mean P ζ a i p) := by
                gcongr
                exact corr_self_le hm hind hlaw ha hpast hp
            _ = _ := by simp only [K']; ring
        · have h0 : ∀ q, K' p q = 0 := fun q => by
            by_contra hne
            have : K p q ≠ 0 := fun h => hne (by simp [K', indicator, h])
            exact hp (hKT p q this).1
          simp [h0]

end random

end

/-! ### The first event at the end of a chain -/

section

variable {d : ℕ} {L H : ℝ}

private theorem chain_nat (a : ℝ) (x : ℕ → Config d L H) (i : ℕ) (q : SpaceTime d) :
    ∃ n : ℕ, chain a x i q = n := by
  have hind : ∀ {S : Type _} (A : Set S) (y : S), ∃ n : ℕ, A.indicator (1 : S → ℝ≥0∞) y = n :=
    fun A y => by
      by_cases h : y ∈ A
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [h]⟩
  induction i generalizing q with
  | zero => exact hind _ _
  | succ i ih =>
    choose n hn using ih
    obtain ⟨m, hm⟩ := hind (cube d L) q.1
    choose k hk using fun p => hind (past L a q) p
    refine ⟨m * ∑ p ∈ pts (x i), k p * n p, ?_⟩
    rw [chain, hm, lintegral_config]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun p _ => by rw [hk, hn]

private theorem one_le_chain {a : ℝ} {x : ℕ → Config d L H} {i : ℕ} {q : SpaceTime d}
    (h : chain a x i q ≠ 0) : 1 ≤ chain a x i q := by
  obtain ⟨n, hn⟩ := chain_nat a x i q
  rw [hn] at h ⊢
  have : n ≠ 0 := by rintro rfl; simp at h
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

/-- `p` is the first event of process `i` in the region reached by chains of length `i`, and the
next such event comes more than `δ` later. -/
private def IsFirst (a : ℝ) (x : ℕ → Config d L H) (i : ℕ) (δ : ℝ) (p : SpaceTime d) : Prop :=
  p ∈ pts (x i) ∧ chain a x i p ≠ 0 ∧
    ∀ q ∈ pts (x i), chain a x i q ≠ 0 → q ≠ p → p.2 + δ < q.2

/-- The first event of process `i` in the region reached by chains of length `i`. -/
private noncomputable def firstChain (a : ℝ) (x : ℕ → Config d L H) (i : ℕ) : SpaceTime d :=
  firstPt (cut (x i) {p | chain a x i p ≠ 0})

/-- Pairs of events before time `T` whose times differ by at most `δ`. -/
private def closePairs (d : ℕ) (T δ : ℝ) : Set (SpaceTime d × SpaceTime d) :=
  {z | z.1.2 ≤ T ∧ z.2.2 ≤ T ∧ |z.1.2 - z.2.2| ≤ δ}

private theorem measurableSet_closePairs (T δ : ℝ) : MeasurableSet (closePairs d T δ) := by
  have h1 : Measurable fun z : SpaceTime d × SpaceTime d => z.1.2 := by fun_prop
  have h2 : Measurable fun z : SpaceTime d × SpaceTime d => z.2.2 := by fun_prop
  have h3 : Measurable fun z : SpaceTime d × SpaceTime d => |z.1.2 - z.2.2| := by fun_prop
  exact (measurableSet_le h1 measurable_const).inter
    ((measurableSet_le h2 measurable_const).inter (measurableSet_le h3 measurable_const))

private theorem firstChain_spec {a : ℝ} {x : ℕ → Config d L H} {i : ℕ} {T δ : ℝ}
    (hN : ∫⁻ p, {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * chain a x i p ∂(x i).1 ≠ 0)
    (hW : ¬ 1 ≤ ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (fun q =>
      (closePairs d (T + δ) δ).indicator 1 (p, q) * (chain a x i p * chain a x i q)) q
        ∂(x i).1 ∂(x i).1) :
    IsFirst a x i δ (firstChain a x i) ∧ (firstChain a x i).2 ≤ T := by
  classical
  rw [lintegral_config] at hN
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
  have hpT : p.2 ≤ T := by
    by_contra h
    exact hpne (by simp [h])
  have hpc : chain a x i p ≠ 0 := fun h => hpne (by simp [h])
  have hne : (pts (cut (x i) {p | chain a x i p ≠ 0})).Nonempty :=
    ⟨p, mem_pts_cut.2 ⟨hp, hpc⟩⟩
  obtain ⟨h1, h2⟩ := firstPt_spec hne
  change firstChain a x i ∈ _ at h1
  change ∀ q ∈ _, q ≠ firstChain a x i → (firstChain a x i).2 < q.2 at h2
  obtain ⟨h1a, h1b⟩ := mem_pts_cut.1 h1
  have hfT : (firstChain a x i).2 ≤ T := by
    by_cases h : p = firstChain a x i
    · rwa [← h]
    · exact (h2 p (mem_pts_cut.2 ⟨hp, hpc⟩) h).le.trans hpT
  refine ⟨⟨h1a, h1b, fun q hq hqc hqne => ?_⟩, hfT⟩
  have h3 : (firstChain a x i).2 < q.2 := h2 q (mem_pts_cut.2 ⟨hq, hqc⟩) hqne
  by_contra hlt
  rw [not_lt] at hlt
  refine hW ?_
  rw [lintegral_config]
  simp_rw [lintegral_config]
  generalize firstChain a x i = f at *
  refine le_trans ?_ (Finset.single_le_sum (f := fun p => ∑ q ∈ pts (x i),
    ({p}ᶜ : Set (SpaceTime d)).indicator (fun q => (closePairs d (T + δ) δ).indicator 1 (p, q) *
      (chain a x i p * chain a x i q)) q) (fun _ _ => zero_le) h1a)
  refine le_trans ?_ (Finset.single_le_sum (f := fun q =>
    ({f}ᶜ : Set (SpaceTime d)).indicator (fun q => (closePairs d (T + δ) δ).indicator 1 (f, q) *
      (chain a x i f * chain a x i q)) q) (fun _ _ => zero_le) hq)
  have hmem : (f, q) ∈ closePairs d (T + δ) δ := by
    have h4 : |f.2 - q.2| ≤ δ := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    exact ⟨by change f.2 ≤ _; linarith, by change q.2 ≤ _; linarith, h4⟩
  have hmem2 : q ∈ ({f}ᶜ : Set (SpaceTime d)) := hqne
  rw [indicator_of_mem hmem2, indicator_of_mem hmem, Pi.one_apply, one_mul]
  exact one_le_mul (one_le_chain h1b) (one_le_chain hqc)

section random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : ℕ → Ω → Config d L H} {c : ℕ → ℝ} {a : ℝ}

omit [IsProbabilityMeasure P] in
/-- The first event fails to exist before time `T`, or is closely followed by another one, with
probability controlled by first and second moments. -/
private theorem firstChain_bad_le (hm : ∀ i, Measurable (ζ i)) (i : ℕ) (T δ : ℝ) :
    P {ω | ¬ (IsFirst a (fun j => ζ j ω) i δ (firstChain a (fun j => ζ j ω) i) ∧
        (firstChain a (fun j => ζ j ω) i).2 ≤ T)} ≤
      P {ω | ∫⁻ p, {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * chain a (fun j => ζ j ω) i p
          ∂(ζ i ω).1 = 0} +
        ∫⁻ ω, ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (fun q =>
          (closePairs d (T + δ) δ).indicator 1 (p, q) *
            (chain a (fun j => ζ j ω) i p * chain a (fun j => ζ j ω) i q)) q
              ∂(ζ i ω).1 ∂(ζ i ω).1 ∂P := by
  have hK : MeasurableSet (closePairs d (T + δ) δ) := measurableSet_closePairs _ _
  have hW : Measurable fun ω => ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (fun q =>
          (closePairs d (T + δ) δ).indicator 1 (p, q) *
            (chain a (fun j => ζ j ω) i p * chain a (fun j => ζ j ω) i q)) q
              ∂(ζ i ω).1 ∂(ζ i ω).1 := by
    have hch := measurable_chain_random (a := a) hm i
    have hg : Measurable fun z : (Ω × SpaceTime d) × SpaceTime d =>
        (closePairs d (T + δ) δ).indicator (1 : SpaceTime d × SpaceTime d → ℝ≥0∞) (z.1.2, z.2) *
            (chain a (fun j => ζ j z.1.1) i z.1.2 * chain a (fun j => ζ j z.1.1) i z.2) :=
      ((measurable_one.indicator hK).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        ((hch.comp measurable_fst).mul
          (hch.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    refine measurable_lintegral_config (hm i) (g := fun ω p =>
      ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (fun q =>
        (closePairs d (T + δ) δ).indicator 1 (p, q) *
          (chain a (fun j => ζ j ω) i p * chain a (fun j => ζ j ω) i q)) q ∂(ζ i ω).1) ?_
    refine measurable_lintegral_config (X := Ω × SpaceTime d) (ξ := fun z => ζ i z.1)
      ((hm i).comp measurable_fst) (g := fun z q => ({z.2}ᶜ : Set (SpaceTime d)).indicator (fun q =>
        (closePairs d (T + δ) δ).indicator 1 (z.2, q) *
          (chain a (fun j => ζ j z.1) i z.2 * chain a (fun j => ζ j z.1) i q)) q) ?_
    exact hg.indicator (s := {z : (Ω × SpaceTime d) × SpaceTime d | z.2 = z.1.2}ᶜ)
      (measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)).compl
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl
    (meas_le_lintegral₀ hW.aemeasurable (s := {ω | 1 ≤ ∫⁻ p, ∫⁻ q,
      ({p}ᶜ : Set (SpaceTime d)).indicator (fun q => (closePairs d (T + δ) δ).indicator 1 (p, q) *
            (chain a (fun j => ζ j ω) i p * chain a (fun j => ζ j ω) i q)) q
              ∂(ζ i ω).1 ∂(ζ i ω).1}) fun ω hω => hω)))
  intro ω hω
  by_contra hne
  rw [mem_union, not_or] at hne
  exact hω (firstChain_spec hne.1 hne.2)

/-- Chebyshev bound for the existence of an event of process `i` before time `T`. -/
private theorem no_chain_le (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) (ha : 0 < a) {T : ℝ} {i : ℕ}
    (hpast : ∀ j < i, ∀ q : SpaceTime d, q.2 ≤ T →
      horizonIntensity d L (c j) H (past L a q) ≤ 1)
    (hnear : ∀ p : SpaceTime d, horizonIntensity d L (c i) H
      {q | q.2 ≤ T ∧ torusDist L p.1 q.1 ≤ 2 * a * T} ≤ 1)
    {z : ℝ≥0∞} (hz : z = ∫⁻ p, {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * mean P ζ a i p
      ∂horizonIntensity d L (c i) H) (hz0 : z ≠ 0) (hztop : z ≠ ∞) :
    P {ω | ∫⁻ p, {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * chain a (fun j => ζ j ω) i p
      ∂(ζ i ω).1 = 0} ≤ 2 ^ (i + 1) / z := by
  set ν := horizonIntensity d L (c i) H with hν
  have hTm : MeasurableSet {p : SpaceTime d | p.2 ≤ T} :=
    measurableSet_le measurable_snd measurable_const
  have hf : Measurable ({p : SpaceTime d | p.2 ≤ T}.indicator (1 : SpaceTime d → ℝ≥0∞)) :=
    measurable_one.indicator hTm
  have hmn := measurable_mean (P := P) (a := a) hm i
  let N : Ω → ℝ≥0∞ := fun ω => ∫⁻ p, {p : SpaceTime d | p.2 ≤ T}.indicator 1 p *
    chain a (fun j => ζ j ω) i p ∂(ζ i ω).1
  have hN : Measurable N := measurable_lintegral_config (hm i) (g := fun ω p =>
    {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * chain a (fun j => ζ j ω) i p)
    ((hf.comp measurable_snd).mul (measurable_chain_random hm i))
  have hN1 : ∫⁻ ω, N ω ∂P = z := by rw [hz]; exact first_moment_chain hm hind hlaw i hf
  have hN2 : ∫⁻ ω, N ω * N ω ∂P ≤ z * z + 2 ^ (i + 1) * z := by
    have h1 := second_moment_chain hm hind hlaw (a := a) i hf hf
    rw [← hν] at h1
    refine h1.le.trans ?_
    have h2 := kernel_corr_le hm hind hlaw ha hpast ν
      (K := fun p q => {p : SpaceTime d | p.2 ≤ T}.indicator 1 p *
        {p : SpaceTime d | p.2 ≤ T}.indicator 1 q)
      ((hf.comp measurable_fst).mul (hf.comp measurable_snd)) (fun p q => mul_comm _ _)
      (fun p q h => by
        constructor
        · by_contra h'; exact h (by simp [h'])
        · by_contra h'; exact h (by simp [h']))
    have h3 : ∫⁻ p, ∫⁻ q, {p : SpaceTime d | p.2 ≤ T}.indicator 1 p *
        {p : SpaceTime d | p.2 ≤ T}.indicator 1 q * (mean P ζ a i p * mean P ζ a i q) ∂ν ∂ν =
          z * z := by
      nth_rewrite 1 [hz]
      rw [← lintegral_mul_const _ (hf.fun_mul hmn)]
      refine lintegral_congr fun p => ?_
      rw [hz, ← lintegral_const_mul _ (hf.fun_mul hmn)]
      exact lintegral_congr fun q => by ring
    have h4 : ∫⁻ p, (∫⁻ q, {q : SpaceTime d | torusDist L p.1 q.1 ≤ 2 * a * T}.indicator
        (fun q => {p : SpaceTime d | p.2 ≤ T}.indicator 1 p *
          {p : SpaceTime d | p.2 ≤ T}.indicator 1 q) q ∂ν) * mean P ζ a i p ∂ν ≤ z := by
      rw [hz]
      refine lintegral_mono fun p => ?_
      gcongr
      by_cases hp : p.2 ≤ T
      · have h5 : ∀ q, {q : SpaceTime d | torusDist L p.1 q.1 ≤ 2 * a * T}.indicator
            (fun q => {p : SpaceTime d | p.2 ≤ T}.indicator 1 p *
              {p : SpaceTime d | p.2 ≤ T}.indicator (1 : SpaceTime d → ℝ≥0∞) q) q =
            {q : SpaceTime d | q.2 ≤ T ∧ torusDist L p.1 q.1 ≤ 2 * a * T}.indicator 1 q := by
          intro q
          by_cases h6 : torusDist L p.1 q.1 ≤ 2 * a * T <;> by_cases h7 : q.2 ≤ T <;>
            simp [indicator, h6, h7, hp]
        simp_rw [h5]
        have h6 : MeasurableSet {q : SpaceTime d | q.2 ≤ T ∧ torusDist L p.1 q.1 ≤ 2 * a * T} := by
          have h7 : Continuous fun q : SpaceTime d => (p.1, q.1) := by fun_prop
          exact hTm.inter (measurableSet_le ((continuous_torusDist L).comp h7).measurable
            measurable_const)
        rw [lintegral_indicator_one h6]
        simpa [indicator, hp] using hnear p
      · simp [indicator, hp]
    have h5 : ∫⁻ p, {p : SpaceTime d | p.2 ≤ T}.indicator 1 p *
        {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * corr P ζ a i p p ∂ν ≤ 2 ^ i * z := by
      rw [hz, ← lintegral_const_mul _ (hf.fun_mul hmn)]
      refine lintegral_mono fun p => ?_
      by_cases hp : p.2 ≤ T
      · simpa [indicator, hp] using corr_self_le hm hind hlaw ha hpast hp
      · simp [indicator, hp]
    calc _ ≤ (z * z + 2 ^ i * z) + 2 ^ i * z := by
          refine add_le_add (h2.trans ?_) h5
          rw [h3]
          gcongr
      _ = _ := by rw [pow_succ]; ring
  have hS : MeasurableSet {ω | N ω = 0} := hN (measurableSet_singleton 0)
  have hpt : ∀ ω, z * z * {ω | N ω = 0}.indicator 1 ω + 2 * (z * N ω) ≤ N ω * N ω + z * z := by
    intro ω
    by_cases h : N ω = 0
    · simp [indicator, h]
    · simp only [indicator, mem_ofPred_eq, h, ite_false, mul_zero, zero_add]
      rw [add_comm]
      exact ennreal_two_mul_le _ _
  have hint : z * z * P {ω | N ω = 0} + 2 * (z * z) ≤ z * z + 2 ^ (i + 1) * z + z * z := by
    have h1 := lintegral_mono (μ := P) hpt
    rw [lintegral_add_right _ ((hN.const_mul _).const_mul _),
      lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS,
      lintegral_const_mul _ (hN.const_mul _), lintegral_const_mul _ hN, hN1,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at h1
    exact h1.trans (add_le_add hN2 le_rfl)
  have hzz : z * z ≠ ∞ := ENNReal.mul_ne_top hztop hztop
  have h6 : z * z * P {ω | N ω = 0} ≤ 2 ^ (i + 1) * z := by
    have h7 : z * z * P {ω | N ω = 0} + 2 * (z * z) ≤ 2 ^ (i + 1) * z + 2 * (z * z) :=
      hint.trans (le_of_eq (by ring))
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by simp) hzz)).1 h7
  change P {ω | N ω = 0} ≤ _
  rw [ENNReal.le_div_iff_mul_le (Or.inl hz0) (Or.inl hztop)]
  refine (ENNReal.mul_le_mul_iff_right hz0 hztop).1 ?_
  calc z * (P {ω | N ω = 0} * z) = z * z * P {ω | N ω = 0} := by ring
    _ ≤ 2 ^ (i + 1) * z := h6
    _ = z * 2 ^ (i + 1) := mul_comm _ _

/-- Bound for the mean number of pairs of distinct events of process `i` at the end of a chain, up
to time `T` and at most `δ` apart in time. -/
private theorem close_pairs_le (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (c i)) (ha : 0 < a) {T δ : ℝ} {i : ℕ}
    (hpast : ∀ j < i, ∀ q : SpaceTime d, q.2 ≤ T →
      horizonIntensity d L (c j) H (past L a q) ≤ 1) {B₁ B₂ : ℝ≥0∞}
    (hB₁ : ∀ p : SpaceTime d, ∫⁻ q, {q : SpaceTime d | q.2 ≤ T ∧ |p.2 - q.2| ≤ δ}.indicator 1 q *
      mean P ζ a i q ∂horizonIntensity d L (c i) H ≤ B₁)
    (hB₂ : ∀ p : SpaceTime d, horizonIntensity d L (c i) H
      {q | (q.2 ≤ T ∧ |p.2 - q.2| ≤ δ) ∧ torusDist L p.1 q.1 ≤ 2 * a * T} ≤ B₂) :
    ∫⁻ ω, ∫⁻ p, ∫⁻ q, ({p}ᶜ : Set (SpaceTime d)).indicator (fun q =>
      (closePairs d T δ).indicator 1 (p, q) *
          (chain a (fun j => ζ j ω) i p * chain a (fun j => ζ j ω) i q)) q
            ∂(ζ i ω).1 ∂(ζ i ω).1 ∂P ≤
      (∫⁻ p, {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * mean P ζ a i p
        ∂horizonIntensity d L (c i) H) * (B₁ + 2 ^ i * B₂) := by
  set ν := horizonIntensity d L (c i) H with hν
  have hTm : MeasurableSet {p : SpaceTime d | p.2 ≤ T} :=
    measurableSet_le measurable_snd measurable_const
  have hf : Measurable ({p : SpaceTime d | p.2 ≤ T}.indicator (1 : SpaceTime d → ℝ≥0∞)) :=
    measurable_one.indicator hTm
  have hmn := measurable_mean (P := P) (a := a) hm i
  let K : SpaceTime d → SpaceTime d → ℝ≥0∞ := fun p q => (closePairs d T δ).indicator 1 (p, q)
  have hK : Measurable (Function.uncurry K) :=
    measurable_one.indicator (measurableSet_closePairs _ _)
  have hKe : ∀ p q, K p q = {p : SpaceTime d | p.2 ≤ T}.indicator 1 p *
      {q : SpaceTime d | q.2 ≤ T ∧ |p.2 - q.2| ≤ δ}.indicator 1 q := fun p q => by
    by_cases h1 : p.2 ≤ T <;> by_cases h2 : q.2 ≤ T ∧ |p.2 - q.2| ≤ δ <;>
      simp [K, closePairs, indicator, h1, h2]
  have hKs : ∀ p q, K p q = K q p := fun p q => by
    simp only [K, closePairs, indicator, mem_ofPred_eq, abs_sub_comm q.2 p.2, Pi.one_apply]
    congr 1
    exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have hKT : ∀ p q, K p q ≠ 0 → p.2 ≤ T ∧ q.2 ≤ T := fun p q h => by
    have h' : (p, q) ∈ closePairs d T δ := by
      by_contra hne
      exact h (indicator_of_notMem hne _)
    exact ⟨h'.1, h'.2.1⟩
  refine (pairs_moment_chain hm hind hlaw i (h := K) hK).trans
    ((kernel_corr_le hm hind hlaw ha hpast ν hK hKs hKT).trans ?_)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [← lintegral_mul_const _ (hf.fun_mul hmn)]
    refine lintegral_mono fun p => ?_
    have hg : Measurable ({q : SpaceTime d | q.2 ≤ T ∧ |p.2 - q.2| ≤ δ}.indicator
        (1 : SpaceTime d → ℝ≥0∞)) := by
      have h1 : Measurable fun q : SpaceTime d => |p.2 - q.2| := by fun_prop
      exact measurable_one.indicator (hTm.inter (measurableSet_le h1 measurable_const))
    calc ∫⁻ q, K p q * (mean P ζ a i p * mean P ζ a i q) ∂ν
        = {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * mean P ζ a i p *
          ∫⁻ q, {q : SpaceTime d | q.2 ≤ T ∧ |p.2 - q.2| ≤ δ}.indicator 1 q *
            mean P ζ a i q ∂ν := by
          rw [← lintegral_const_mul _ (hg.fun_mul hmn)]
          exact lintegral_congr fun q => by rw [hKe]; ring
      _ ≤ _ := by gcongr; exact hB₁ p
  · rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_mul_const _ (hf.fun_mul hmn)]
    refine lintegral_mono fun p => ?_
    have h1 : ∀ q, {q : SpaceTime d | torusDist L p.1 q.1 ≤ 2 * a * T}.indicator (K p) q =
        {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * {q : SpaceTime d | (q.2 ≤ T ∧ |p.2 - q.2| ≤ δ) ∧
          torusDist L p.1 q.1 ≤ 2 * a * T}.indicator 1 q := fun q => by
      rw [indicator_apply, hKe]
      by_cases h2 : torusDist L p.1 q.1 ≤ 2 * a * T <;>
        by_cases h3 : q.2 ≤ T ∧ |p.2 - q.2| ≤ δ <;> simp [h2, h3]
    have h2 : MeasurableSet {q : SpaceTime d | (q.2 ≤ T ∧ |p.2 - q.2| ≤ δ) ∧
        torusDist L p.1 q.1 ≤ 2 * a * T} := by
      have h3 : Measurable fun q : SpaceTime d => |p.2 - q.2| := by fun_prop
      have h7 : Continuous fun q : SpaceTime d => (p.1, q.1) := by fun_prop
      exact (hTm.inter (measurableSet_le h3 measurable_const)).inter
        (measurableSet_le ((continuous_torusDist L).comp h7).measurable measurable_const)
    simp_rw [h1]
    rw [lintegral_const_mul _ (measurable_one.indicator h2), lintegral_indicator_one h2]
    calc _ ≤ {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * B₂ * mean P ζ a i p := by
          gcongr; exact hB₂ p
      _ = _ := by ring

end random

end

/-! ### Explicit means -/

section

variable {d : ℕ} {L H : ℝ}

/-- Intensity of the events with site in `B` and time in `S`. -/
private theorem intensity_prod_le (c : ℝ) (B : Set (Fin d → ℝ)) (S : Set ℝ) :
    horizonIntensity d L c H (B ×ˢ S) ≤
      ENNReal.ofReal c * (volume.restrict (cube d L) B * volume S) := by
  rw [horizonIntensity_eq, smul_apply, Measure.prod_prod, ENNReal.smul_def, smul_eq_mul]
  exact mul_le_mul_right (mul_le_mul_right (Measure.restrict_le_self _) _) _

private theorem volume_torusBall' {r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hr : r < L / 2)
    (x : Fin d → ℝ) :
    volume.restrict (cube d L) {y | torusDist L x y ≤ r} =
      ENNReal.ofReal (unitBallVolume d * r ^ d) := by
  rw [← volume_torusBall hL hr0 hr x]
  simp_rw [torusDist_comm L x]

private theorem measurableSet_near (x : Fin d → ℝ) (r : ℝ) :
    MeasurableSet {q : SpaceTime d | torusDist L x q.1 ≤ r} := by
  have h : Continuous fun q : SpaceTime d => (x, q.1) := by fun_prop
  exact measurableSet_le ((continuous_torusDist L).comp h).measurable measurable_const

private theorem measurableSet_close (s δ : ℝ) :
    MeasurableSet {q : SpaceTime d | |s - q.2| ≤ δ} := by
  have h : Measurable fun q : SpaceTime d => |s - q.2| := by fun_prop
  exact measurableSet_le h measurable_const

/-- Intensity of the events at distance at most `r` from a site, with time in `S`. -/
private theorem intensity_cylinder_le (c : ℝ) {r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hr : r < L / 2)
    (x : Fin d → ℝ) (S : Set ℝ) :
    horizonIntensity d L c H {q | torusDist L x q.1 ≤ r ∧ q.2 ∈ S} ≤
      ENNReal.ofReal c * (ENNReal.ofReal (unitBallVolume d * r ^ d) * volume S) := by
  rw [← volume_torusBall' hL hr0 hr x]
  exact intensity_prod_le c {y | torusDist L x y ≤ r} S

private theorem intensity_past_le {c a T : ℝ} (hL : 0 < L) (ha : 0 < a) (hT : 0 ≤ T)
    (haT : a * T < L / 2) {q : SpaceTime d} (hq : q.2 ≤ T) :
    horizonIntensity d L c H (past L a q) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (unitBallVolume d * (a * T) ^ d) * ENNReal.ofReal T) := by
  refine (measure_mono_ae ?_).trans ((intensity_cylinder_le c hL (by positivity) haT q.1
    (Icc 0 T)).trans_eq (by rw [Real.volume_Icc, sub_zero]))
  filter_upwards [ae_intensity d L c H] with p hp hpq
  have h1 : torusDist L q.1 p.1 ≤ a * (q.2 - p.2) := hpq
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left (by linarith [hp.2.1]) ha.le), hp.2.1.le,
    (past_time_le ha hpq).trans hq⟩

private theorem intensity_near_le {c r T : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hr : r < L / 2)
    (x : Fin d → ℝ) :
    horizonIntensity d L c H {q | q.2 ≤ T ∧ torusDist L x q.1 ≤ r} ≤
      ENNReal.ofReal c * (ENNReal.ofReal (unitBallVolume d * r ^ d) * ENNReal.ofReal T) := by
  refine (measure_mono_ae ?_).trans ((intensity_cylinder_le c hL hr0 hr x
    (Icc 0 T)).trans_eq (by rw [Real.volume_Icc, sub_zero]))
  filter_upwards [ae_intensity d L c H] with p hp hpq
  exact ⟨hpq.2, hp.2.1.le, hpq.1⟩

private theorem intensity_near_close_le {c r T δ : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hr : r < L / 2)
    (x : Fin d → ℝ) (s : ℝ) :
    horizonIntensity d L c H {q | (q.2 ≤ T ∧ |s - q.2| ≤ δ) ∧ torusDist L x q.1 ≤ r} ≤
      ENNReal.ofReal c *
        (ENNReal.ofReal (unitBallVolume d * r ^ d) * ENNReal.ofReal (2 * δ)) := by
  refine (measure_mono ?_).trans ((intensity_cylinder_le c hL hr0 hr x
    (Icc (s - δ) (s + δ))).trans_eq (by rw [Real.volume_Icc]; ring_nf))
  rintro q ⟨⟨-, h1⟩, h2⟩
  have h3 := abs_le.1 h1
  exact ⟨h2, by linarith, by linarith⟩

private theorem intensity_close_le {c T δ : ℝ} (hL : 0 < L) (s : ℝ) :
    horizonIntensity d L c H {q | q.2 ≤ T ∧ |s - q.2| ≤ δ} ≤
      ENNReal.ofReal c * (ENNReal.ofReal (L ^ d) * ENNReal.ofReal (2 * δ)) := by
  refine (measure_mono (t := univ ×ˢ Icc (s - δ) (s + δ)) ?_).trans
    ((intensity_prod_le c _ _).trans_eq ?_)
  · rintro q ⟨-, h1⟩
    have h3 := abs_le.1 h1
    exact ⟨mem_univ _, by linarith, by linarith⟩
  · rw [Measure.restrict_apply_univ, volume_cube d hL.le, Real.volume_Icc]
    ring_nf

private theorem continuous_volumeApprox (d : ℕ) (N a : ℝ) (μ : ℕ → ℝ) (j : ℕ) :
    Continuous (volumeApprox d N a μ j) := by
  have : volumeApprox d N a μ j = fun t => _ := funext fun t => volumeApprox_eq d N a μ j t
  rw [this]
  fun_prop

private theorem volumeApprox_nonneg {N a : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a) {μ : ℕ → ℝ}
    (hμ : ∀ i, 1 ≤ i → 0 < μ i) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ volumeApprox d N a μ j t := by
  rw [volumeApprox_eq]
  have h1 : 0 ≤ ∏ i ∈ Finset.Icc 1 j, μ i :=
    Finset.prod_nonneg fun i hi => (hμ i (Finset.mem_Icc.1 hi).1).le
  have := unitBallVolume_pos d
  positivity

private theorem volumeApprox_mono {N a : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a) {μ : ℕ → ℝ}
    (hμ : ∀ i, 1 ≤ i → 0 < μ i) (j : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    volumeApprox d N a μ j s ≤ volumeApprox d N a μ j t := by
  rw [volumeApprox_eq, volumeApprox_eq]
  have h1 : 0 ≤ ∏ i ∈ Finset.Icc 1 j, μ i :=
    Finset.prod_nonneg fun i hi => (hμ i (Finset.mem_Icc.1 hi).1).le
  have := unitBallVolume_pos d
  gcongr

section random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : ℕ → Ω → Config d L H} {μ : ℕ → ℝ} {a : ℝ}

/-- As long as no ball wraps around the torus, the mean number of chains is given by the
deterministic volumes `volumeApprox`. -/
private theorem mean_eq (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (μ (i + 1))) (hL : 0 < L) (ha : 0 < a)
    (hμ : ∀ i, 1 ≤ i → 0 < μ i) (haH : a * H < L / 2) (i : ℕ) {q : SpaceTime d}
    (hq1 : q.1 ∈ cube d L) (hq0 : 0 ≤ q.2) (hqH : q.2 ≤ H) :
    mean P ζ a i q = ENNReal.ofReal (volumeApprox d (L ^ d) a μ i q.2 / L ^ d) := by
  have hLd : 0 < L ^ d := by positivity
  have hγ := unitBallVolume_pos d
  induction i generalizing q with
  | zero =>
    rw [mean_zero, indicator_of_mem hq1]
    simp [volumeApprox, hLd.ne']
  | succ i ih =>
    have hF : Measurable fun p => (past L a q).indicator (1 : SpaceTime d → ℝ≥0∞) p *
        mean P ζ a i p := (measurable_past_ind_right q).mul (measurable_mean hm i)
    have hvc := continuous_volumeApprox d (L ^ d) a μ i
    have hv0 := fun {t : ℝ} (ht : 0 ≤ t) => volumeApprox_nonneg (d := d) hLd.le ha.le hμ i ht
    have hμi := hμ (i + 1) (by omega)
    rw [mean_succ hm hind hlaw, indicator_of_mem hq1, Pi.one_apply, one_mul]
    have hslice : ∀ t ∈ Icc 0 H, ∫⁻ y in cube d L, (past L a q).indicator 1 (y, t) *
        mean P ζ a i (y, t) = (Icc 0 q.2).indicator (fun t => ENNReal.ofReal
          (unitBallVolume d * (a * (q.2 - t)) ^ d *
            (volumeApprox d (L ^ d) a μ i t / L ^ d))) t := by
      intro t ht
      have h1 : ∫⁻ y in cube d L, (past L a q).indicator 1 (y, t) * mean P ζ a i (y, t) =
          ∫⁻ y in cube d L, {y | (y, t) ∈ past L a q}.indicator 1 y *
            ENNReal.ofReal (volumeApprox d (L ^ d) a μ i t / L ^ d) := by
        refine setLIntegral_congr_fun (measurableSet_cube d L) fun y hy => ?_
        rw [ih (q := (y, t)) hy ht.1 ht.2]
        rfl
      have hms : MeasurableSet {y : Fin d → ℝ | (y, t) ∈ past L a q} := by
        have h2 : Measurable fun y : Fin d → ℝ => ((y, t) : SpaceTime d) := by fun_prop
        exact h2 (measurableSet_past L a q)
      rw [h1, lintegral_mul_const _ (measurable_one.indicator hms), lintegral_indicator_one hms]
      by_cases htq : t ≤ q.2
      · rw [indicator_of_mem (⟨ht.1, htq⟩ : t ∈ Icc 0 q.2)]
        have h2 : a * (q.2 - t) < L / 2 := by
          refine lt_of_le_of_lt ?_ haH
          exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) ha.le
        rw [show {y : Fin d → ℝ | (y, t) ∈ past L a q} =
          {y | torusDist L q.1 y ≤ a * (q.2 - t)} from rfl,
          volume_torusBall' hL (mul_nonneg ha.le (by linarith)) h2,
          ← ENNReal.ofReal_mul (mul_nonneg hγ.le (pow_nonneg (mul_nonneg ha.le (by linarith)) _))]
      · have h0 : {y : Fin d → ℝ | (y, t) ∈ past L a q} = ∅ := by
          ext y
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hy => htq (past_time_le ha hy)
        rw [h0, measure_empty, zero_mul, indicator_of_notMem (s := Icc 0 q.2) (fun h => htq h.2)]
    rw [lintegral_intensity hF hslice, setLIntegral_indicator measurableSet_Icc,
      inter_eq_left.2 (Icc_subset_Icc_right hqH)]
    have hg0 : ∀ t ∈ Icc 0 q.2, 0 ≤ unitBallVolume d * (a * (q.2 - t)) ^ d *
        (volumeApprox d (L ^ d) a μ i t / L ^ d) := fun t ht =>
      mul_nonneg (mul_nonneg hγ.le (pow_nonneg (mul_nonneg ha.le (by linarith [ht.2])) _))
        (div_nonneg (hv0 ht.1) hLd.le)
    have hgc : Continuous fun t => unitBallVolume d * (a * (q.2 - t)) ^ d *
        (volumeApprox d (L ^ d) a μ i t / L ^ d) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal hgc.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hg0)), ← ENNReal.ofReal_mul hμi.le,
      volumeApprox, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq0,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring

/-- Mean number of events of process `i` at the end of a chain, before time `T`. -/
private theorem mean_mass (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (μ (i + 1))) (hL : 0 < L) (ha : 0 < a)
    (hμ : ∀ i, 1 ≤ i → 0 < μ i) (haH : a * H < L / 2) (i : ℕ) {T : ℝ} (hT : 0 ≤ T) (hTH : T ≤ H) :
    ∫⁻ p, {p : SpaceTime d | p.2 ≤ T}.indicator 1 p * mean P ζ a i p
      ∂horizonIntensity d L (μ (i + 1)) H =
        ENNReal.ofReal (∫ t in (0 : ℝ)..T, μ (i + 1) * volumeApprox d (L ^ d) a μ i t) := by
  have hLd : 0 < L ^ d := by positivity
  have hTm : MeasurableSet {p : SpaceTime d | p.2 ≤ T} :=
    measurableSet_le measurable_snd measurable_const
  have hF : Measurable fun p => {p : SpaceTime d | p.2 ≤ T}.indicator (1 : SpaceTime d → ℝ≥0∞) p *
      mean P ζ a i p := (measurable_one.indicator hTm).mul (measurable_mean hm i)
  have hvc := continuous_volumeApprox d (L ^ d) a μ i
  have hv0 := fun {t : ℝ} (ht : 0 ≤ t) => volumeApprox_nonneg (d := d) hLd.le ha.le hμ i ht
  have hμi := hμ (i + 1) (by omega)
  have hslice : ∀ t ∈ Icc 0 H, ∫⁻ y in cube d L, {p : SpaceTime d | p.2 ≤ T}.indicator 1 (y, t) *
      mean P ζ a i (y, t) = (Icc 0 T).indicator (fun t => ENNReal.ofReal
        (volumeApprox d (L ^ d) a μ i t)) t := by
    intro t ht
    by_cases htT : t ≤ T
    · rw [indicator_of_mem (⟨ht.1, htT⟩ : t ∈ Icc 0 T)]
      have h1 : ∫⁻ y in cube d L, {p : SpaceTime d | p.2 ≤ T}.indicator 1 (y, t) *
          mean P ζ a i (y, t) = ∫⁻ y in cube d L,
            ENNReal.ofReal (volumeApprox d (L ^ d) a μ i t / L ^ d) := by
        refine setLIntegral_congr_fun (measurableSet_cube d L) fun y hy => ?_
        rw [mean_eq hm hind hlaw hL ha hμ haH i (q := (y, t)) hy ht.1 ht.2]
        simp [indicator, htT]
      rw [h1, setLIntegral_const, volume_cube d hL.le,
        ← ENNReal.ofReal_mul (div_nonneg (hv0 ht.1) hLd.le), div_mul_cancel₀ _ hLd.ne']
    · rw [indicator_of_notMem (s := Icc 0 T) (fun h => htT h.2)]
      simp [indicator, htT]
  rw [lintegral_intensity hF hslice, setLIntegral_indicator measurableSet_Icc,
    inter_eq_left.2 (Icc_subset_Icc_right hTH),
    ← ofReal_integral_eq_lintegral_ofReal hvc.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t ht => hv0 ht.1)),
    ← ENNReal.ofReal_mul hμi.le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_const_mul]

end random

end

/-! ### The first mutation of the last nucleating type -/

section

variable {d : ℕ} {L H : ℝ}

section random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : ℕ → Ω → Config d L H} {μ : ℕ → ℝ} {a : ℝ}

/-- The first event of type `i + 1` comes before time `T` and is isolated for a further time `δ`,
except on an event whose probability is controlled by the volume approximations. -/
private theorem first_stage_bound (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (μ (i + 1))) (hL : 0 < L) (ha : 0 < a)
    (hμ : ∀ i, 1 ≤ i → 0 < μ i) (haH : 2 * a * H < L / 2) (i : ℕ) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 ≤ δ) (hTH : T + δ ≤ H) (hsmall : ∀ j, 1 ≤ j → j ≤ i + 1 →
      μ j * (unitBallVolume d * (2 * a * (T + δ)) ^ d * (T + δ)) ≤ 1)
    (hz : 0 < ∫ t in (0 : ℝ)..T, μ (i + 1) * volumeApprox d (L ^ d) a μ i t) :
    P {ω | ¬ (IsFirst a (fun j => ζ j ω) i δ (firstChain a (fun j => ζ j ω) i) ∧
        (firstChain a (fun j => ζ j ω) i).2 ≤ T)} ≤
      ENNReal.ofReal (2 ^ (i + 1) / ∫ t in (0 : ℝ)..T, μ (i + 1) * volumeApprox d (L ^ d) a μ i t) +
      ENNReal.ofReal ((∫ t in (0 : ℝ)..(T + δ), μ (i + 1) * volumeApprox d (L ^ d) a μ i t) *
        (μ (i + 1) * (2 * δ) * (volumeApprox d (L ^ d) a μ i (T + δ) +
          2 ^ i * (unitBallVolume d * (2 * a * (T + δ)) ^ d)))) := by
  have hLd : 0 < L ^ d := by positivity
  have hγ := unitBallVolume_pos d
  have hTδ : 0 < T + δ := by linarith
  have hH : 0 < H := by linarith
  have hμi := hμ (i + 1) (by omega)
  have haH' : a * H < L / 2 := by
    have : 0 < a * H := by positivity
    linarith
  have haT : 2 * a * (T + δ) < L / 2 := lt_of_le_of_lt (by gcongr) haH
  have haT' : a * (T + δ) < L / 2 := by
    have : 0 < a * (T + δ) := by positivity
    linarith
  have hv0 := fun {t : ℝ} (ht : 0 ≤ t) => volumeApprox_nonneg (d := d) hLd.le ha.le hμ i ht
  have hpast : ∀ j < i, ∀ q : SpaceTime d, q.2 ≤ T + δ →
      horizonIntensity d L (μ (j + 1)) H (past L a q) ≤ 1 := by
    intro j hj q hq
    have hμj := hμ (j + 1) (by omega)
    refine (intensity_past_le hL ha hTδ.le haT' hq).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hμj.le]
    refine ENNReal.ofReal_le_one.2 (le_trans ?_ (hsmall (j + 1) (by omega) (by omega)))
    gcongr
    linarith
  have hnear : ∀ p : SpaceTime d, horizonIntensity d L (μ (i + 1)) H
      {q | q.2 ≤ T + δ ∧ torusDist L p.1 q.1 ≤ 2 * a * (T + δ)} ≤ 1 := by
    intro p
    refine (intensity_near_le hL (by positivity) haT p.1).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hμi.le]
    exact ENNReal.ofReal_le_one.2 (hsmall (i + 1) (by omega) le_rfl)
  have hTT : T ≤ T + δ := by linarith
  have hnear' : ∀ p : SpaceTime d, horizonIntensity d L (μ (i + 1)) H
      {q | q.2 ≤ T ∧ torusDist L p.1 q.1 ≤ 2 * a * T} ≤ 1 := fun p => by
    refine (measure_mono ?_).trans (hnear p)
    exact fun q hq => ⟨hq.1.trans hTT, hq.2.trans (by gcongr)⟩
  refine (firstChain_bad_le hm i T δ).trans (add_le_add ?_ ?_)
  · have h := no_chain_le hm hind hlaw ha (T := T) (i := i)
      (fun j hj q hq => hpast j hj q (hq.trans hTT)) hnear' rfl
      (by rw [mean_mass hm hind hlaw hL ha hμ haH' i hT.le (by linarith)]
          exact (ENNReal.ofReal_pos.2 hz).ne')
      (by rw [mean_mass hm hind hlaw hL ha hμ haH' i hT.le (by linarith)]
          exact ENNReal.ofReal_ne_top)
    refine h.trans (le_of_eq ?_)
    rw [mean_mass hm hind hlaw hL ha hμ haH' i hT.le (by linarith),
      ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  · have h := close_pairs_le hm hind hlaw ha (T := T + δ) (δ := δ) (i := i) hpast
      (B₁ := ENNReal.ofReal (volumeApprox d (L ^ d) a μ i (T + δ) / L ^ d) *
        (ENNReal.ofReal (μ (i + 1)) * (ENNReal.ofReal (L ^ d) * ENNReal.ofReal (2 * δ))))
      (B₂ := ENNReal.ofReal (μ (i + 1)) * (ENNReal.ofReal (unitBallVolume d *
        (2 * a * (T + δ)) ^ d) * ENNReal.ofReal (2 * δ))) (fun p => ?_)
      (fun p => intensity_near_close_le hL (by positivity) haT p.1 p.2)
    · refine h.trans (le_of_eq ?_)
      have hint : 0 ≤ ∫ t in (0 : ℝ)..(T + δ), μ (i + 1) * volumeApprox d (L ^ d) a μ i t :=
        intervalIntegral.integral_nonneg hTδ.le fun t ht => mul_nonneg hμi.le (hv0 ht.1)
      have hv := hv0 hTδ.le
      rw [mean_mass hm hind hlaw hL ha hμ haH' i hTδ.le hTH, ENNReal.ofReal_mul hint]
      congr 1
      have h2 : (2 : ℝ≥0∞) ^ i = ENNReal.ofReal (2 ^ i) := by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
      rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp
    · have hS : MeasurableSet {q : SpaceTime d | q.2 ≤ T + δ ∧ |p.2 - q.2| ≤ δ} :=
        (measurableSet_le measurable_snd measurable_const).inter (measurableSet_close _ _)
      calc _ ≤ ∫⁻ q, ENNReal.ofReal (volumeApprox d (L ^ d) a μ i (T + δ) / L ^ d) *
            {q : SpaceTime d | q.2 ≤ T + δ ∧ |p.2 - q.2| ≤ δ}.indicator 1 q
              ∂horizonIntensity d L (μ (i + 1)) H := by
            refine lintegral_mono_ae ((ae_intensity d L (μ (i + 1)) H).mono fun q hq => ?_)
            by_cases h1 : q.2 ≤ T + δ ∧ |p.2 - q.2| ≤ δ
            · rw [mean_eq hm hind hlaw hL ha hμ haH' i hq.1 hq.2.1.le hq.2.2, mul_comm]
              gcongr
              exact volumeApprox_mono hLd.le ha.le hμ i hq.2.1.le h1.1
            · simp [indicator, h1]
        _ ≤ _ := by
            rw [lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS]
            gcongr
            exact intensity_close_le hL p.2

end random

end

/-! ### The future of an event -/

section

variable {d : ℕ} {L H : ℝ}

/-- The events that can be reached from the event `p` at speed `a`. -/
private def future (L a : ℝ) (p : SpaceTime d) : Set (SpaceTime d) :=
  {q | torusDist L q.1 p.1 ≤ a * (q.2 - p.2)}

private theorem mem_future_iff {a : ℝ} {p q : SpaceTime d} : q ∈ future L a p ↔ p ∈ past L a q := by
  simp only [future, past, mem_ofPred_eq]

private theorem future_time_le {a : ℝ} (ha : 0 < a) {p q : SpaceTime d} (h : q ∈ future L a p) :
    p.2 ≤ q.2 := past_time_le ha (mem_future_iff.1 h)

private theorem torusDist_le_of_mem_future {a : ℝ} {p q : SpaceTime d} (h : q ∈ future L a p) :
    torusDist L p.1 q.1 ≤ a * (q.2 - p.2) := (torusDist_comm L p.1 q.1).trans_le h

private theorem measurableSet_future_prod (L a : ℝ) :
    MeasurableSet {z : SpaceTime d × SpaceTime d | z.2 ∈ future L a z.1} := by
  simp only [mem_future_iff]
  exact measurable_swap (measurableSet_prec L a)

private theorem measurableSet_future (L a : ℝ) (p : SpaceTime d) :
    MeasurableSet (future L a p) := by
  have h : Measurable fun q : SpaceTime d => (p, q) := measurable_const.prodMk measurable_id
  exact h (measurableSet_future_prod L a)

/-- Volume of the sites in the future of `p` at time `t` and at distance at most `r`. -/
private theorem slice_future {a T r : ℝ} (hL : 0 < L) (ha : 0 < a) (haT : a * T < L / 2)
    (hr : 0 ≤ r) (p : SpaceTime d) {t : ℝ} (ht : t ≤ p.2 + T) :
    volume.restrict (cube d L) {y | (y, t) ∈ future L a p ∧ torusDist L p.1 y ≤ r} =
      (Ici p.2).indicator (fun t => ENNReal.ofReal
        (unitBallVolume d * (min (a * (t - p.2)) r) ^ d)) t := by
  by_cases htp : p.2 ≤ t
  · rw [indicator_of_mem (s := Ici p.2) htp, ← volume_torusBall' hL
      (le_min (mul_nonneg ha.le (by linarith)) hr) ((min_le_left _ _).trans_lt
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) ha.le) haT)) p.1]
    congr 1
    ext y
    change torusDist L y p.1 ≤ a * (t - p.2) ∧ _ ↔ _
    rw [torusDist_comm L y p.1]
    exact le_min_iff.symm
  · rw [indicator_of_notMem (s := Ici p.2) htp]
    have h0 : {y : Fin d → ℝ | (y, t) ∈ future L a p ∧ torusDist L p.1 y ≤ r} = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h1 : (y, t) ∈ future L a p := hy.1
      exact htp (future_time_le ha h1)
    rw [h0, measure_empty]

/-- Integral of a function of the elapsed time over the events in the future of `p`, before time
`p.2 + T` and at distance at most `r`. -/
private theorem lintegral_future {c a T r : ℝ} (hL : 0 < L) (ha : 0 < a)
    (haT : a * T < L / 2) (hr : 0 ≤ r) {p : SpaceTime d} (hp0 : 0 ≤ p.2) (hpH : p.2 + T ≤ H)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q in {q | q ∈ future L a p ∧ q.2 < p.2 + T ∧ torusDist L p.1 q.1 ≤ r}, g (q.2 - p.2)
        ∂horizonIntensity d L c H =
      ENNReal.ofReal c * ∫⁻ t in Ico 0 T, ENNReal.ofReal
        (unitBallVolume d * (min (a * t) r) ^ d) * g t := by
  have hB : MeasurableSet {q : SpaceTime d | q ∈ future L a p ∧ q.2 < p.2 + T ∧
      torusDist L p.1 q.1 ≤ r} :=
    (measurableSet_future L a p).inter
      ((measurableSet_lt measurable_snd measurable_const).inter (measurableSet_near p.1 r))
  have hgp : Measurable fun q : SpaceTime d => g (q.2 - p.2) :=
    hg.comp (measurable_snd.sub_const _)
  have hslice : ∀ t ∈ Icc 0 H, ∫⁻ y in cube d L, {q : SpaceTime d | q ∈ future L a p ∧
      q.2 < p.2 + T ∧ torusDist L p.1 q.1 ≤ r}.indicator (fun q => g (q.2 - p.2)) (y, t) =
        (Ico p.2 (p.2 + T)).indicator (fun t => ENNReal.ofReal
          (unitBallVolume d * (min (a * (t - p.2)) r) ^ d) * g (t - p.2)) t := by
    intro t ht
    by_cases htT : t < p.2 + T
    · have h1 : ∀ y : Fin d → ℝ, {q : SpaceTime d | q ∈ future L a p ∧
          q.2 < p.2 + T ∧ torusDist L p.1 q.1 ≤ r}.indicator (fun q => g (q.2 - p.2)) (y, t) =
          {y | (y, t) ∈ future L a p ∧ torusDist L p.1 y ≤ r}.indicator 1 y * g (t - p.2) := by
        intro y
        by_cases h2 : (y, t) ∈ future L a p <;> by_cases h3 : torusDist L p.1 y ≤ r <;>
          simp [indicator, h2, h3, htT]
      have hms : MeasurableSet {y : Fin d → ℝ | (y, t) ∈ future L a p ∧ torusDist L p.1 y ≤ r} := by
        have h2 : Measurable fun y : Fin d → ℝ => ((y, t) : SpaceTime d) := by fun_prop
        exact (h2 (measurableSet_future L a p)).inter (h2 (measurableSet_near p.1 r))
      simp_rw [h1]
      rw [lintegral_mul_const _ (measurable_one.indicator hms), lintegral_indicator_one hms,
        slice_future hL ha haT hr p htT.le]
      by_cases htp : p.2 ≤ t
      · rw [indicator_of_mem (s := Ici p.2) htp, indicator_of_mem (s := Ico p.2 (p.2 + T))
          ⟨htp, htT⟩]
      · rw [indicator_of_notMem (s := Ici p.2) htp, zero_mul,
          indicator_of_notMem (s := Ico p.2 (p.2 + T)) fun h => htp h.1]
    · rw [indicator_of_notMem (s := Ico p.2 (p.2 + T)) fun h => htT h.2]
      simp [indicator, htT]
  have hsub : Ico p.2 (p.2 + T) ⊆ Icc 0 H := fun t ht => ⟨hp0.trans ht.1, ht.2.le.trans hpH⟩
  rw [← lintegral_indicator hB, lintegral_intensity (hgp.indicator hB) hslice,
    setLIntegral_indicator measurableSet_Ico, inter_eq_left.2 hsub,
    ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
    ← lintegral_add_right_eq_self _ p.2]
  congr 1
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ico 0 T
  · rw [indicator_of_mem ht, indicator_of_mem (s := Ico p.2 (p.2 + T))
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_right]
  · rw [indicator_of_notMem ht, indicator_of_notMem (s := Ico p.2 (p.2 + T))
      fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩]

/-- Intensity of the future of an event before a given time. -/
private theorem intensity_future {c a T : ℝ} (hc : 0 < c) (hL : 0 < L) (ha : 0 < a) (hT : 0 ≤ T)
    (haT : a * T < L / 2) {p : SpaceTime d} (hp0 : 0 ≤ p.2) (hpH : p.2 + T ≤ H) :
    horizonIntensity d L c H (future L a p ∩ {q | q.2 < p.2 + T}) =
      ENNReal.ofReal (unitBallVolume d / (d + 1) * c * a ^ d * T ^ (d + 1)) := by
  have hγ := unitBallVolume_pos d
  have h := lintegral_future (d := d) (c := c) hL ha haT (r := a * T) (by positivity) hp0 hpH
    (g := fun _ => 1) measurable_const
  simp only [lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_one] at h
  have hset : {q : SpaceTime d | q ∈ future L a p ∧ q.2 < p.2 + T ∧ torusDist L p.1 q.1 ≤ a * T} =
      future L a p ∩ {q | q.2 < p.2 + T} := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    have h2 : q.2 < p.2 + T := h.2
    exact (torusDist_le_of_mem_future h.1).trans
      (mul_le_mul_of_nonneg_left (by linarith) ha.le)
  rw [hset] at h
  rw [h, ← integral_ballRate, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal,
    ← lintegral_const_mul]
  · refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    rw [min_eq_left (mul_le_mul_of_nonneg_left ht.2.le ha.le), ← ENNReal.ofReal_mul hc.le,
      mul_assoc]
  · fun_prop
  · have : Continuous fun r => c * unitBallVolume d * (a * r) ^ d := by fun_prop
    exact this.integrableOn_Icc.mono_set Ico_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun t ht => ?_)
    have := ht.1
    simp only [Pi.zero_apply]
    positivity

/-- Probability that the first event of a Poisson process of rate `c` in the future of a given event
comes within time `T` and at distance at most `r`; see `prob_hit`. -/
private noncomputable def hitLaw (d : ℕ) (c a T r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal c * ∫⁻ t in Ico 0 T, ENNReal.ofReal (unitBallVolume d * (min (a * t) r) ^ d) *
    ENNReal.ofReal (Real.exp (-(unitBallVolume d / (d + 1) * c * a ^ d * t ^ (d + 1))))

/-- `hitLaw` as the mean number of events in the future of `p`, before time `p.2 + T` and at
distance at most `r`, that no other event in the future of `p` precedes. -/
private theorem law_hit {π : Measure (Config d L H)} {c a T r : ℝ} (hπ : IsPoissonLaw π c)
    (hc : 0 < c) (hL : 0 < L) (ha : 0 < a) (haT : a * T < L / 2) (hr : 0 ≤ r) {p : SpaceTime d}
    (hp0 : 0 ≤ p.2) (hpH : p.2 + T ≤ H) :
    ∫⁻ m, m.1 {q | (q ∈ future L a p ∧ q.2 < p.2 + T ∧ torusDist L p.1 q.1 ≤ r) ∧
      m.1 (future L a p ∩ {q' | q'.2 < q.2}) = 0} ∂π = hitLaw d c a T r := by
  have hγ := unitBallVolume_pos d
  have hB : MeasurableSet {q : SpaceTime d | q ∈ future L a p ∧ q.2 < p.2 + T ∧
      torusDist L p.1 q.1 ≤ r} :=
    (measurableSet_future L a p).inter
      ((measurableSet_lt measurable_snd measurable_const).inter (measurableSet_near p.1 r))
  rw [hitLaw, ← lintegral_future hL ha haT hr hp0 hpH (by fun_prop)]
  refine (law_first hπ hB (measurableSet_future L a p)).trans ?_
  refine setLIntegral_congr_fun hB fun q hq => ?_
  have h1 : p.2 ≤ q.2 := future_time_le ha hq.1
  have h4 : q.2 < p.2 + T := hq.2.1
  have h2 : p.2 + (q.2 - p.2) = q.2 := by ring
  have h3 := intensity_future (d := d) (L := L) (H := H) hc hL ha (T := q.2 - p.2) (by linarith)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) ha.le) haT) hp0 (by linarith)
  rw [h2] at h3
  rw [h3, ENNReal.toReal_ofReal]
  have : 0 ≤ q.2 - p.2 := by linarith
  positivity

end

/-! ### The first event in the future of a random event -/

section

variable {d : ℕ} {L H : ℝ}

attribute [local irreducible] future past

/-- The first event of a configuration in the future of `p`. -/
private noncomputable def nextPt (a : ℝ) (p : SpaceTime d) (m : Config d L H) : SpaceTime d :=
  firstPt (cut m (future L a p))

private theorem measurable_nextPt (a : ℝ) :
    Measurable fun z : SpaceTime d × Config d L H => nextPt a z.1 z.2 := by
  refine measurable_firstPt.comp (measurable_cut (X := SpaceTime d × Config d L H) measurable_snd
    (R := fun z => future L a z.1) ?_)
  have h : Measurable fun w : (SpaceTime d × Config d L H) × SpaceTime d => (w.1.1, w.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact h (measurableSet_future_prod L a)

/-- The first event in the future of `p` comes before time `p.2 + T`, at distance at most `r`. -/
private def Hit (a T r : ℝ) (p : SpaceTime d) (m : Config d L H) : Prop :=
  nextPt a p m ∈ pts m ∧ nextPt a p m ∈ future L a p ∧ (nextPt a p m).2 < p.2 + T ∧
    torusDist L p.1 (nextPt a p m).1 ≤ r

/-- The first event in the future of `p` comes before time `p.2 + T - δ`, and is followed by no
other event in the future of `p` within time `δ`. -/
private def StageGood (a T δ : ℝ) (p : SpaceTime d) (m : Config d L H) : Prop :=
  nextPt a p m ∈ pts m ∧ nextPt a p m ∈ future L a p ∧ (nextPt a p m).2 + δ ≤ p.2 + T ∧
    ∀ q ∈ pts m, q ∈ future L a p → q ≠ nextPt a p m → q.2 ≤ p.2 + T →
      (nextPt a p m).2 + δ < q.2

private theorem nextPt_spec {a : ℝ} {p : SpaceTime d} {m : Config d L H} {q : SpaceTime d}
    (hq : q ∈ pts m) (hqp : q ∈ future L a p) :
    (nextPt a p m ∈ pts m ∧ nextPt a p m ∈ future L a p) ∧
      ∀ r ∈ pts m, r ∈ future L a p → r ≠ nextPt a p m → (nextPt a p m).2 < r.2 := by
  obtain ⟨h1, h2⟩ := firstPt_spec (m := cut m (future L a p)) ⟨q, mem_pts_cut.2 ⟨hq, hqp⟩⟩
  exact ⟨mem_pts_cut.1 h1, fun r hr hrp hne => h2 r (mem_pts_cut.2 ⟨hr, hrp⟩) hne⟩

open Classical in
/-- The number of events counted in `law_hit` is `1` when `Hit` holds and `0` otherwise. -/
private theorem count_hit {a T r : ℝ} (p : SpaceTime d) (m : Config d L H) :
    m.1 {q | (q ∈ future L a p ∧ q.2 < p.2 + T ∧ torusDist L p.1 q.1 ≤ r) ∧
      m.1 (future L a p ∩ {q' | q'.2 < q.2}) = 0} = if Hit a T r p m then 1 else 0 := by
  have hkey : ∀ q ∈ pts m, q ∈ future L a p → m.1 (future L a p ∩ {q' | q'.2 < q.2}) = 0 →
      q = nextPt a p m := by
    intro q hq hqp h0
    by_contra hne
    obtain ⟨h1, h2⟩ := nextPt_spec hq hqp
    exact (config_eq_zero_iff _ _).1 h0 _ h1.1 ⟨h1.2, h2 q hq hqp hne⟩
  rw [config_apply]
  by_cases h : Hit a T r p m
  · rw [ite_eq_left h]
    have : (pts m).filter (· ∈ {q : SpaceTime d | (q ∈ future L a p ∧ q.2 < p.2 + T ∧
        torusDist L p.1 q.1 ≤ r) ∧ m.1 (future L a p ∩ {q' | q'.2 < q.2}) = 0}) =
          {nextPt a p m} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, h1, h2⟩
        exact hkey q hq h1.1 h2
      · rintro rfl
        refine ⟨h.1, ⟨h.2.1, h.2.2⟩, (config_eq_zero_iff _ _).2 fun q' hq' hlt => ?_⟩
        have hlt' : q'.2 < (nextPt a p m).2 := hlt.2
        have h3 := (nextPt_spec h.1 h.2.1).2 q' hq' hlt.1
          (fun he => absurd hlt' (by rw [he]; exact lt_irrefl _))
        exact lt_asymm h3 hlt'
    rw [this]; simp
  · rw [ite_eq_right h]
    have : (pts m).filter (· ∈ {q : SpaceTime d | (q ∈ future L a p ∧ q.2 < p.2 + T ∧
        torusDist L p.1 q.1 ≤ r) ∧ m.1 (future L a p ∩ {q' | q'.2 < q.2}) = 0}) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun q hq h1 => h ?_
      have h2 := hkey q hq h1.1.1 h1.2
      rw [Hit, ← h2]
      exact ⟨hq, h1.1⟩
    rw [this]; simp

/-- Pairs of events in the future of `p`, before time `p.2 + T`, whose times differ by at most
`δ`. -/
private def futurePairs (L a T δ : ℝ) (p : SpaceTime d) : Set (SpaceTime d × SpaceTime d) :=
  {z | (z.1 ∈ future L a p ∧ z.1.2 ≤ p.2 + T) ∧ (z.2 ∈ future L a p ∧ z.2.2 ≤ p.2 + T) ∧
    |z.1.2 - z.2.2| ≤ δ}

private theorem measurableSet_futurePairs (L a T δ : ℝ) :
    MeasurableSet {w : SpaceTime d × (SpaceTime d × SpaceTime d) |
      w.2 ∈ futurePairs L a T δ w.1} := by
  have h1 : Measurable fun w : SpaceTime d × (SpaceTime d × SpaceTime d) => (w.1, w.2.1) := by
    fun_prop
  have h2 : Measurable fun w : SpaceTime d × (SpaceTime d × SpaceTime d) => (w.1, w.2.2) := by
    fun_prop
  have h3 : Measurable fun w : SpaceTime d × (SpaceTime d × SpaceTime d) => w.2.1.2 := by fun_prop
  have h4 : Measurable fun w : SpaceTime d × (SpaceTime d × SpaceTime d) => w.2.2.2 := by fun_prop
  have h5 : Measurable fun w : SpaceTime d × (SpaceTime d × SpaceTime d) => w.1.2 + T := by
    fun_prop
  have h6 : Measurable fun w : SpaceTime d × (SpaceTime d × SpaceTime d) =>
      |w.2.1.2 - w.2.2.2| := by
    fun_prop
  exact ((h1 (measurableSet_future_prod L a)).inter (measurableSet_le h3 h5)).inter
    (((h2 (measurableSet_future_prod L a)).inter (measurableSet_le h4 h5)).inter
      (measurableSet_le h6 measurable_const))

private theorem futurePairs_mass_le {c a T δ : ℝ} (hL : 0 < L) (ha : 0 < a) (hT : 0 ≤ T)
    (haT : a * T < L / 2) (p : SpaceTime d) :
    ∫⁻ q, ∫⁻ q', (futurePairs L a T δ p).indicator 1 (q, q') ∂horizonIntensity d L c H
        ∂horizonIntensity d L c H ≤
      (ENNReal.ofReal c * (ENNReal.ofReal (unitBallVolume d * (a * T) ^ d) * ENNReal.ofReal T)) *
      (ENNReal.ofReal c *
        (ENNReal.ofReal (unitBallVolume d * (a * T) ^ d) * ENNReal.ofReal (2 * δ))) := by
  set ν := horizonIntensity d L c H with hν
  have hr0 : 0 ≤ a * T := by positivity
  have hdist : ∀ q ∈ future L a p, q.2 ≤ p.2 + T → torusDist L p.1 q.1 ≤ a * T := fun q hq hqT =>
    (torusDist_le_of_mem_future hq).trans (mul_le_mul_of_nonneg_left (by linarith) ha.le)
  let B : Set (SpaceTime d) := {q | torusDist L p.1 q.1 ≤ a * T ∧ q.2 ∈ Icc p.2 (p.2 + T)}
  have hB : MeasurableSet B := (measurableSet_near p.1 _).inter (measurable_snd measurableSet_Icc)
  calc _ ≤ ∫⁻ q, B.indicator 1 q * (ENNReal.ofReal c *
        (ENNReal.ofReal (unitBallVolume d * (a * T) ^ d) * ENNReal.ofReal (2 * δ))) ∂ν := by
        refine lintegral_mono fun q => ?_
        by_cases h1 : q ∈ future L a p ∧ q.2 ≤ p.2 + T
        · let D : Set (SpaceTime d) :=
            {q' | (q'.2 ≤ p.2 + T ∧ |q.2 - q'.2| ≤ δ) ∧ torusDist L p.1 q'.1 ≤ a * T}
          have hD : MeasurableSet D := ((measurableSet_le measurable_snd measurable_const).inter
            (measurableSet_close _ _)).inter (measurableSet_near _ _)
          have h2 : q ∈ B := ⟨hdist q h1.1 h1.2, future_time_le ha h1.1, h1.2⟩
          rw [indicator_of_mem h2, Pi.one_apply, one_mul]
          refine le_trans ?_ (intensity_near_close_le (H := H) (T := p.2 + T) hL hr0 haT p.1 q.2)
          rw [← lintegral_indicator_one hD]
          refine lintegral_mono fun q' => ?_
          by_cases h3 : (q, q') ∈ futurePairs L a T δ p
          · have h4 : q' ∈ D := ⟨⟨h3.2.1.2, h3.2.2⟩, hdist q' h3.2.1.1 h3.2.1.2⟩
            rw [indicator_of_mem h3, indicator_of_mem h4]
            exact le_rfl
          · rw [indicator_of_notMem h3]; exact zero_le
        · have h2 : ∀ q', (futurePairs L a T δ p).indicator (1 : SpaceTime d × SpaceTime d → ℝ≥0∞)
              (q, q') = 0 := fun q' =>
                indicator_of_notMem (s := futurePairs L a T δ p) (fun h => h1 h.1) _
          simp only [h2, lintegral_zero]
          exact zero_le
    _ ≤ _ := by
        rw [lintegral_mul_const _ (measurable_one.indicator hB), lintegral_indicator_one hB]
        gcongr
        refine (intensity_cylinder_le c hL hr0 haT p.1 _).trans_eq ?_
        rw [Real.volume_Icc, add_sub_cancel_left]

/-- Number of pairs of distinct events of `m` in `futurePairs`. -/
private noncomputable def pairCount (a T δ : ℝ) (p : SpaceTime d) (m : Config d L H) : ℝ≥0∞ :=
  ∫⁻ q, ∫⁻ q', ({q}ᶜ : Set (SpaceTime d)).indicator
    (fun q' => (futurePairs L a T δ p).indicator 1 (q, q')) q' ∂m.1 ∂m.1

private theorem measurable_pairCount (a T δ : ℝ) :
    Measurable fun z : SpaceTime d × Config d L H => pairCount a T δ z.1 z.2 := by
  refine measurable_lintegral_config (X := SpaceTime d × Config d L H) (ξ := Prod.snd)
    measurable_snd (g := fun z q => ∫⁻ q', ({q}ᶜ : Set (SpaceTime d)).indicator
      (fun q' => (futurePairs L a T δ z.1).indicator 1 (q, q')) q' ∂z.2.1) ?_
  refine measurable_lintegral_config (X := (SpaceTime d × Config d L H) × SpaceTime d)
    (ξ := fun z => z.1.2) (measurable_snd.comp measurable_fst) (g := fun z q' =>
      ({z.2}ᶜ : Set (SpaceTime d)).indicator
        (fun q' => (futurePairs L a T δ z.1.1).indicator 1 (z.2, q')) q') ?_
  have h1 : Measurable fun w : ((SpaceTime d × Config d L H) × SpaceTime d) × SpaceTime d =>
      (w.1.1.1, (w.1.2, w.2)) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun w : ((SpaceTime d × Config d L H) × SpaceTime d) × SpaceTime d =>
      (futurePairs L a T δ w.1.1.1).indicator (1 : SpaceTime d × SpaceTime d → ℝ≥0∞)
        (w.1.2, w.2) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator (measurableSet_futurePairs L a T δ)).comp h1
  exact h2.indicator (s := {w : ((SpaceTime d × Config d L H) × SpaceTime d) × SpaceTime d |
    w.2 = w.1.2}ᶜ) (measurableSet_eq_fun measurable_snd
      (measurable_snd.comp measurable_fst)).compl

private theorem lintegral_pairCount_le {π : Measure (Config d L H)} {c a T δ : ℝ}
    (hπ : IsPoissonLaw π c) (hL : 0 < L) (ha : 0 < a) (hT : 0 ≤ T) (haT : a * T < L / 2)
    (p : SpaceTime d) :
    ∫⁻ m, pairCount a T δ p m ∂π ≤
      (ENNReal.ofReal c * (ENNReal.ofReal (unitBallVolume d * (a * T) ^ d) * ENNReal.ofReal T)) *
      (ENNReal.ofReal c *
        (ENNReal.ofReal (unitBallVolume d * (a * T) ^ d) * ENNReal.ofReal (2 * δ))) := by
  have h3 : Measurable fun z : SpaceTime d × SpaceTime d => (p, z) :=
    measurable_const.prodMk measurable_id
  have h4 : MeasurableSet (futurePairs L a T δ p) := h3 (measurableSet_futurePairs L a T δ)
  have h5 : Measurable (Function.uncurry fun q q' : SpaceTime d =>
      (futurePairs L a T δ p).indicator (1 : SpaceTime d × SpaceTime d → ℝ≥0∞) (q, q')) :=
    measurable_one.indicator h4
  exact (law_pairs hπ h5).trans (futurePairs_mass_le hL ha hT haT p)

/-- `StageGood` holds if there is an event in the future of `p` before time `p.2 + T₀` and no two
events in the future of `p` are close in time. -/
private theorem stageGood_of {a T T₀ δ : ℝ} (hT₀ : T₀ + δ ≤ T) {p : SpaceTime d} {m : Config d L H}
    (h1 : m.1 (future L a p ∩ {q | q.2 < p.2 + T₀}) ≠ 0) (h2 : ¬ 1 ≤ pairCount a T δ p m) :
    StageGood a T δ p m := by
  classical
  rw [Ne, config_eq_zero_iff] at h1
  push Not at h1
  obtain ⟨q, hq, hqp, hqT⟩ := h1
  have hqT' : q.2 < p.2 + T₀ := hqT
  obtain ⟨h3, h4⟩ := nextPt_spec hq hqp
  have h5 : (nextPt a p m).2 < p.2 + T₀ := by
    by_cases h : q = nextPt a p m
    · rwa [← h]
    · exact (h4 q hq hqp h).trans hqT'
  refine ⟨h3.1, h3.2, by linarith, fun r hr hrp hne hrT => ?_⟩
  have h6 := h4 r hr hrp hne
  by_contra hlt
  rw [not_lt] at hlt
  refine h2 ?_
  rw [pairCount, lintegral_config]
  simp_rw [lintegral_config]
  generalize nextPt a p m = f at *
  refine le_trans ?_ (Finset.single_le_sum (f := fun q => ∑ q' ∈ pts m,
    ({q}ᶜ : Set (SpaceTime d)).indicator (fun q' => (futurePairs L a T δ p).indicator 1 (q, q')) q')
      (fun _ _ => zero_le) h3.1)
  refine le_trans ?_ (Finset.single_le_sum (f := fun q' => ({f}ᶜ : Set (SpaceTime d)).indicator
    (fun q' => (futurePairs L a T δ p).indicator 1 (f, q')) q') (fun _ _ => zero_le) hr)
  have h7 : (f, r) ∈ futurePairs L a T δ p := by
    refine ⟨⟨h3.2, by change f.2 ≤ _; linarith⟩, ⟨hrp, hrT⟩, ?_⟩
    change |f.2 - r.2| ≤ δ
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  have h8 : r ∈ ({f}ᶜ : Set (SpaceTime d)) := hne
  rw [indicator_of_mem h8, indicator_of_mem h7, Pi.one_apply]

attribute [local irreducible] pairCount

section random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : Ω → Config d L H} {c a : ℝ} {p : Ω → SpaceTime d}

/-- Law of the first event in the future of an independent random event `p`. -/
private theorem prob_hit (hζ : Measurable ζ) (hp : Measurable p) (hind : IndepFun p ζ P)
    (hlaw : IsPoissonLaw (P.map ζ) c) (hc : 0 < c) (hL : 0 < L) (ha : 0 < a) {T r : ℝ}
    (haT : a * T < L / 2) (hr : 0 ≤ r) :
    P {ω | (0 ≤ (p ω).2 ∧ (p ω).2 + T ≤ H) ∧ Hit a T r (p ω) (ζ ω)} =
      hitLaw d c a T r * P {ω | 0 ≤ (p ω).2 ∧ (p ω).2 + T ≤ H} := by
  classical
  have hReg : MeasurableSet {q : SpaceTime d | 0 ≤ q.2 ∧ q.2 + T ≤ H} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_snd.add_const T) measurable_const)
  have hnx := measurable_nextPt (d := d) (L := L) (H := H) a
  have hHit : MeasurableSet {z : SpaceTime d × Config d L H | Hit a T r z.1 z.2} := by
    have h1 : MeasurableSet {z : SpaceTime d × Config d L H | nextPt a z.1 z.2 ∈ pts z.2} := by
      have h2 := measurable_config_apply (X := SpaceTime d × Config d L H) measurable_snd
        (R := fun z => {nextPt a z.1 z.2})
        (measurableSet_eq_fun measurable_snd (hnx.comp measurable_fst))
      have h3 : {z : SpaceTime d × Config d L H | nextPt a z.1 z.2 ∈ pts z.2} =
          {z | z.2.1 {nextPt a z.1 z.2} = 0}ᶜ := by
        ext z
        simp only [mem_ofPred_eq, mem_compl_iff, config_eq_zero_iff, mem_singleton_iff]
        push Not
        exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨q, hq, he⟩ => he ▸ hq⟩
      rw [h3]
      exact (h2 (measurableSet_singleton 0)).compl
    have h4 : Measurable fun z : SpaceTime d × Config d L H => (z.1, nextPt a z.1 z.2) :=
      measurable_fst.prodMk hnx
    have h5 : MeasurableSet {z : SpaceTime d × SpaceTime d | z.2 ∈ future L a z.1 ∧
        z.2.2 < z.1.2 + T ∧ torusDist L z.1.1 z.2.1 ≤ r} := by
      have h6 : Continuous fun z : SpaceTime d × SpaceTime d => (z.1.1, z.2.1) := by fun_prop
      have h7 : Measurable fun z : SpaceTime d × SpaceTime d => z.2.2 := by fun_prop
      have h8 : Measurable fun z : SpaceTime d × SpaceTime d => z.1.2 + T := by fun_prop
      exact (measurableSet_future_prod L a).inter ((measurableSet_lt h7 h8).inter
        (measurableSet_le ((continuous_torusDist L).comp h6).measurable measurable_const))
    exact h1.inter (h4 h5)
  let Ψ : SpaceTime d → Config d L H → ℝ≥0∞ := fun q m =>
    {z : SpaceTime d × Config d L H | (0 ≤ z.1.2 ∧ z.1.2 + T ≤ H) ∧ Hit a T r z.1 z.2}.indicator 1
      (q, m)
  have hΨ : Measurable (Function.uncurry Ψ) :=
    measurable_one.indicator ((measurable_fst hReg).inter hHit)
  have hE : MeasurableSet {ω | (0 ≤ (p ω).2 ∧ (p ω).2 + T ≤ H) ∧ Hit a T r (p ω) (ζ ω)} :=
    (hp.prodMk hζ) ((measurable_fst hReg).inter hHit)
  rw [← lintegral_indicator_one hE]
  change ∫⁻ ω, Ψ (p ω) (ζ ω) ∂P = _
  rw [lintegral_freeze hp hζ hind hΨ]
  have hinner : ∀ q : SpaceTime d, ∫⁻ m, Ψ q m ∂P.map ζ =
      hitLaw d c a T r * {q : SpaceTime d | 0 ≤ q.2 ∧ q.2 + T ≤ H}.indicator 1 q := by
    intro q
    by_cases hq : 0 ≤ q.2 ∧ q.2 + T ≤ H
    · rw [indicator_of_mem (s := {q : SpaceTime d | 0 ≤ q.2 ∧ q.2 + T ≤ H}) hq, Pi.one_apply,
        mul_one, ← law_hit hlaw hc hL ha haT hr hq.1 hq.2]
      refine lintegral_congr fun m => ?_
      rw [count_hit]
      simp only [Ψ, indicator, mem_ofPred_eq, hq, true_and, Pi.one_apply]
    · rw [indicator_of_notMem (s := {q : SpaceTime d | 0 ≤ q.2 ∧ q.2 + T ≤ H}) hq, mul_zero]
      simp [Ψ, indicator, hq]
  simp_rw [hinner]
  have hcomp : Measurable fun ω => {q : SpaceTime d | 0 ≤ q.2 ∧ q.2 + T ≤ H}.indicator
      (1 : SpaceTime d → ℝ≥0∞) (p ω) := (measurable_one.indicator hReg).comp hp
  rw [lintegral_const_mul _ hcomp]
  congr 1
  exact lintegral_indicator_one (hp hReg)

/-- `StageGood` fails for an independent random event `p` with small probability. -/
private theorem stage_bad_le (hζ : Measurable ζ) (hp : Measurable p) (hind : IndepFun p ζ P)
    (hlaw : IsPoissonLaw (P.map ζ) c) (hc : 0 < c) (hL : 0 < L) (ha : 0 < a) {T T₀ δ : ℝ}
    (hT₀ : 0 ≤ T₀) (hδ : 0 ≤ δ) (hTδ : T₀ + δ ≤ T) (haT : a * T < L / 2) :
    P {ω | (0 ≤ (p ω).2 ∧ (p ω).2 + T ≤ H) ∧ ¬ StageGood a T δ (p ω) (ζ ω)} ≤
      ENNReal.ofReal (Real.exp (-(unitBallVolume d / (d + 1) * c * a ^ d * T₀ ^ (d + 1)))) +
        ENNReal.ofReal ((c * (unitBallVolume d * (a * T) ^ d)) ^ 2 * T * (2 * δ)) := by
  classical
  have hγ := unitBallVolume_pos d
  have hT : 0 ≤ T := by linarith
  have hReg : MeasurableSet {q : SpaceTime d | 0 ≤ q.2 ∧ q.2 + T ≤ H} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_snd.add_const T) measurable_const)
  have hV : MeasurableSet {z : SpaceTime d × Config d L H |
      z.2.1 (future L a z.1 ∩ {q | q.2 < z.1.2 + T₀}) = 0} := by
    refine measurable_config_apply (X := SpaceTime d × Config d L H) measurable_snd
      (R := fun z => future L a z.1 ∩ {q | q.2 < z.1.2 + T₀}) ?_ (measurableSet_singleton 0)
    have h1 : Measurable fun w : (SpaceTime d × Config d L H) × SpaceTime d => (w.1.1, w.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h2 : Measurable fun w : (SpaceTime d × Config d L H) × SpaceTime d => w.2.2 :=
      measurable_snd.comp measurable_snd
    have h3 : Measurable fun w : (SpaceTime d × Config d L H) × SpaceTime d => w.1.1.2 + T₀ :=
      (measurable_snd.comp (measurable_fst.comp measurable_fst)).add_const _
    have h4 : MeasurableSet {w : (SpaceTime d × Config d L H) × SpaceTime d |
        w.2 ∈ future L a w.1.1} := h1 (measurableSet_future_prod L a)
    have h5 : MeasurableSet {w : (SpaceTime d × Config d L H) × SpaceTime d |
        w.2.2 < w.1.1.2 + T₀} := measurableSet_lt h2 h3
    exact h4.inter h5
  let Ψ₁ : SpaceTime d → Config d L H → ℝ≥0∞ := fun q m =>
    {z : SpaceTime d × Config d L H | (0 ≤ z.1.2 ∧ z.1.2 + T ≤ H) ∧
      z.2.1 (future L a z.1 ∩ {q | q.2 < z.1.2 + T₀}) = 0}.indicator 1 (q, m)
  have hΨ₁ : Measurable (Function.uncurry Ψ₁) :=
    measurable_one.indicator ((measurable_fst hReg).inter hV)
  have h1 : P {ω | (0 ≤ (p ω).2 ∧ (p ω).2 + T ≤ H) ∧
      (ζ ω).1 (future L a (p ω) ∩ {q | q.2 < (p ω).2 + T₀}) = 0} ≤
        ENNReal.ofReal (Real.exp (-(unitBallVolume d / (d + 1) * c * a ^ d * T₀ ^ (d + 1)))) := by
    have hE : MeasurableSet {ω | (0 ≤ (p ω).2 ∧ (p ω).2 + T ≤ H) ∧
        (ζ ω).1 (future L a (p ω) ∩ {q | q.2 < (p ω).2 + T₀}) = 0} :=
      (hp.prodMk hζ) ((measurable_fst hReg).inter hV)
    rw [← lintegral_indicator_one hE]
    change ∫⁻ ω, Ψ₁ (p ω) (ζ ω) ∂P ≤ _
    rw [lintegral_freeze hp hζ hind hΨ₁]
    refine lintegral_le_const (ae_of_all _ fun ω => ?_)
    by_cases hq : 0 ≤ (p ω).2 ∧ (p ω).2 + T ≤ H
    · have hG : MeasurableSet (future L a (p ω) ∩ {q | q.2 < (p ω).2 + T₀}) :=
        (measurableSet_future L a _).inter (measurableSet_lt measurable_snd measurable_const)
      have hms : MeasurableSet {m : Config d L H |
          m.1 (future L a (p ω) ∩ {q | q.2 < (p ω).2 + T₀}) = 0} :=
        measurable_subtype_coe ((Measure.measurable_coe hG) (measurableSet_singleton 0))
      have h2 : ∫⁻ m, Ψ₁ (p ω) m ∂P.map ζ =
          (P.map ζ) {m | m.1 (future L a (p ω) ∩ {q | q.2 < (p ω).2 + T₀}) = 0} := by
        rw [← lintegral_indicator_one hms]
        refine lintegral_congr fun m => ?_
        simp only [Ψ₁, indicator, mem_ofPred_eq, hq, true_and, Pi.one_apply]
      rw [h2, law_void hlaw hG, intensity_future hc hL ha hT₀
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) ha.le) haT) hq.1 (by linarith),
        ENNReal.toReal_ofReal (by positivity)]
    · have h2 : ∀ m, Ψ₁ (p ω) m = 0 := fun m => by simp [Ψ₁, indicator, hq]
      simp only [h2, lintegral_zero]
      exact zero_le
  have h2 : P {ω | 1 ≤ pairCount a T δ (p ω) (ζ ω)} ≤
      ENNReal.ofReal ((c * (unitBallVolume d * (a * T) ^ d)) ^ 2 * T * (2 * δ)) := by
    have hW : Measurable (Function.uncurry (pairCount (d := d) (L := L) (H := H) a T δ)) :=
      measurable_pairCount a T δ
    have hWω : Measurable fun ω => pairCount a T δ (p ω) (ζ ω) :=
      (measurable_pairCount a T δ).comp (hp.prodMk hζ)
    refine (meas_le_lintegral₀ hWω.aemeasurable
      (s := {ω | 1 ≤ pairCount a T δ (p ω) (ζ ω)}) fun ω hω => hω).trans ?_
    rw [lintegral_freeze hp hζ hind hW]
    refine lintegral_le_const (ae_of_all _ fun ω => ?_)
    refine (lintegral_pairCount_le hlaw hL ha hT haT (p ω)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
  rintro ω ⟨hR, hbad⟩
  by_contra hne
  rw [mem_union, not_or] at hne
  exact hbad (stageGood_of hTδ (fun h => hne.1 ⟨hR, h⟩) hne.2)

end random

end

/-! ### Successive first events and first mutations -/

section

variable {d : ℕ} {L H : ℝ}

private theorem chain_zero_ne {a : ℝ} {x : ℕ → Config d L H} {q : SpaceTime d} :
    chain a x 0 q ≠ 0 ↔ q.1 ∈ cube d L := by
  by_cases h : q.1 ∈ cube d L <;> simp [chain, h]

private theorem chain_succ_ne {a : ℝ} {x : ℕ → Config d L H} {i : ℕ} {q : SpaceTime d} :
    chain a x (i + 1) q ≠ 0 ↔ q.1 ∈ cube d L ∧
      ∃ p ∈ pts (x i), p ∈ past L a q ∧ chain a x i p ≠ 0 := by
  classical
  rw [chain, lintegral_config, mul_ne_zero_iff]
  refine and_congr ?_ ?_
  · by_cases h : q.1 ∈ cube d L <;> simp [h]
  · rw [Ne, Finset.sum_eq_zero_iff]
    push Not
    refine exists_congr fun p => and_congr_right fun _ => ?_
    by_cases h : p ∈ past L a q <;> simp [h]

/-- For an event `q` before the horizon, `chain a x i q` is nonzero exactly when the site of `q` has
type at least `i` at the time of `q`. -/
private theorem chain_ne_iff {a : ℝ} (ha : 0 < a) {x : ℕ → Config d L H}
    {pt : ℕ → Set (SpaceTime d)} {i : ℕ}
    (hpt : ∀ j < i, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt (j + 1) ↔ p ∈ pts (x j)))
    {q : SpaceTime d} (hq : q.2 ≤ H) :
    chain a x i q ≠ 0 ↔ q.1 ∈ typeAtLeast L a pt i q.2 := by
  induction i generalizing q with
  | zero => exact chain_zero_ne
  | succ i ih =>
    rw [chain_succ_ne]
    simp only [typeAtLeast, mem_ofPred_eq]
    refine and_congr_right fun _ => exists_congr fun p => ?_
    constructor
    · rintro ⟨hp, hpq, hpc⟩
      have h1 := past_time_le ha hpq
      have h2 := h1.trans hq
      exact ⟨(hpt i (by omega) p h2).2 hp, h1,
        (ih (fun j hj => hpt j (by omega)) h2).1 hpc, hpq⟩
    · rintro ⟨hp, h1, hpc, hpq⟩
      have h2 := h1.trans hq
      exact ⟨(hpt i (by omega) p h2).1 hp, hpq, (ih (fun j hj => hpt j (by omega)) h2).2 hpc⟩

private theorem volume_torusBall_pos (hL : 0 < L) {r : ℝ} (hr : 0 < r) (x : Fin d → ℝ) :
    0 < volume {y | y ∈ cube d L ∧ torusDist L y x ≤ r} := by
  have h1 : 0 < min r (L / 4) := lt_min hr (by linarith)
  have h2 := volume_torusBall hL h1.le ((min_le_right _ _).trans_lt (by linarith)) x
  have h3 : 0 < volume.restrict (cube d L) {y | torusDist L y x ≤ min r (L / 4)} := by
    rw [h2, ENNReal.ofReal_pos]
    have := unitBallVolume_pos d
    positivity
  refine h3.trans_le ?_
  rw [Measure.restrict_apply']
  · exact measure_mono fun y hy => ⟨hy.2, le_trans hy.1 (min_le_left _ _)⟩
  · exact measurableSet_cube d L

/-- An isolated first event is the first mutation of its type. -/
private theorem firstTime_firstSite {a : ℝ} (hL : 0 < L) (ha : 0 < a) {x : ℕ → Config d L H}
    {pt : ℕ → Set (SpaceTime d)} {i : ℕ}
    (hpt : ∀ j ≤ i, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt (j + 1) ↔ p ∈ pts (x j)))
    {δ : ℝ} (hδ : 0 ≤ δ) {p : SpaceTime d} (hp : IsFirst a x i δ p) :
    firstTime L a pt (i + 1) = p.2 ∧ firstSite L a pt (i + 1) = p.1 := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hpc, hp0, hpH⟩ := pts_box _ hp1
  have hchain : ∀ {q : SpaceTime d}, q.2 ≤ H →
      (chain a x i q ≠ 0 ↔ q.1 ∈ typeAtLeast L a pt i q.2) := fun hq =>
    chain_ne_iff ha (fun j hj => hpt j hj.le) hq
  have hpm : p ∈ pt (i + 1) := (hpt i le_rfl p hpH).2 hp1
  have hpψ : p.1 ∈ typeAtLeast L a pt i p.2 := (hchain hpH).1 hp2
  have hkey : ∀ q : SpaceTime d, q ∈ pt (i + 1) → q.2 ≤ p.2 → q.1 ∈ typeAtLeast L a pt i q.2 →
      q = p := by
    intro q hq hqp hqψ
    by_contra hne
    have h1 := hp3 q ((hpt i le_rfl q (hqp.trans hpH)).1 hq)
      ((hchain (hqp.trans hpH)).2 hqψ) hne
    linarith
  have htime : firstTime L a pt (i + 1) = p.2 := by
    have hlb : ∀ t ∈ {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L a pt (i + 1) t)}, p.2 ≤ t := by
      rintro t ⟨-, ht⟩
      by_contra hlt
      rw [not_le] at hlt
      have hempty : typeAtLeast L a pt (i + 1) t = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        obtain ⟨-, q, hq, hqt, hqψ, -⟩ := hy
        have h1 := hkey q hq (hqt.trans hlt.le) hqψ
        rw [h1] at hqt
        linarith
      rw [hempty, measure_empty] at ht
      exact lt_irrefl _ ht
    have hub : ∀ t, p.2 < t →
        t ∈ {t : ℝ | 0 < t ∧ 0 < volume (typeAtLeast L a pt (i + 1) t)} := by
      intro t ht
      refine ⟨hp0.trans ht, (volume_torusBall_pos hL (mul_pos ha (sub_pos.2 ht)) p.1).trans_le
        (measure_mono ?_)⟩
      exact fun y hy => ⟨hy.1, p, hpm, ht.le, hpψ, hy.2⟩
    refine le_antisymm ?_ (le_csInf ⟨p.2 + 1, hub _ (by linarith)⟩ hlb)
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    exact csInf_le ⟨p.2, hlb⟩ (hub t ht)
  refine ⟨htime, ?_⟩
  have hex : ∃ y, (y, firstTime L a pt (i + 1)) ∈ pt (i + 1) ∧
      y ∈ typeAtLeast L a pt (i + 1 - 1) (firstTime L a pt (i + 1)) := by
    refine ⟨p.1, ?_, ?_⟩ <;> rw [htime]
    · exact hpm
    · exact hpψ
  have hs := Classical.epsilon_spec hex
  change (firstSite L a pt (i + 1), firstTime L a pt (i + 1)) ∈ pt (i + 1) ∧
    firstSite L a pt (i + 1) ∈ typeAtLeast L a pt i (firstTime L a pt (i + 1)) at hs
  rw [htime] at hs
  exact congrArg Prod.fst (hkey (firstSite L a pt (i + 1), p.2) hs.1 le_rfl hs.2)

private theorem self_mem_past (a : ℝ) (p : SpaceTime d) : p ∈ past L a p := by
  change torusDist L p.1 p.1 ≤ a * (p.2 - p.2)
  rw [torusDist, dist_self, sub_self, mul_zero]

attribute [local irreducible] future past nextPt

/-- If `p` is an isolated first event at stage `i` and `StageGood` holds, the first event in the
future of `p` is an isolated first event at stage `i + 1`. -/
private theorem IsFirst.next {a : ℝ} (ha : 0 < a) {x : ℕ → Config d L H} {i : ℕ} {δ δ' : ℝ}
    {p : SpaceTime d} (hδ' : 0 ≤ δ') (hp : IsFirst a x i δ p)
    (hs : StageGood a δ δ' p (x (i + 1))) :
    IsFirst a x (i + 1) δ' (nextPt a p (x (i + 1))) := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hiff : ∀ q : SpaceTime d, q.1 ∈ cube d L → q.2 ≤ p.2 + δ →
      (chain a x (i + 1) q ≠ 0 ↔ q ∈ future L a p) := by
    intro q hqc hqT
    rw [chain_succ_ne, mem_future_iff]
    constructor
    · rintro ⟨-, r, hr, hrq, hrc⟩
      by_contra hne
      have h5 : r ≠ p := fun he => hne (he ▸ hrq)
      have h6 := hp3 r hr hrc h5
      have h7 := past_time_le ha hrq
      linarith
    · exact fun h => ⟨hqc, p, hp1, h, hp2⟩
  refine ⟨h1, (hiff _ (pts_box _ h1).1 (by linarith)).2 h2, fun q hq hqc hne => ?_⟩
  by_cases hqT : q.2 ≤ p.2 + δ
  · exact h4 q hq ((hiff q (pts_box _ hq).1 hqT).1 hqc) hne hqT
  · linarith

/-- Successive first events: the first event of process `i₀` at the end of a chain, then the first
event of each next process in the future of the previous one. -/
private noncomputable def firsts (a : ℝ) (i₀ : ℕ) (x : ℕ → Config d L H) : ℕ → SpaceTime d
  | 0 => firstChain a x i₀
  | n + 1 => nextPt a (firsts a i₀ x n) (x (i₀ + n + 1))

private theorem firsts_congr {a : ℝ} {i₀ n : ℕ} {x y : ℕ → Config d L H}
    (h : ∀ j ≤ i₀ + n, x j = y j) : firsts a i₀ x n = firsts a i₀ y n := by
  induction n with
  | zero =>
    rw [firsts, firsts, firstChain, firstChain, chain_congr fun j hj => h j (by omega),
      h i₀ (by omega)]
  | succ n ih =>
    rw [firsts, firsts, ih fun j hj => h j (by omega), h (i₀ + n + 1) (by omega)]

private theorem measurable_firsts (a : ℝ) (i₀ n : ℕ) :
    Measurable fun x : ℕ → Config d L H => firsts a i₀ x n := by
  induction n with
  | zero =>
    refine measurable_firstPt.comp (measurable_cut (X := ℕ → Config d L H)
      (measurable_pi_apply i₀) (R := fun x => {p | chain a x i₀ p ≠ 0}) ?_)
    have h1 : Measurable fun z : (ℕ → Config d L H) × SpaceTime d => chain a z.1 i₀ z.2 :=
      measurable_chain a i₀
    have h2 : MeasurableSet {z : (ℕ → Config d L H) × SpaceTime d | chain a z.1 i₀ z.2 = 0} :=
      h1 (measurableSet_singleton 0)
    exact h2.compl
  | succ n ih =>
    simp only [firsts]
    have h1 : Measurable fun x : ℕ → Config d L H => (firsts a i₀ x n, x (i₀ + n + 1)) :=
      ih.prodMk (measurable_pi_apply _)
    exact (measurable_nextPt (d := d) (L := L) (H := H) a).comp h1

/-- The first event of process `i₀` comes before time `T` and is isolated for the time `δ 0`, and
`StageGood` holds for the next `m` processes, with the windows `δ`. -/
private def AllGood (a : ℝ) (i₀ m : ℕ) (T : ℝ) (δ : ℕ → ℝ) (x : ℕ → Config d L H) : Prop :=
  (IsFirst a x i₀ (δ 0) (firsts a i₀ x 0) ∧ (firsts a i₀ x 0).2 ≤ T) ∧
    ∀ n < m, StageGood a (δ n) (δ (n + 1)) (firsts a i₀ x n) (x (i₀ + n + 1))

/-- On `AllGood`, every entry of `firsts` is an isolated first event. -/
private theorem AllGood.isFirst {a : ℝ} (ha : 0 < a) {i₀ m : ℕ} {T : ℝ} {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {x : ℕ → Config d L H} (h : AllGood a i₀ m T δ x) :
    ∀ {n : ℕ}, n ≤ m → IsFirst a x (i₀ + n) (δ n) (firsts a i₀ x n)
  | 0, _ => h.1.1
  | n + 1, hn => (AllGood.isFirst ha hδ h (Nat.le_of_succ_le hn)).next ha (hδ _) (h.2 n hn)

private theorem AllGood.time_le {a : ℝ} {i₀ m : ℕ} {T : ℝ} {δ : ℕ → ℝ}
    {x : ℕ → Config d L H} (h : AllGood a i₀ m T δ x) {n n' : ℕ} (hnn : n ≤ n') (hn : n' ≤ m) :
    (firsts a i₀ x n').2 + δ n' ≤ (firsts a i₀ x n).2 + δ n := by
  induction n' with
  | zero =>
    have : n = 0 := by omega
    rw [this]
  | succ n' ih =>
    rcases Nat.lt_or_eq_of_le hnn with hlt | rfl
    · have h1 := (h.2 n' (by omega)).2.2.1
      exact h1.trans (ih (by omega) (by omega))
    · exact le_rfl

private theorem AllGood.dist_le {a : ℝ} (ha : 0 < a) {i₀ m : ℕ} {T : ℝ} {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {x : ℕ → Config d L H} (h : AllGood a i₀ m T δ x) {n n' : ℕ}
    (hnn : n ≤ n') (hn : n' ≤ m) :
    torusDist L (firsts a i₀ x n).1 (firsts a i₀ x n').1 ≤ a * δ n := by
  have hfut : firsts a i₀ x n' ∈ future L a (firsts a i₀ x n) := by
    induction n' with
    | zero =>
      have : n = 0 := by omega
      subst this
      exact mem_future_iff.2 (self_mem_past a _)
    | succ n' ih =>
      rcases Nat.lt_or_eq_of_le hnn with hlt | rfl
      · have h1 := (h.2 n' (by omega)).2.1
        rw [mem_future_iff] at h1 ⊢
        exact past_trans (mem_future_iff.1 (ih (by omega) (by omega))) h1
      · exact mem_future_iff.2 (self_mem_past a _)
  refine (torusDist_le_of_mem_future hfut).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
  have h1 := h.time_le hnn hn
  have h2 := hδ n'
  linarith

end

/-! ### Estimates at a fixed torus volume -/

section

variable {d : ℕ} {L H : ℝ}

attribute [local irreducible] future past nextPt

section random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ζ : ℕ → Ω → Config d L H} {μ : ℕ → ℝ} {a : ℝ}

omit [IsProbabilityMeasure P] in
private theorem measurable_firsts_random (hm : ∀ i, Measurable (ζ i)) (i₀ n : ℕ) :
    Measurable fun ω => firsts a i₀ (fun j => ζ j ω) n :=
  (measurable_firsts (d := d) (L := L) (H := H) a i₀ n).comp (Measurable.of_eval hm)

omit [IsProbabilityMeasure P] in
private theorem indep_firsts (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P) (i₀ n : ℕ) :
    IndepFun (fun ω => firsts a i₀ (fun j => ζ j ω) n) (ζ (i₀ + n + 1)) P := by
  have h := (indep_trunc hm hind (i₀ + n + 1)).comp
    (measurable_firsts (d := d) (L := L) (H := H) a i₀ n) measurable_id
  have h1 : (fun ω => firsts a i₀ (fun j => ζ j ω) n) =
      (fun x : ℕ → Config d L H => firsts a i₀ x n) ∘
        fun ω => trunc (i₀ + n + 1) fun j => ζ j ω := by
    funext ω
    exact (firsts_congr fun j hj => by simp [trunc, show j < i₀ + n + 1 by omega]).symm
  rw [h1]
  exact h

/-- The window of length `δ` after `p` lies between time `0` and the horizon `H`. -/
private def InWindow (H : ℝ) (δ : ℝ) (p : SpaceTime d) : Prop := 0 ≤ p.2 ∧ p.2 + δ ≤ H

private theorem AllGood.inWindow {i₀ m : ℕ} {T : ℝ} {δ : ℕ → ℝ} (ha : 0 < a) (hδ : ∀ n, 0 ≤ δ n)
    (hTH : T + δ 0 ≤ H) {x : ℕ → Config d L H} (h : AllGood a i₀ m T δ x) {n : ℕ} (hn : n ≤ m) :
    InWindow H (δ n) (firsts a i₀ x n) := by
  refine ⟨(pts_box _ (h.isFirst ha hδ hn).1).2.1.le, ?_⟩
  have h1 := h.time_le (Nat.zero_le n) hn
  have h2 := h.1.2
  linarith

omit [IsProbabilityMeasure P] in
/-- The probability that some stage fails is at most the sum over the stages. -/
private theorem prob_not_allGood_le {i₀ m : ℕ} {T : ℝ} {δ : ℕ → ℝ} (ha : 0 < a) (hδ : ∀ n, 0 ≤ δ n)
    (hTH : T + δ 0 ≤ H) :
    P {ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω} ≤
      P {ω | ¬ (IsFirst a (fun j => ζ j ω) i₀ (δ 0) (firstChain a (fun j => ζ j ω) i₀) ∧
        (firstChain a (fun j => ζ j ω) i₀).2 ≤ T)} +
      ∑ n ∈ Finset.range m, P {ω | InWindow H (δ n) (firsts a i₀ (fun j => ζ j ω) n) ∧
        ¬ StageGood a (δ n) (δ (n + 1)) (firsts a i₀ (fun j => ζ j ω) n) (ζ (i₀ + n + 1) ω)} := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    (measure_biUnion_finset_le (Finset.range m) fun n =>
      {ω | InWindow H (δ n) (firsts a i₀ (fun j => ζ j ω) n) ∧
        ¬ StageGood a (δ n) (δ (n + 1)) (firsts a i₀ (fun j => ζ j ω) n) (ζ (i₀ + n + 1) ω)})))
  intro ω hω
  by_contra hne
  rw [mem_union, not_or] at hne
  obtain ⟨h1, h2⟩ := hne
  have h1' : IsFirst a (fun j => ζ j ω) i₀ (δ 0) (firsts a i₀ (fun j => ζ j ω) 0) ∧
      (firsts a i₀ (fun j => ζ j ω) 0).2 ≤ T := not_not.1 h1
  have h2' : ∀ n < m, InWindow H (δ n) (firsts a i₀ (fun j => ζ j ω) n) →
      StageGood a (δ n) (δ (n + 1)) (firsts a i₀ (fun j => ζ j ω) n) (ζ (i₀ + n + 1) ω) := by
    intro n hn hw
    by_contra hs
    exact h2 (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, hw, hs⟩)
  have h3 : ∀ n ≤ m, AllGood a i₀ n T δ fun j => ζ j ω := by
    intro n hn
    induction n with
    | zero => exact ⟨h1', fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ n ih =>
      have h4 := ih (by omega)
      refine ⟨h1', fun n' hn' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn' with h5 | rfl
      · exact h4.2 n' h5
      · exact h2' _ (by omega) (h4.inWindow ha hδ hTH le_rfl)
  exact hω (h3 m le_rfl)

/-- Failure probability of one stage. -/
private theorem prob_stage_le (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (μ (i + 1))) (hL : 0 < L) (ha : 0 < a)
    (hμ : ∀ i, 1 ≤ i → 0 < μ i) {i₀ n : ℕ} {δ : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n)
    (hhalf : δ (n + 1) ≤ δ n / 2) (haδ : a * δ n < L / 2) :
    P {ω | InWindow H (δ n) (firsts a i₀ (fun j => ζ j ω) n) ∧
        ¬ StageGood a (δ n) (δ (n + 1)) (firsts a i₀ (fun j => ζ j ω) n) (ζ (i₀ + n + 1) ω)} ≤
      ENNReal.ofReal (Real.exp (-(unitBallVolume d / (d + 1) * μ (i₀ + n + 2) * a ^ d *
          (δ n / 2) ^ (d + 1)))) +
        ENNReal.ofReal ((μ (i₀ + n + 2) * (unitBallVolume d * (a * δ n) ^ d)) ^ 2 * δ n *
          (2 * δ (n + 1))) := by
  have h1 := hδ n
  exact stage_bad_le (hm (i₀ + n + 1)) (measurable_firsts_random hm i₀ n)
    (indep_firsts hm hind i₀ n) (hlaw (i₀ + n + 1)) (hμ _ (by omega)) hL ha (by linarith)
    (hδ (n + 1)) (by linarith) haδ

/-- On the good event the distance between first mutations is the distance between the
successive first events. -/
private theorem mutationDistance_eq (hL : 0 < L) (ha : 0 < a) {i₀ m : ℕ} {T : ℝ} {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) {x : ℕ → Config d L H} (h : AllGood a i₀ m T δ x)
    {pt : ℕ → Set (SpaceTime d)}
    (hpt : ∀ j, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt (j + 1) ↔ p ∈ pts (x j)))
    {n n' : ℕ} (hn : n ≤ m) (hn' : n' ≤ m) :
    mutationDistance L a pt (i₀ + n + 1) (i₀ + n' + 1) =
      torusDist L (firsts a i₀ x n).1 (firsts a i₀ x n').1 := by
  rw [mutationDistance, (firstTime_firstSite hL ha (fun j _ => hpt j) (hδ n)
    (h.isFirst ha hδ hn)).2, (firstTime_firstSite hL ha (fun j _ => hpt j) (hδ n')
    (h.isFirst ha hδ hn')).2]

/-- Upper bound for the distribution function of the distance between first mutations. -/
private theorem distance_upper (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (μ (i + 1))) (hL : 0 < L) (ha : 0 < a)
    (hμ : ∀ i, 1 ≤ i → 0 < μ i) {i₀ m : ℕ} {T : ℝ} {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hTH : T + δ 0 ≤ H) {pt : Ω → ℕ → Set (SpaceTime d)}
    (hpt : ∀ᵐ ω ∂P, ∀ j, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt ω (j + 1) ↔ p ∈ pts (ζ j ω)))
    {n n' : ℕ} (hnn : n < n') (hn' : n' ≤ m) (haδ : a * δ n < L / 2) {R : ℝ} (hR : 0 ≤ R) :
    P {ω | mutationDistance L a (pt ω) (i₀ + n + 1) (i₀ + n' + 1) ≤ R} ≤
      hitLaw d (μ (i₀ + n + 2)) a (δ n) (R + a * δ (n + 1)) +
        P {ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω} := by
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => (hδ n).le
  have h0 : P {ω | ¬ ∀ j, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt ω (j + 1) ↔ p ∈ pts (ζ j ω))} = 0 :=
    ae_iff.1 hpt
  have hr : 0 ≤ R + a * δ (n + 1) := by have := hδ0 (n + 1); positivity
  have hhit := prob_hit (hm (i₀ + n + 1)) (measurable_firsts_random (a := a) hm i₀ n)
    (indep_firsts hm hind i₀ n) (hlaw (i₀ + n + 1)) (hμ _ (by omega)) hL ha haδ hr
  have hle : P {ω | (0 ≤ (firsts a i₀ (fun j => ζ j ω) n).2 ∧
      (firsts a i₀ (fun j => ζ j ω) n).2 + δ n ≤ H) ∧ Hit a (δ n) (R + a * δ (n + 1))
        (firsts a i₀ (fun j => ζ j ω) n) (ζ (i₀ + n + 1) ω)} ≤
      hitLaw d (μ (i₀ + n + 2)) a (δ n) (R + a * δ (n + 1)) := by
    rw [hhit]
    exact mul_le_of_le_one_right' prob_le_one
  calc _ ≤ P ({ω | (0 ≤ (firsts a i₀ (fun j => ζ j ω) n).2 ∧
      (firsts a i₀ (fun j => ζ j ω) n).2 + δ n ≤ H) ∧ Hit a (δ n) (R + a * δ (n + 1))
        (firsts a i₀ (fun j => ζ j ω) n) (ζ (i₀ + n + 1) ω)} ∪
        ({ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω} ∪
        {ω | ¬ ∀ j, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt ω (j + 1) ↔ p ∈ pts (ζ j ω))})) := by
        refine measure_mono fun ω hω => ?_
        by_contra hne
        rw [mem_union, mem_union, not_or, not_or] at hne
        obtain ⟨h1, h2, h3⟩ := hne
        have h2' : AllGood a i₀ m T δ fun j => ζ j ω := not_not.1 h2
        have h3' : ∀ j, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt ω (j + 1) ↔ p ∈ pts (ζ j ω)) :=
          not_not.1 h3
        have h4 : mutationDistance L a (pt ω) (i₀ + n + 1) (i₀ + n' + 1) ≤ R := hω
        rw [mutationDistance_eq hL ha hδ0 h2' h3' (by omega) hn'] at h4
        have h5 := h2'.2 n (by omega)
        have h6 := h2'.dist_le ha hδ0 (n := n + 1) (n' := n') (by omega) hn'
        have h7 := torusDist_triangle L (firsts a i₀ (fun j => ζ j ω) n).1
          (firsts a i₀ (fun j => ζ j ω) n').1 (firsts a i₀ (fun j => ζ j ω) (n + 1)).1
        rw [torusDist_comm L (firsts a i₀ (fun j => ζ j ω) n').1] at h7
        refine h1 ⟨h2'.inWindow ha hδ0 hTH (by omega), h5.1, h5.2.1, ?_, ?_⟩
        · have := hδ (n + 1)
          linarith [h5.2.2.1]
        · exact h7.trans (add_le_add h4 h6)
    _ ≤ _ := by
        refine (measure_union_le _ _).trans (add_le_add hle ((measure_union_le _ _).trans ?_))
        rw [h0, add_zero]

/-- Lower bound for the distribution function of the distance between first mutations. -/
private theorem distance_lower (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (μ (i + 1))) (hL : 0 < L) (ha : 0 < a)
    (hμ : ∀ i, 1 ≤ i → 0 < μ i) {i₀ m : ℕ} {T : ℝ} {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hTH : T + δ 0 ≤ H) {pt : Ω → ℕ → Set (SpaceTime d)}
    (hpt : ∀ᵐ ω ∂P, ∀ j, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt ω (j + 1) ↔ p ∈ pts (ζ j ω)))
    {n n' : ℕ} (hnn : n < n') (hn' : n' ≤ m) (haδ : a * δ n < L / 2) {R : ℝ}
    (hR : 0 ≤ R - a * δ (n + 1)) :
    hitLaw d (μ (i₀ + n + 2)) a (δ n) (R - a * δ (n + 1)) ≤
      P {ω | mutationDistance L a (pt ω) (i₀ + n + 1) (i₀ + n' + 1) ≤ R} +
        (1 + hitLaw d (μ (i₀ + n + 2)) a (δ n) (R - a * δ (n + 1))) *
          P {ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω} := by
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => (hδ n).le
  have h0 : P {ω | ¬ ∀ j, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt ω (j + 1) ↔ p ∈ pts (ζ j ω))} = 0 :=
    ae_iff.1 hpt
  have hhit := prob_hit (hm (i₀ + n + 1)) (measurable_firsts_random (a := a) hm i₀ n)
    (indep_firsts hm hind i₀ n) (hlaw (i₀ + n + 1)) (hμ _ (by omega)) hL ha haδ hR
  set q := hitLaw d (μ (i₀ + n + 2)) a (δ n) (R - a * δ (n + 1)) with hq
  have hwin : (1 : ℝ≥0∞) ≤ P {ω | 0 ≤ (firsts a i₀ (fun j => ζ j ω) n).2 ∧
      (firsts a i₀ (fun j => ζ j ω) n).2 + δ n ≤ H} +
        P {ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω} := by
    rw [← measure_univ (μ := P)]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω _
    by_cases h : AllGood a i₀ m T δ fun j => ζ j ω
    · exact Or.inl (h.inWindow ha hδ0 hTH (by omega))
    · exact Or.inr h
  have hle : P {ω | (0 ≤ (firsts a i₀ (fun j => ζ j ω) n).2 ∧
      (firsts a i₀ (fun j => ζ j ω) n).2 + δ n ≤ H) ∧ Hit a (δ n) (R - a * δ (n + 1))
        (firsts a i₀ (fun j => ζ j ω) n) (ζ (i₀ + n + 1) ω)} ≤
      P {ω | mutationDistance L a (pt ω) (i₀ + n + 1) (i₀ + n' + 1) ≤ R} +
        P {ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω} := by
    refine (measure_mono (t := {ω | mutationDistance L a (pt ω) (i₀ + n + 1) (i₀ + n' + 1) ≤ R} ∪
        ({ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω} ∪
        {ω | ¬ ∀ j, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt ω (j + 1) ↔ p ∈ pts (ζ j ω))})) ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans ?_)))
    · rintro ω ⟨-, hω⟩
      by_contra hne
      rw [mem_union, mem_union, not_or, not_or] at hne
      obtain ⟨h1, h2, h3⟩ := hne
      have h2' : AllGood a i₀ m T δ fun j => ζ j ω := not_not.1 h2
      have h3' : ∀ j, ∀ p : SpaceTime d, p.2 ≤ H → (p ∈ pt ω (j + 1) ↔ p ∈ pts (ζ j ω)) :=
        not_not.1 h3
      have h6 := h2'.dist_le ha hδ0 (n := n + 1) (n' := n') (by omega) hn'
      have h7 := torusDist_triangle L (firsts a i₀ (fun j => ζ j ω) n).1
        (firsts a i₀ (fun j => ζ j ω) (n + 1)).1 (firsts a i₀ (fun j => ζ j ω) n').1
      have h8 : torusDist L (firsts a i₀ (fun j => ζ j ω) n).1
          (firsts a i₀ (fun j => ζ j ω) (n + 1)).1 ≤ R - a * δ (n + 1) := hω.2.2.2
      refine h1 ?_
      change mutationDistance L a (pt ω) (i₀ + n + 1) (i₀ + n' + 1) ≤ R
      rw [mutationDistance_eq hL ha hδ0 h2' h3' (by omega) hn']
      linarith
    · rw [h0, add_zero]
  rw [hhit] at hle
  calc q ≤ q * (P {ω | 0 ≤ (firsts a i₀ (fun j => ζ j ω) n).2 ∧
      (firsts a i₀ (fun j => ζ j ω) n).2 + δ n ≤ H} +
        P {ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω}) := by
        nth_rewrite 1 [← mul_one q]
        exact mul_le_mul_right hwin _
    _ ≤ (P {ω | mutationDistance L a (pt ω) (i₀ + n + 1) (i₀ + n' + 1) ≤ R} +
        P {ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω}) +
          q * P {ω | ¬ AllGood a i₀ m T δ fun j => ζ j ω} := by
        rw [mul_add]
        exact add_le_add hle le_rfl
    _ = _ := by ring

end random

end

/-! ### The limit law of the distance -/

section

/-- The density in the definition of `radiusCDF`. -/
private noncomputable def radiusDensity (d : ℕ) (s t : ℝ) : ℝ :=
  unitBallVolume d * min t s ^ d * Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1)))

private theorem continuous_radiusDensity (d : ℕ) (s : ℝ) : Continuous (radiusDensity d s) := by
  unfold radiusDensity
  fun_prop

private theorem radiusDensity_nonneg {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ radiusDensity d s t := by
  have := unitBallVolume_pos d
  have := le_min ht hs
  unfold radiusDensity
  positivity

/-- The truncation at `s` lowers the density; `radiusDensity d t t` is the full density. -/
private theorem radiusDensity_le {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    radiusDensity d s t ≤ radiusDensity d t t := by
  have := unitBallVolume_pos d
  have := le_min ht hs
  rw [radiusDensity, radiusDensity, min_self]
  gcongr
  exact min_le_left t s

private theorem integral_fullDensity (d : ℕ) : ∫ t in Ioi 0, radiusDensity d t t = 1 := by
  simpa only [radiusDensity, min_self] using integral_radiusDensity d

/-- The full density is integrable, being a density of total mass `1`. -/
private theorem integrableOn_fullDensity (d : ℕ) :
    IntegrableOn (fun t => radiusDensity d t t) (Ioi 0) :=
  Integrable.of_integral_ne_zero ((integral_fullDensity d).trans_ne one_ne_zero)

private theorem integrableOn_radiusDensity {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (radiusDensity d s) (Ioi 0) := by
  refine (integrableOn_fullDensity d).mono' (continuous_radiusDensity d s).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
  have ht' : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (radiusDensity_nonneg hs ht')]
  exact radiusDensity_le hs ht'

private theorem radiusCDF_eq_integral (d : ℕ) (s : ℝ) :
    radiusCDF d s = ∫ t in Ioi 0, radiusDensity d s t := rfl

private theorem radiusCDF_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s) : 0 ≤ radiusCDF d s := by
  rw [radiusCDF_eq_integral]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht => radiusDensity_nonneg hs (le_of_lt ht)

private theorem radiusCDF_le_one {d : ℕ} {s : ℝ} (hs : 0 ≤ s) : radiusCDF d s ≤ 1 := by
  rw [radiusCDF_eq_integral, ← integral_fullDensity d]
  exact setIntegral_mono_on (integrableOn_radiusDensity hs) (integrableOn_fullDensity d)
    measurableSet_Ioi fun t ht => radiusDensity_le hs (le_of_lt ht)

private theorem truncated_le_radiusCDF {d : ℕ} {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) :
    ∫ t in (0 : ℝ)..C, radiusDensity d s t ≤ radiusCDF d s := by
  rw [radiusCDF_eq_integral, intervalIntegral.integral_of_le hC]
  refine setIntegral_mono_set (integrableOn_radiusDensity hs)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      radiusDensity_nonneg hs (le_of_lt ht))) ?_
  exact ae_of_all _ fun t (ht : t ∈ Ioc 0 C) => (ht.1 : t ∈ Ioi 0)

private theorem tendsto_truncated {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun C => ∫ t in (0 : ℝ)..C, radiusDensity d s t) atTop (𝓝 (radiusCDF d s)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_radiusDensity hs) tendsto_id

private theorem continuousAt_radiusCDF {d : ℕ} {s : ℝ} (hs : 0 < s) :
    ContinuousAt (radiusCDF d) s := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (integrableOn_fullDensity d) ?_
  · exact Eventually.of_forall fun s => (continuous_radiusDensity d s).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds hs] with r hr
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    have ht' : 0 ≤ t := le_of_lt ht
    change ‖radiusDensity d r t‖ ≤ _
    rw [Real.norm_of_nonneg (radiusDensity_nonneg hr.le ht')]
    exact radiusDensity_le hr.le ht'
  · refine ae_of_all _ fun t => ?_
    have h : Continuous fun r : ℝ => unitBallVolume d * min t r ^ d *
        Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1))) := by fun_prop
    exact h.continuousAt

/-- On the time scale `κ` with `c a^d κ^{d+1} = 1`, `hitLaw` is a truncation of the integral that
defines `radiusCDF`. -/
private theorem hitLaw_scaled {d : ℕ} {c a κ C s : ℝ} (hc : 0 < c) (ha : 0 < a) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (h1 : c * a ^ d * κ ^ (d + 1) = 1) :
    hitLaw d c a (C * κ) (s * (a * κ)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..C, radiusDensity d s t) := by
  have hγ := unitBallVolume_pos d
  have hT : 0 ≤ C * κ := by positivity
  have hr : 0 ≤ s * (a * κ) := by positivity
  let h : ℝ → ℝ := fun t => c * ((unitBallVolume d * (min (a * t) (s * (a * κ))) ^ d) *
    Real.exp (-(unitBallVolume d / (d + 1) * c * a ^ d * t ^ (d + 1))))
  have hh : Continuous h := by fun_prop
  have hh0 : ∀ t ∈ Ico 0 (C * κ), 0 ≤ h t := fun t ht => by
    have h2 : 0 ≤ min (a * t) (s * (a * κ)) := le_min (mul_nonneg ha.le ht.1) hr
    positivity
  have h3 : hitLaw d c a (C * κ) (s * (a * κ)) = ENNReal.ofReal (∫ t in (0 : ℝ)..(C * κ), h t) := by
    rw [hitLaw, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
        (hh.integrableOn_Icc.mono_set Ico_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ hh0)),
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    have h2 : 0 ≤ min (a * t) (s * (a * κ)) := le_min (mul_nonneg ha.le ht.1) hr
    change _ = ENNReal.ofReal (c * _)
    rw [ENNReal.ofReal_mul hc.le]
    congr 1
    exact (ENNReal.ofReal_mul (by positivity)).symm
  rw [h3]
  congr 1
  have h4 := intervalIntegral.mul_integral_comp_mul_left (f := h) (a := 0) (b := C) (c := κ)
  rw [mul_zero, mul_comm κ C] at h4
  rw [← h4, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [h, radiusDensity]
  have h5 : min (a * (κ * t)) (s * (a * κ)) = a * κ * min t s := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ a * κ)]
    congr 1 <;> ring
  have h6 : unitBallVolume d / (d + 1) * c * a ^ d * (κ * t) ^ (d + 1) =
      unitBallVolume d * t ^ (d + 1) / (d + 1) := by
    rw [mul_pow]
    calc unitBallVolume d / (d + 1) * c * a ^ d * (κ ^ (d + 1) * t ^ (d + 1))
        = unitBallVolume d / (d + 1) * t ^ (d + 1) * (c * a ^ d * κ ^ (d + 1)) := by ring
      _ = _ := by rw [h1]; ring
  rw [h5, h6, mul_pow, mul_pow]
  calc κ * (c * (unitBallVolume d * (a ^ d * κ ^ d * min t s ^ d) * _))
      = (c * a ^ d * κ ^ (d + 1)) * (unitBallVolume d * min t s ^ d *
        Real.exp (-(unitBallVolume d * t ^ (d + 1) / (d + 1)))) := by ring
    _ = _ := by rw [h1, one_mul]

private theorem hitLaw_mono {d : ℕ} {c a T r r' : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hrr : r ≤ r') :
    hitLaw d c a T r ≤ hitLaw d c a T r' := by
  have hγ := unitBallVolume_pos d
  unfold hitLaw
  gcongr ENNReal.ofReal c * ?_
  refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
  have h2 : 0 ≤ min (a * t) r := le_min (mul_nonneg ha.le ht.1) hr
  gcongr

end

/-! ### Time scales -/

section

variable {d : ℕ} {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ}

private theorem kappa_pos {j N : ℕ} (hμ : 0 < μ N j) (hα : 0 < α N) : 0 < kappa d α μ j N :=
  Real.rpow_pos_of_pos (by positivity) _

/-- `μ_j α^d κ_j^{d+1} = 1`, from the two forms of the single-ball exponent. -/
private theorem rate_mul_kappa_pow {j N : ℕ} (hμ : 0 < μ N j) (hα : 0 < α N) :
    μ N j * α N ^ d * kappa d α μ j N ^ (d + 1) = 1 := by
  have hγ : 0 < unitBallVolume d / (d + 1) := div_pos (unitBallVolume_pos d) (by positivity)
  have h := integral_ballRate_kappa (d := d) hμ hα 1
  rw [integral_ballRate, one_pow, mul_one] at h
  exact mul_left_cancel₀ hγ.ne' (by linear_combination h)

private theorem beta_base_pos {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i)
    (k : ℕ) :
    0 < (N : ℝ) * α N ^ ((k - 1) * d) * ∏ i ∈ Finset.Icc 1 k, μ N i := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 0 < ∏ i ∈ Finset.Icc 1 k, μ N i :=
    Finset.prod_pos fun i hi => hμ i (Finset.mem_Icc.1 hi).1
  positivity

private theorem beta_pos {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (k : ℕ) :
    0 < beta d α μ k N := Real.rpow_pos_of_pos (beta_base_pos hN hα hμ k) _

/-- `N α^{(k-1)d} μ_1 ⋯ μ_k β_k^{(k-1)d+k} = 1`. -/
private theorem prod_mul_beta_pow {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i)
    {k : ℕ} (hk : 1 ≤ k) : (N : ℝ) * α N ^ ((k - 1) * d) * (∏ i ∈ Finset.Icc 1 k, μ N i) *
      beta d α μ k N ^ ((k - 1) * d + k) = 1 := by
  have hX := beta_base_pos (d := d) hN hα hμ k
  rw [beta, neg_div, one_div, Real.rpow_neg hX.le, inv_pow,
    Real.rpow_inv_natCast_pow hX.le (by omega), mul_inv_cancel₀ hX.ne']

private theorem torusSide_pos {N : ℕ} (hN : 1 ≤ N) : 0 < torusSide d N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

private theorem torusSide_pow (hd : 1 ≤ d) (N : ℕ) : torusSide d N ^ d = N := by
  rw [torusSide]
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (by omega)

/-- The mean number of type-`k` mutations before time `β_k t`. -/
private theorem integral_beta {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ∫ r in (0 : ℝ)..(beta d α μ k N * t), μ N k * volumeApprox d N (α N) (μ N) (k - 1) r =
      unitBallVolume d ^ (k - 1) * (d ! : ℝ) ^ (k - 1) / (((k - 1) * d + k)! : ℝ) *
        t ^ ((k - 1) * d + k) := by
  have h := exp_neg_integral_beta (d := d) hN hα hμ hk t
  rw [nucleationLimit] at h
  exact neg_injective (Real.exp_injective h)

/-- The mean rate of type-`(i + 1)` mutations at time `β_{i+1} t`, per unit of the time scale
`β_{i+1}`. -/
private theorem rate_beta {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N) (hμ : ∀ i, 1 ≤ i → 0 < μ N i) (i : ℕ)
    (t : ℝ) :
    μ N (i + 1) * volumeApprox d N (α N) (μ N) i (beta d α μ (i + 1) N * t) *
        beta d α μ (i + 1) N =
      unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * (d + 1))! : ℝ) * t ^ (i * (d + 1)) := by
  have hb := prod_mul_beta_pow (d := d) hN hα hμ (k := i + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hb
  rw [show i * d + (i + 1) = i * (d + 1) + 1 by ring, pow_succ] at hb
  rw [volumeApprox_eq, mul_pow]
  have h1 : μ N (i + 1) * (unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * (d + 1))! : ℝ) *
      (∏ j ∈ Finset.Icc 1 i, μ N j) * N * α N ^ (i * d) *
        (beta d α μ (i + 1) N ^ (i * (d + 1)) * t ^ (i * (d + 1)))) * beta d α μ (i + 1) N =
      unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * (d + 1))! : ℝ) * t ^ (i * (d + 1)) *
        (((N : ℝ) * α N ^ (i * d) * ∏ j ∈ Finset.Icc 1 (i + 1), μ N j) *
          (beta d α μ (i + 1) N ^ (i * (d + 1)) * beta d α μ (i + 1) N)) := by
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1)]
    ring
  rw [h1, hb, mul_one]

/-! ### Limits of ratios -/

private theorem tendsto_zero_of_pow {f : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0) (hf : ∀ᶠ N in atTop, 0 ≤ f N)
    (h : Tendsto (fun N => f N ^ n) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 := h.rpow_const (p := (n : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity)] at h1
  exact h1.congr' (hf.mono fun N hN => Real.pow_rpow_inv_natCast hN hn)

/-- Rates are bounded by multiples of later ones. -/
private theorem rate_le_mul (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) (hinc : AsympIncreasing μ) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : ∃ C, 0 ≤ C ∧ ∀ᶠ N in atTop, μ N i ≤ C * μ N j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with h | rfl
    · obtain ⟨C, hC, h1⟩ := ih (by omega)
      obtain ⟨C', h2⟩ := hinc j (by omega)
      rw [eventually_map] at h2
      refine ⟨C * max C' 0, by positivity, ?_⟩
      filter_upwards [h1, h2] with N h1 h2
      have hj := hμ N (j + 1) (by omega)
      have h3 : μ N j ≤ max C' 0 * μ N (j + 1) := by
        rw [div_le_iff₀ hj] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hj.le)
      calc μ N i ≤ C * μ N j := h1
        _ ≤ C * (max C' 0 * μ N (j + 1)) := mul_le_mul_of_nonneg_left h3 hC
        _ = _ := by ring
    · exact ⟨1, zero_le_one, Eventually.of_forall fun N => (one_mul _).ge⟩

/-- `κ_{l+1} ≪ β_l`. -/
private theorem kappa_div_beta (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) {l : ℕ}
    (hnext : MuchGreater (fun N => μ N (l + 1)) (nucleationThreshold d α μ l)) :
    Tendsto (fun N => kappa d α μ (l + 1) N / beta d α μ l N) atTop (𝓝 0) := by
  refine tendsto_zero_of_pow (n := d + 1) (by omega) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (div_pos (kappa_pos (hμ N _ (by omega)) (hα N)) (beta_pos hN (hα N) (hμ N) l)).le
  · refine (tendsto_inv_atTop_zero.comp hnext).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hb := beta_pos (d := d) hN (hα N) (hμ N) l
    have hαN := hα N
    have hμN := hμ N (l + 1) (by omega)
    have h1 := rate_mul_kappa_pow (d := d) hμN hαN
    simp only [Function.comp_apply, nucleationThreshold, div_pow]
    rw [eq_div_iff (by positivity), inv_mul_eq_iff_eq_mul₀ (by positivity), div_div_eq_mul_div,
      div_one]
    linear_combination (-(beta d α μ l N ^ (d + 1))) * h1

/-- `κ_{i+1} ≪ κ_i` when `μ_i ≪ μ_{i+1}`. -/
private theorem kappa_div_kappa (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) {i : ℕ}
    (hi : 1 ≤ i) (hsep : MuchLess (fun N => μ N i) (fun N => μ N (i + 1))) :
    Tendsto (fun N => kappa d α μ (i + 1) N / kappa d α μ i N) atTop (𝓝 0) := by
  refine tendsto_zero_of_pow (n := d + 1) (by omega) ?_ ?_
  · exact Eventually.of_forall fun N =>
      (div_pos (kappa_pos (hμ N _ (by omega)) (hα N)) (kappa_pos (hμ N _ hi) (hα N))).le
  · refine Tendsto.congr (fun N => ?_) hsep
    have hαN := hα N
    have hμN := hμ N (i + 1) (by omega)
    have hμi := hμ N i hi
    have h1 := rate_mul_kappa_pow (d := d) hμN hαN
    have h2 := rate_mul_kappa_pow (d := d) hμi hαN
    have hk1 := kappa_pos (d := d) hμN hαN
    have hk2 := kappa_pos (d := d) hμi hαN
    rw [div_pow, div_eq_div_iff hμN.ne' (by positivity)]
    have h3 : α N ^ d * (μ N i * kappa d α μ i N ^ (d + 1)) =
        α N ^ d * (kappa d α μ (i + 1) N ^ (d + 1) * μ N (i + 1)) := by linarith
    exact mul_left_cancel₀ (by positivity) h3

/-- `μ_j α^d β_l^{d+1} → 0` for `1 ≤ j ≤ l` when `l` is a nucleation index. -/
private theorem rate_mul_beta_pow (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hinc : AsympIncreasing μ) {l : ℕ} (hl : l ∈ nucleationSet d α μ) {j : ℕ} (hj : 1 ≤ j)
    (hjl : j ≤ l) :
    Tendsto (fun N => μ N j * α N ^ d * beta d α μ l N ^ (d + 1)) atTop (𝓝 0) := by
  have h1 := (muchLess_nucleationThreshold_iff hα hμ hl.1).2 hl.2
  have h2 : Tendsto (fun N => μ N l * α N ^ d * beta d α μ l N ^ (d + 1)) atTop (𝓝 0) := by
    refine Tendsto.congr (fun N => ?_) h1
    simp only [nucleationThreshold]
    rw [div_div_eq_mul_div, div_one, mul_assoc]
  obtain ⟨C, hC, h3⟩ := rate_le_mul hμ hinc hj hjl
  have h4 := h2.const_mul C
  rw [mul_zero] at h4
  refine squeeze_zero' ?_ ?_ h4
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have := beta_pos (d := d) hN (hα N) (hμ N) l
    have := hα N
    have := hμ N j hj
    positivity
  · filter_upwards [eventually_ge_atTop 1, h3] with N hN h5
    have := beta_pos (d := d) hN (hα N) (hμ N) l
    have := hα N
    calc μ N j * α N ^ d * beta d α μ l N ^ (d + 1)
        ≤ C * μ N l * α N ^ d * beta d α μ l N ^ (d + 1) := by gcongr
      _ = _ := by ring

/-- `α β_l ≪ N^{1/d}`: on the time scale `β_l` no ball wraps around the torus. -/
private theorem speed_mul_beta (hd : 1 ≤ d) (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hinc : AsympIncreasing μ) (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun N => α N * beta d α μ l N / torusSide d N) atTop (𝓝 0) := by
  have hfac : ∀ i ∈ Finset.Icc 1 l,
      Tendsto (fun N => α N / (torusSide d N ^ (d + 1) * μ N i)) atTop (𝓝 0) := by
    intro i hi
    have hi1 := (Finset.mem_Icc.1 hi).1
    have h1 : Tendsto (fun N => α N / (torusSide d N ^ (d + 1) * μ N 1)) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp hfill).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h2 : torusSide d N ^ (d + 1) = (N : ℝ) ^ (((d : ℝ) + 1) / d) := by
        rw [torusSide, ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
        congr 1
        push_cast
        field_simp
      have h3 : 0 < (N : ℝ) ^ (((d : ℝ) + 1) / d) := Real.rpow_pos_of_pos hN' _
      have := hα N
      have := hμ N 1 le_rfl
      simp only [Function.comp_apply, fillingThreshold]
      rw [h2]
      field_simp
    obtain ⟨C, hC, h3⟩ := rate_le_mul hμ hinc le_rfl hi1
    have h4 := h1.const_mul C
    rw [mul_zero] at h4
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have := torusSide_pos (d := d) hN
      have := hα N
      have := hμ N i hi1
      positivity
    · filter_upwards [eventually_ge_atTop 1, h3] with N hN h5
      have hL := torusSide_pos (d := d) hN
      have hαN := hα N
      have hμi := hμ N i hi1
      have hμ1 := hμ N 1 le_rfl
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc α N * (torusSide d N ^ (d + 1) * μ N 1)
          ≤ α N * (torusSide d N ^ (d + 1) * (C * μ N i)) := by gcongr
        _ = _ := by ring
  refine tendsto_zero_of_pow (n := (l - 1) * d + l) (by omega) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have := torusSide_pos (d := d) hN
    have := hα N
    have := beta_pos (d := d) hN (hα N) (hμ N) l
    positivity
  · have h1 := tendsto_finsetProd (Finset.Icc 1 l) hfac
    rw [Finset.prod_const, zero_pow (by simp; omega)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hL := torusSide_pos (d := d) hN
    have hαN := hα N
    have hX := beta_base_pos (d := d) hN (hα N) (hμ N) l
    have hprod : 0 < ∏ i ∈ Finset.Icc 1 l, μ N i :=
      Finset.prod_pos fun i hi => hμ N i (Finset.mem_Icc.1 hi).1
    rw [div_pow, mul_pow, eq_inv_of_mul_eq_one_right (prod_mul_beta_pow hN hαN (hμ N) hl),
      Finset.prod_div_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Icc, Nat.add_sub_cancel, ← torusSide_pow hd N]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring

end

/-! ### Failure probability on the natural time scales -/

section

variable {d : ℕ} {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ}

/-- Bound for the probability that one of the first `m` stages after the first mutation of type
`i + 1` fails: the first mutation is awaited for the time `M β`, and the next stages have the
windows `C κ`. -/
private noncomputable def badBound (d : ℕ) (α : ℕ → ℝ) (μ : ℕ → ℕ → ℝ) (i m : ℕ) (M C : ℝ)
    (N : ℕ) : ℝ :=
  2 ^ (i + 1) / (unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * d + (i + 1))! : ℝ) *
      M ^ (i * d + (i + 1))) +
    unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * d + (i + 1))! : ℝ) *
      (M + 1) ^ (i * d + (i + 1)) *
      (2 * (C * (kappa d α μ (i + 2) N / beta d α μ (i + 1) N)) *
        (unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * (d + 1))! : ℝ) * (M + 1) ^ (i * (d + 1)) +
          2 ^ i * (unitBallVolume d * (2 * (M + 1)) ^ d) *
            (μ N (i + 1) * α N ^ d * beta d α μ (i + 1) N ^ (d + 1)))) +
    ∑ n ∈ Finset.range m, (Real.exp (-(unitBallVolume d / (d + 1) * (C / 2) ^ (d + 1))) +
      2 * unitBallVolume d ^ 2 * C ^ (2 * d + 2) *
        (kappa d α μ (i + n + 3) N / kappa d α μ (i + n + 2) N))

section random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- At a large torus volume `N`, `AllGood` fails with probability at most `badBound`. -/
private theorem prob_bad_le (hd : 1 ≤ d) {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α N)
    (hμ : ∀ i, 1 ≤ i → 0 < μ N i) {i m : ℕ} {M C : ℝ} (hM : 0 < M) (hC : 0 < C)
    {S b : ℝ} (hbdef : b = beta d α μ (i + 1) N) (hS : S = (M + 1) * b)
    {ζ : ℕ → Ω → Config d (torusSide d N) S} (hm : ∀ i, Measurable (ζ i)) (hind : iIndepFun ζ P)
    (hlaw : ∀ i, IsPoissonLaw (P.map (ζ i)) (μ N (i + 1)))
    (h1 : C * kappa d α μ (i + 2) N ≤ b) (h2 : 2 * α N * S < torusSide d N / 2)
    (h3 : ∀ j, 1 ≤ j → j ≤ i + 1 → μ N j * (unitBallVolume d * (2 * α N * S) ^ d * S) ≤ 1)
    (h4 : ∀ n < m, kappa d α μ (i + n + 3) N ≤ kappa d α μ (i + n + 2) N / 2) :
    P {ω | ¬ AllGood (α N) i m (M * b)
      (fun n => C * kappa d α μ (i + n + 2) N) fun j => ζ j ω} ≤
        ENNReal.ofReal (badBound d α μ i m M C N) := by
  have hγ := unitBallVolume_pos d
  have hL := torusSide_pos (d := d) hN
  have hb : 0 < b := hbdef ▸ beta_pos (d := d) hN hα hμ (i + 1)
  have hκ : ∀ j, 1 ≤ j → 0 < kappa d α μ j N := fun j hj => kappa_pos (hμ j hj) hα
  have hLd := torusSide_pow hd N
  have hS0 : 0 < S := by rw [hS]; positivity
  have hTb : 0 < M * b := by positivity
  let δ : ℕ → ℝ := fun n => C * kappa d α μ (i + n + 2) N
  have hδ : ∀ n, 0 < δ n := fun n => mul_pos hC (hκ _ (by omega))
  have hδ0 : δ 0 ≤ b := h1
  have hTS : M * b + δ 0 ≤ S := by rw [hS]; linarith
  have hv0 := fun {t : ℝ} (ht : 0 ≤ t) =>
    volumeApprox_nonneg (d := d) (N := (N : ℝ)) (Nat.cast_nonneg N) hα.le hμ i ht
  have hμi := hμ (i + 1) (by omega)
  have hint : ∀ t, ∫ r in (0 : ℝ)..(b * t), μ N (i + 1) * volumeApprox d N (α N) (μ N) i r =
      unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * d + (i + 1))! : ℝ) * t ^ (i * d + (i + 1)) :=
    fun t => by
      rw [hbdef]
      exact integral_beta (d := d) hN hα hμ (k := i + 1) (by omega) t
  have hrate := rate_beta (d := d) hN hα hμ i (M + 1)
  rw [← hbdef, mul_comm b, ← hS] at hrate
  have hdecr : ∀ n ≤ m, δ n ≤ δ 0 := by
    intro n hn
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      refine le_trans ?_ (ih (by omega))
      have h5 := h4 n (by omega)
      have h6 := hκ (i + n + 2) (by omega)
      change C * kappa d α μ (i + n + 3) N ≤ C * kappa d α μ (i + n + 2) N
      gcongr
      linarith
  have hfirst := first_stage_bound hm hind hlaw hL hα hμ h2 i hTb (hδ 0).le hTS
    (fun j hj hji => le_trans (by have := hμ j hj; have := (hδ 0).le; gcongr) (h3 j hj hji))
    (by rw [hLd, mul_comm M b, hint M]; positivity)
  refine (prob_not_allGood_le hα (fun n => (hδ n).le) hTS).trans ?_
  have hstage : ∀ n ∈ Finset.range m, P {ω | InWindow S (δ n)
      (firsts (α N) i (fun j => ζ j ω) n) ∧ ¬ StageGood (α N) (δ n) (δ (n + 1))
        (firsts (α N) i (fun j => ζ j ω) n) (ζ (i + n + 1) ω)} ≤
      ENNReal.ofReal (Real.exp (-(unitBallVolume d / (d + 1) * (C / 2) ^ (d + 1))) +
      2 * unitBallVolume d ^ 2 * C ^ (2 * d + 2) *
        (kappa d α μ (i + n + 3) N / kappa d α μ (i + n + 2) N)) := by
    intro n hn
    have hn' := Finset.mem_range.1 hn
    have hκn := hκ (i + n + 2) (by omega)
    have hκn' := hκ (i + n + 3) (by omega)
    have hhalf : δ (n + 1) ≤ δ n / 2 := by
      have h5 := h4 n hn'
      change C * kappa d α μ (i + n + 3) N ≤ C * kappa d α μ (i + n + 2) N / 2
      rw [mul_div_assoc]
      gcongr
    have haδ : α N * δ n < torusSide d N / 2 := by
      refine lt_of_le_of_lt ?_ h2
      have h5 : δ n ≤ S := by
        refine (hdecr n hn'.le).trans (hδ0.trans ?_)
        rw [hS]
        nlinarith
      calc α N * δ n ≤ α N * S := by gcongr
        _ ≤ 2 * α N * S := by nlinarith [mul_pos hα hS0]
    refine (prob_stage_le hm hind hlaw hL hα hμ (fun n => (hδ n).le) hhalf haδ).trans ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by have := hδ n; have := hδ (n + 1); positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h6 := rate_mul_kappa_pow (d := d) (hμ (i + n + 2) (by omega)) hα
    congr 1
    · congr 2
      change unitBallVolume d / (d + 1) * μ N (i + n + 2) * α N ^ d *
        (C * kappa d α μ (i + n + 2) N / 2) ^ (d + 1) = _
      calc _ = unitBallVolume d / (d + 1) * (C / 2) ^ (d + 1) *
            (μ N (i + n + 2) * α N ^ d * kappa d α μ (i + n + 2) N ^ (d + 1)) := by
            rw [mul_div_right_comm, mul_pow]; ring
        _ = _ := by rw [h6, mul_one]
    · change (μ N (i + n + 2) * (unitBallVolume d *
        (α N * (C * kappa d α μ (i + n + 2) N)) ^ d)) ^ 2 * (C * kappa d α μ (i + n + 2) N) *
          (2 * (C * kappa d α μ (i + n + 3) N)) = _
      rw [mul_div_assoc', eq_div_iff hκn.ne']
      calc _ = 2 * unitBallVolume d ^ 2 * C ^ (2 * d + 2) * kappa d α μ (i + n + 3) N *
            (μ N (i + n + 2) * α N ^ d * kappa d α μ (i + n + 2) N ^ (d + 1)) ^ 2 := by ring
        _ = _ := by rw [h6]; ring
  refine (add_le_add hfirst (Finset.sum_le_sum hstage)).trans ?_
  have hnn : ∀ n ∈ Finset.range m, 0 ≤ Real.exp (-(unitBallVolume d / (d + 1) *
      (C / 2) ^ (d + 1))) + 2 * unitBallVolume d ^ 2 * C ^ (2 * d + 2) *
        (kappa d α μ (i + n + 3) N / kappa d α μ (i + n + 2) N) := fun n _ => by
    have := hκ (i + n + 2) (by omega)
    have := hκ (i + n + 3) (by omega)
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, hLd, mul_comm M b, hint M]
  have hδ00 := (hδ 0).le
  have hκ2 := hκ (i + 2) (by omega)
  have hsecond : (∫ t in (0 : ℝ)..(b * M + δ 0), μ N (i + 1) *
      volumeApprox d N (α N) (μ N) i t) * (μ N (i + 1) * (2 * δ 0) *
        (volumeApprox d N (α N) (μ N) i (b * M + δ 0) +
          2 ^ i * (unitBallVolume d * (2 * α N * (b * M + δ 0)) ^ d))) ≤
      unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * d + (i + 1))! : ℝ) *
      (M + 1) ^ (i * d + (i + 1)) *
      (2 * (C * (kappa d α μ (i + 2) N / b)) *
        (unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * (d + 1))! : ℝ) * (M + 1) ^ (i * (d + 1)) +
          2 ^ i * (unitBallVolume d * (2 * (M + 1)) ^ d) *
            (μ N (i + 1) * α N ^ d * b ^ (d + 1)))) := by
    have hbM : b * M + δ 0 ≤ S := by rw [mul_comm b M]; exact hTS
    have hbM0 : 0 ≤ b * M + δ 0 := by positivity
    have hvS := hv0 hS0.le
    calc _ ≤ (∫ t in (0 : ℝ)..S, μ N (i + 1) * volumeApprox d N (α N) (μ N) i t) *
          (μ N (i + 1) * (2 * δ 0) * (volumeApprox d N (α N) (μ N) i S +
            2 ^ i * (unitBallVolume d * (2 * α N * S) ^ d))) := by
          have h5 := volumeApprox_mono (d := d) (N := (N : ℝ)) (Nat.cast_nonneg N) hα.le hμ i
            hbM0 hbM
          have h6 := hv0 hbM0
          have h7 : ∫ t in (0 : ℝ)..(b * M + δ 0), μ N (i + 1) *
              volumeApprox d N (α N) (μ N) i t ≤
              ∫ t in (0 : ℝ)..S, μ N (i + 1) * volumeApprox d N (α N) (μ N) i t := by
            have hc : Continuous fun t => μ N (i + 1) * volumeApprox d N (α N) (μ N) i t :=
              continuous_const.mul (continuous_volumeApprox _ _ _ _ _)
            refine intervalIntegral.integral_mono_interval le_rfl hbM0 hbM ?_
              (hc.intervalIntegrable _ _)
            exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht =>
              mul_nonneg hμi.le (hv0 ht.1.le))
          have h8 : 0 ≤ ∫ t in (0 : ℝ)..S, μ N (i + 1) * volumeApprox d N (α N) (μ N) i t :=
            intervalIntegral.integral_nonneg hS0.le fun t ht => mul_nonneg hμi.le (hv0 ht.1)
          gcongr
      _ = _ := by
          rw [hS, mul_comm (M + 1) b, hint (M + 1), mul_comm b (M + 1), ← hS]
          congr 1
          change μ N (i + 1) * (2 * (C * kappa d α μ (i + 2) N)) * _ = _
          have h9 : (2 * α N * S) ^ d = α N ^ d * b ^ d * (2 * (M + 1)) ^ d := by
            rw [hS, ← mul_pow, ← mul_pow]
            congr 1
            ring
          rw [← hrate, h9]
          field_simp
          ring
  rw [badBound, ← hbdef, ENNReal.ofReal_add (add_nonneg (by positivity) (by positivity))
    (Finset.sum_nonneg hnn), ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr

end random

end

/-! ### The limit -/

section

variable {d : ℕ} {α : ℕ → ℝ} {μ : ℕ → ℕ → ℝ}

/-- The limit of `badBound` as `N → ∞`. -/
private theorem tendsto_badBound (hα : ∀ N, 0 < α N) (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    (hinc : AsympIncreasing μ) {i : ℕ} (hl : i + 1 ∈ nucleationSet d α μ)
    (hnext : MuchGreater (fun N => μ N (i + 2)) (nucleationThreshold d α μ (i + 1)))
    (hsep : ∀ j, i + 2 ≤ j → MuchLess (fun N => μ N j) (fun N => μ N (j + 1))) (m : ℕ) (M C : ℝ) :
    Tendsto (badBound d α μ i m M C) atTop
      (𝓝 (2 ^ (i + 1) / (unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * d + (i + 1))! : ℝ) *
        M ^ (i * d + (i + 1))) +
        m * Real.exp (-(unitBallVolume d / (d + 1) * (C / 2) ^ (d + 1))))) := by
  have h1 : Tendsto (fun N => kappa d α μ (i + 2) N / beta d α μ (i + 1) N) atTop (𝓝 0) :=
    kappa_div_beta hα hμ hnext
  have h2 := rate_mul_beta_pow hα hμ hinc hl (j := i + 1) (by omega) le_rfl
  have h3 : ∀ n, Tendsto (fun N => kappa d α μ (i + n + 3) N / kappa d α μ (i + n + 2) N) atTop
      (𝓝 0) := fun n => kappa_div_kappa hα hμ (by omega) (hsep (i + n + 2) (by omega))
  have h4 := tendsto_finsetSum (Finset.range m) fun n _ =>
    ((h3 n).const_mul (2 * unitBallVolume d ^ 2 * C ^ (2 * d + 2))).const_add
      (Real.exp (-(unitBallVolume d / (d + 1) * (C / 2) ^ (d + 1))))
  have h5 := (((h1.const_mul C).const_mul 2).mul ((h2.const_mul
    (2 ^ i * (unitBallVolume d * (2 * (M + 1)) ^ d))).const_add
      (unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * (d + 1))! : ℝ) *
        (M + 1) ^ (i * (d + 1))))).const_mul (unitBallVolume d ^ i * (d ! : ℝ) ^ i /
          ((i * d + (i + 1))! : ℝ) * (M + 1) ^ (i * d + (i + 1)))
  have h6 := (h5.const_add (2 ^ (i + 1) / (unitBallVolume d ^ i * (d ! : ℝ) ^ i /
    ((i * d + (i + 1))! : ℝ) * M ^ (i * d + (i + 1))))).add h4
  refine (Tendsto.congr (fun N => ?_) h6).trans (le_of_eq ?_)
  · rw [badBound]
  · congr 1
    simp

/-- The limit of `badBound` is small for a suitable `M` and all large `C`. -/
private theorem exists_window (d i m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ C : ℝ in atTop,
      2 ^ (i + 1) / (unitBallVolume d ^ i * (d ! : ℝ) ^ i / ((i * d + (i + 1))! : ℝ) *
        M ^ (i * d + (i + 1))) +
        m * Real.exp (-(unitBallVolume d / (d + 1) * (C / 2) ^ (d + 1))) < ε := by
  have hγ := unitBallVolume_pos d
  have h1 : Tendsto (fun M : ℝ => 2 ^ (i + 1) / (unitBallVolume d ^ i * (d ! : ℝ) ^ i /
      ((i * d + (i + 1))! : ℝ) * M ^ (i * d + (i + 1)))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_pow_atTop (by omega)).const_mul_atTop (by positivity)
  obtain ⟨M, hM1, hM2⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_gt_atTop 0)).exists
  have h2 : Tendsto (fun C : ℝ => m * Real.exp (-(unitBallVolume d / (d + 1) *
      (C / 2) ^ (d + 1)))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun C : ℝ => unitBallVolume d / (d + 1) * (C / 2) ^ (d + 1)) atTop atTop :=
      ((tendsto_pow_atTop (Nat.succ_ne_zero d)).comp
        (tendsto_id.atTop_div_const two_pos)).const_mul_atTop (by positivity)
    have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul (m : ℝ)
    rw [mul_zero] at h4
    exact h4
  refine ⟨M, hM2, (h2.eventually (gt_mem_nhds (half_pos hε))).mono fun C hC => ?_⟩
  linarith

/-- Theorem 6 with the types written as `l = i + 1`, `j = i + n + 1` and `k = i + n' + 1`. -/
private theorem tendsto_distance_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d) (hα : ∀ N, 0 < α N)
    (hμ : ∀ N i, 1 ≤ i → 0 < μ N i) {η : ℕ → ℕ → Ω → Measure (SpaceTime d)}
    (hM : IsSpatialMutationModel P d μ η) (hinc : AsympIncreasing μ)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α)) {i : ℕ}
    (hl : i + 1 ∈ nucleationSet d α μ)
    (hnext : MuchGreater (fun N => μ N (i + 2)) (nucleationThreshold d α μ (i + 1)))
    (hsep : ∀ j, i + 2 ≤ j → MuchLess (fun N => μ N j) (fun N => μ N (j + 1)))
    {n n' : ℕ} (hnn : n < n') {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N => P.real {ω | firstMutationDistance α η N (i + n + 1) (i + n' + 1) ω /
      (α N * kappa d α μ (i + n + 2) N) ≤ s}) atTop (𝓝 (radiusCDF d s)) := by
  have hγ := unitBallVolume_pos d
  rw [Metric.tendsto_nhds]
  intro ε hε
  set e := ε / 4 with he
  have he0 : 0 < e := by positivity
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.1 (continuousAt_radiusCDF (d := d) hs) e he0
  set w := min (r / 2) (s / 2) with hw
  have hw0 : 0 < w := lt_min (by positivity) (by positivity)
  have hwr : w < r := (min_le_left _ _).trans_lt (by linarith)
  have hws : w < s := (min_le_right _ _).trans_lt (by linarith)
  have hF1 : radiusCDF d (s + w) < radiusCDF d s + e := by
    have h := hr (x := s + w) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hw0]; exact hwr)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).2]
  have hF2 : radiusCDF d s - e < radiusCDF d (s - w) := by
    have h := hr (x := s - w) (by
      rw [Real.dist_eq, show s - w - s = -w by ring, abs_neg, abs_of_pos hw0]; exact hwr)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).1]
  obtain ⟨M, hM0, hMC⟩ := exists_window d i n' he0
  obtain ⟨C, ⟨hC1, hC2⟩, hC0⟩ := ((hMC.and ((tendsto_truncated (d := d) (s := s - w)
    (by linarith)).eventually (lt_mem_nhds (sub_lt_self _ he0)))).and
      (eventually_gt_atTop 0)).exists
  have hev1 := (tendsto_badBound hα hμ hinc hl hnext hsep n' M C).eventually (gt_mem_nhds hC1)
  have hev2 : ∀ᶠ N in atTop, C * kappa d α μ (i + 2) N ≤ beta d α μ (i + 1) N := by
    have h1 : Tendsto (fun N => kappa d α μ (i + 2) N / beta d α μ (i + 1) N) atTop (𝓝 0) :=
      kappa_div_beta hα hμ hnext
    filter_upwards [h1.eventually (gt_mem_nhds (by positivity : 0 < 1 / C)),
      eventually_ge_atTop 1] with N h2 hN
    rw [div_lt_div_iff₀ (beta_pos hN (hα N) (hμ N) _) hC0] at h2
    linarith
  have hev3 : ∀ᶠ N in atTop, 2 * α N * ((M + 1) * beta d α μ (i + 1) N) < torusSide d N / 2 := by
    have h1 := speed_mul_beta hd hα hμ hinc hfill (l := i + 1) (by omega)
    filter_upwards [h1.eventually (gt_mem_nhds (by positivity : 0 < 1 / (4 * (M + 1)))),
      eventually_ge_atTop 1] with N h2 hN
    rw [div_lt_div_iff₀ (torusSide_pos hN) (by positivity)] at h2
    linarith
  have hev4 : ∀ᶠ N in atTop, ∀ j ∈ Finset.Icc 1 (i + 1), μ N j * (unitBallVolume d *
      (2 * α N * ((M + 1) * beta d α μ (i + 1) N)) ^ d * ((M + 1) * beta d α μ (i + 1) N)) ≤ 1 := by
    refine (eventually_all_finset _).2 fun j hj => ?_
    have h1 := (rate_mul_beta_pow hα hμ hinc hl (Finset.mem_Icc.1 hj).1
      (Finset.mem_Icc.1 hj).2).const_mul (unitBallVolume d * (2 * (M + 1)) ^ d * (M + 1))
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with N h2
    refine le_trans (le_of_eq ?_) h2.le
    rw [show 2 * α N * ((M + 1) * beta d α μ (i + 1) N) =
      2 * (M + 1) * (α N * beta d α μ (i + 1) N) by ring, mul_pow, mul_pow]
    ring
  have hev5 : ∀ᶠ N in atTop, ∀ k ∈ Finset.range n', kappa d α μ (i + k + 3) N ≤
      kappa d α μ (i + k + 2) N / 2 := by
    refine (eventually_all_finset _).2 fun k _ => ?_
    have h1 := kappa_div_kappa (d := d) hα hμ (by omega) (hsep (i + k + 2) (by omega))
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N h2
    rw [div_lt_div_iff₀ (kappa_pos (hμ N _ (by omega)) (hα N)) two_pos] at h2
    linarith
  have hev6 : ∀ᶠ N in atTop, C * kappa d α μ (i + n + 3) N ≤ w * kappa d α μ (i + n + 2) N := by
    have h1 := (kappa_div_kappa (d := d) hα hμ (by omega)
      (hsep (i + n + 2) (by omega))).const_mul C
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hw0)] with N h2
    have hk := kappa_pos (d := d) (hμ N (i + n + 2) (by omega)) (hα N)
    rw [mul_div_assoc', div_lt_iff₀ hk] at h2
    exact h2.le
  filter_upwards [hev1, hev2, hev3, hev4, hev5, hev6, eventually_ge_atTop 1] with N h1 h2 h3 h4 h5
    h6 hN
  have hL := torusSide_pos (d := d) hN
  have hαN := hα N
  have hb := beta_pos (d := d) hN hαN (hμ N) (i + 1)
  have hS : 0 < (M + 1) * beta d α μ (i + 1) N := by positivity
  choose ζ hζm hζae hζlaw using fun i' => exists_config (hμ N (i' + 1) (by omega)) hL hS
    (hM.poisson N (i' + 1) (by omega))
  have hind : iIndepFun ζ P := iIndepFun_config (hM.indep N) hζae
  let pt : Ω → ℕ → Set (SpaceTime d) := fun ω j => atoms (η N j ω)
  have hpt : ∀ᵐ ω ∂P, ∀ j, ∀ p : SpaceTime d, p.2 ≤ (M + 1) * beta d α μ (i + 1) N →
      (p ∈ pt ω (j + 1) ↔ p ∈ pts (ζ j ω)) := by
    filter_upwards [ae_all_iff.2 hζae] with ω hω j p hp
    rw [← Finset.mem_coe, ← atoms_config, hω j]
    simp only [pt, atoms, mem_ofPred_eq]
    rw [Measure.restrict_apply (measurableSet_singleton p),
      inter_eq_left.2 (singleton_subset_iff.2 hp)]
  have hκ : ∀ j, 1 ≤ j → 0 < kappa d α μ j N := fun j hj => kappa_pos (hμ N j hj) hαN
  let δ : ℕ → ℝ := fun k => C * kappa d α μ (i + k + 2) N
  have hδ : ∀ k, 0 < δ k := fun k => mul_pos hC0 (hκ _ (by omega))
  have hTH : M * beta d α μ (i + 1) N + δ 0 ≤ (M + 1) * beta d α μ (i + 1) N := by
    have : δ 0 ≤ beta d α μ (i + 1) N := h2
    linarith
  have hbad : P {ω | ¬ AllGood (α N) i n' (M * beta d α μ (i + 1) N) δ fun j => ζ j ω} ≤
      ENNReal.ofReal e :=
    (prob_bad_le hd hN hαN (hμ N) hM0 hC0 rfl rfl hζm hind hζlaw h2 h3
      (fun j hj hji => h4 j (Finset.mem_Icc.2 ⟨hj, hji⟩))
      (fun k hk => h5 k (Finset.mem_range.2 hk))).trans (ENNReal.ofReal_le_ofReal h1.le)
  have hκn := hκ (i + n + 2) (by omega)
  have hακ : 0 < α N * kappa d α μ (i + n + 2) N := mul_pos hαN hκn
  have hset : {ω | firstMutationDistance α η N (i + n + 1) (i + n' + 1) ω /
      (α N * kappa d α μ (i + n + 2) N) ≤ s} = {ω | mutationDistance (torusSide d N) (α N) (pt ω)
        (i + n + 1) (i + n' + 1) ≤ s * (α N * kappa d α μ (i + n + 2) N)} := by
    ext ω
    exact div_le_iff₀ hακ
  rw [hset]
  set D := {ω | mutationDistance (torusSide d N) (α N) (pt ω) (i + n + 1) (i + n' + 1) ≤
    s * (α N * kappa d α μ (i + n + 2) N)} with hD
  have hshift : α N * δ (n + 1) ≤ w * (α N * kappa d α μ (i + n + 2) N) := by
    calc α N * δ (n + 1) ≤ α N * (w * kappa d α μ (i + n + 2) N) := by gcongr; exact h6
      _ = _ := by ring
  have haδ : α N * δ n < torusSide d N / 2 := by
    have h7 : δ n ≤ δ 0 := by
      have : ∀ k ≤ n', δ k ≤ δ 0 := by
        intro k hk
        induction k with
        | zero => exact le_rfl
        | succ k ih =>
          refine le_trans ?_ (ih (by omega))
          have h8 := h5 k (Finset.mem_range.2 (by omega))
          have h9 := hκ (i + k + 2) (by omega)
          change C * kappa d α μ (i + k + 3) N ≤ C * kappa d α μ (i + k + 2) N
          gcongr
          linarith
      exact this n hnn.le
    have h8 : δ n ≤ (M + 1) * beta d α μ (i + 1) N := by
      have h9 : 0 < M * beta d α μ (i + 1) N := by positivity
      linarith
    refine lt_of_le_of_lt ?_ h3
    calc α N * δ n ≤ α N * ((M + 1) * beta d α μ (i + 1) N) := by gcongr
      _ ≤ 2 * α N * ((M + 1) * beta d α μ (i + 1) N) := by nlinarith [mul_pos hαN hS]
  have hscale : ∀ r, 0 ≤ r → hitLaw d (μ N (i + n + 2)) (α N) (δ n)
      (r * (α N * kappa d α μ (i + n + 2) N)) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..C, radiusDensity d r t) := fun r hr =>
    hitLaw_scaled (hμ N _ (by omega)) hαN hκn hC0.le hr
      (rate_mul_kappa_pow (hμ N _ (by omega)) hαN)
  have hR : 0 ≤ s * (α N * kappa d α μ (i + n + 2) N) := by positivity
  have hαδ : 0 < α N * δ (n + 1) := mul_pos hαN (hδ _)
  have hup : P D ≤ ENNReal.ofReal (radiusCDF d (s + w)) + ENNReal.ofReal e := by
    refine (distance_upper hζm hind hζlaw hL hαN (hμ N) hδ hTH hpt hnn le_rfl haδ hR).trans
      (add_le_add ?_ hbad)
    refine (hitLaw_mono hαN (by positivity) (r' := (s + w) * (α N * kappa d α μ (i + n + 2) N))
      (by linarith)).trans ?_
    rw [hscale _ (by linarith)]
    exact ENNReal.ofReal_le_ofReal (truncated_le_radiusCDF (by linarith) hC0.le)
  have hsub : (s - w) * (α N * kappa d α μ (i + n + 2) N) ≤
      s * (α N * kappa d α μ (i + n + 2) N) - α N * δ (n + 1) := by linarith
  have hsw : 0 ≤ (s - w) * (α N * kappa d α μ (i + n + 2) N) :=
    mul_nonneg (by linarith) (by positivity)
  have hlow : ENNReal.ofReal (∫ t in (0 : ℝ)..C, radiusDensity d (s - w) t) ≤
      P D + ENNReal.ofReal (2 * e) := by
    have h7 := distance_lower hζm hind hζlaw hL hαN (hμ N) (i₀ := i) hδ hTH hpt hnn le_rfl haδ
      (R := s * (α N * kappa d α μ (i + n + 2) N)) (hsw.trans hsub)
    have h8 : hitLaw d (μ N (i + n + 2)) (α N) (δ n)
        (s * (α N * kappa d α μ (i + n + 2) N) - α N * δ (n + 1)) ≤ 1 := by
      refine (hitLaw_mono hαN (hsw.trans hsub)
        (r' := s * (α N * kappa d α μ (i + n + 2) N)) (by linarith)).trans ?_
      rw [hscale _ hs.le]
      exact ENNReal.ofReal_le_one.2 ((truncated_le_radiusCDF hs.le hC0.le).trans
        (radiusCDF_le_one hs.le))
    rw [← hscale _ (by linarith)]
    refine (hitLaw_mono hαN hsw hsub).trans (h7.trans (add_le_add le_rfl ?_))
    calc _ ≤ (1 + 1) * ENNReal.ofReal e := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num
  have hDtop : P D ≠ ∞ := measure_ne_top _ _
  have hup' : P.real D ≤ radiusCDF d (s + w) + e := by
    refine ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (radiusCDF_nonneg (by linarith)) he0.le) ?_
    rw [ENNReal.ofReal_add (radiusCDF_nonneg (by linarith)) he0.le]
    exact hup
  have hlow' : ∫ t in (0 : ℝ)..C, radiusDensity d (s - w) t ≤ P.real D + 2 * e := by
    rw [← ofReal_measureReal hDtop, ← ENNReal.ofReal_add measureReal_nonneg (by positivity)] at hlow
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg (by positivity))).1 hlow
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end Domains.Biology.CancerGenomics.SpatialMutationDistanceMixed

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

open Domains.Biology.CancerGenomics.SpatialMutationDistanceMixed

/-- **Distance between first mutations in the mixed regime** (Theorem 6 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≫ α / N^{(d+1)/d}`. Let `l` be the
largest nucleation index (the greatest element of `nucleationSet`, equation (7)), with `l ≥ 2`,
let `μ_{l+1} ≫ 1 / (α^d β_l^{d+1})` and `μ_{l+1} ≪ μ_{l+2} ≪ ⋯` (equation (11)), and let
`l ≤ j < k`. Then for every `s > 0`, `P(D_{j,k} / (α κ_{j+1}) ≤ s)` converges to
`∫_0^∞ γ_d min(t, s)^d exp(-γ_d t^{d+1} / (d+1)) dt` (`radiusCDF`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 6. -/
theorem tendsto_firstMutationDistance_mixed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    {l : ℕ} (hl : IsGreatest (nucleationSet d α μ) l) (hl2 : 2 ≤ l)
    (hnext : MuchGreater (fun N => μ N (l + 1)) (nucleationThreshold d α μ l))
    (hsep : ∀ i, l + 1 ≤ i → MuchLess (fun N => μ N i) (fun N => μ N (i + 1))) {j k : ℕ}
    (hlj : l ≤ j) (hjk : j < k) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N => P.real {ω | firstMutationDistance α η N j k ω /
      (α N * kappa d α μ (j + 1) N) ≤ s}) atTop (𝓝 (radiusCDF d s)) := by
  obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = i + n + 1 := ⟨j - (i + 1), by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', k = i + n' + 1 := ⟨k - (i + 1), by omega⟩
  exact tendsto_distance_aux hd hα hμ hM hinc hfill hl.1 hnext hsep (by omega) hs

end WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted
