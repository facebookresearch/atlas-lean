/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Analytic sets are universally measurable

A subset of a topological space is analytic (`MeasureTheory.AnalyticSet`) if it is empty or a
continuous image of `ℕ → ℕ`. Every analytic subset of a Polish space belongs to the completion of
the Borel σ-algebra with respect to every Borel probability measure.

## Main results

* `MeasureTheory.AnalyticSet.exists_lt_isCompact`: for a finite measure on a Hausdorff space, an
  analytic set is approximated in outer measure from inside by compact sets.
* `MeasureTheory.AnalyticSet.nullMeasurableSet`: an analytic subset of a Hausdorff space is
  null-measurable for every s-finite measure.
* `MeasureTheory.AnalyticSet.universallyMeasurable`: the case of Borel probability measures on a
  Polish space.

## Proof

Let `f : (ℕ → ℕ) → X` be continuous with range `s`, let `μ` be a finite measure and let `t < μ s`.
The outer measure of an increasing union of sets is the supremum of their outer measures, whether or
not the sets are measurable. So bounds `b 0`, `b 1`, … can be chosen one after the other such that
the image of `{x | ∀ i < k, x i ≤ b i}` has outer measure more than `t` for every `k`. The closures
of these images decrease as `k` grows, and their intersection lies in the image of the compact box
`{x | x ≤ b}`. That image is thus a compact subset of `s` of measure at least `t`, and countably
many such sets fill `s` up to a null set.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*}

/-- If the range of `f` has outer measure more than `t`, then the terms of the sequences can be
bounded one after the other so that their image under `f` keeps outer measure more than `t`. -/
private theorem exists_forall_lt_measure_image [MeasurableSpace X] {μ : Measure X}
    {f : (ℕ → ℕ) → X} {t : ℝ≥0∞} (ht : t < μ (range f)) :
    ∃ b : ℕ → ℕ, ∀ k, t < μ (f '' {x | ∀ i < k, x i ≤ b i}) := by
  have step (k : ℕ) (S : {S : Set (ℕ → ℕ) // t < μ (f '' S)}) :
      ∃ n, t < μ (f '' (S.1 ∩ {x | x k ≤ n})) := by
    have hmono : Monotone fun n ↦ f '' (S.1 ∩ {x | x k ≤ n}) := fun m n hmn ↦
      image_mono (inter_subset_inter_right _ fun x hx ↦ le_trans hx hmn)
    have hS : f '' S.1 = ⋃ n, f '' (S.1 ∩ {x | x k ≤ n}) := by
      rw [← image_iUnion, ← inter_iUnion, inter_eq_left.mpr]
      exact fun x _ ↦ mem_iUnion.mpr ⟨x k, by simp⟩
    have := S.2
    rwa [hS, hmono.measure_iUnion, lt_iSup_iff] at this
  choose n hn using step
  let S (k : ℕ) : {S : Set (ℕ → ℕ) // t < μ (f '' S)} :=
    k.rec ⟨univ, by rwa [image_univ]⟩ fun k S ↦ ⟨S.1 ∩ {x | x k ≤ n k S}, hn k S⟩
  refine ⟨fun k ↦ n k (S k), fun k ↦ ?_⟩
  suffices h : (S k).1 = {x | ∀ i < k, x i ≤ n i (S i)} from h ▸ (S k).2
  induction k with
  | zero => simp [S]
  | succ k ih =>
    change (S k).1 ∩ {x | x k ≤ n k (S k)} = _
    ext x
    simp only [ih, mem_inter_iff, mem_ofPred_eq, Nat.forall_lt_succ_right]

private theorem isCompact_Iic_nat_nat (b : ℕ → ℕ) : IsCompact (Iic b) :=
  Icc_bot (a := b) ▸ isCompact_Icc

/-- An open set containing the box `{x | x ≤ b}` of `ℕ → ℕ` contains, for some `k`, every sequence
whose first `k` terms are at most those of `b`. -/
private theorem exists_forall_lt_le_subset {U : Set (ℕ → ℕ)} (hU : IsOpen U) {b : ℕ → ℕ}
    (hb : Iic b ⊆ U) : ∃ k, {x : ℕ → ℕ | ∀ i < k, x i ≤ b i} ⊆ U := by
  by_contra! h
  simp only [not_subset] at h
  choose z hz hzU using h
  -- Replacing the terms of `z k` from the `k`-th on by `0` gives a point of the box.
  let w (k i : ℕ) : ℕ := if i < k then z k i else 0
  have hw (k : ℕ) : w k ∈ Iic b := fun i ↦ by
    by_cases hi : i < k
    · simpa [w, hi] using hz k i hi
    · simp [w, hi]
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_Iic_nat_nat b).tendsto_subseq hw
  have hlim' : Tendsto (z ∘ φ) atTop (𝓝 a) := by
    rw [tendsto_pi_nhds] at hlim ⊢
    refine fun i ↦ (hlim i).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop i] with j hj
    simp [w, hj]
  obtain ⟨j, hj⟩ := (hlim'.eventually (hU.mem_nhds (hb ha))).exists
  exact hzU _ hj

/-- For a continuous `f` into a Hausdorff space, a point in the closure, for every `k`, of the image
of the sequences whose first `k` terms are at most those of `b` is in the image of the box
`{x | x ≤ b}`. -/
private theorem iInter_closure_image_subset [TopologicalSpace X] [T2Space X] {f : (ℕ → ℕ) → X}
    (hf : Continuous f) (b : ℕ → ℕ) :
    ⋂ k, closure (f '' {x | ∀ i < k, x i ≤ b i}) ⊆ f '' Iic b := by
  intro y hy
  by_contra hyb
  obtain ⟨U, V, hU, hV, hbU, hyV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact ((isCompact_Iic_nat_nat b).image hf) isCompact_singleton
      (disjoint_singleton_right.mpr hyb)
  obtain ⟨k, hk⟩ := exists_forall_lt_le_subset (hU.preimage hf) (image_subset_iff.mp hbU)
  have hkV : closure (f '' {x | ∀ i < k, x i ≤ b i}) ⊆ Vᶜ :=
    closure_minimal ((image_subset_iff.mpr hk).trans hUV.subset_compl_right) hV.isClosed_compl
  exact hkV (mem_iInter.mp hy k) (hyV rfl)

namespace AnalyticSet

variable [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {s : Set X}

/-- **Compact inner approximation of analytic sets.** Let `μ` be a finite measure on a Hausdorff
space `X` whose σ-algebra contains the open sets, and let `s` be an analytic subset of `X`. For
every `r < μ s`, where `μ s` is the outer measure of `s`, there is a compact set `K ⊆ s` with
`r < μ K`. -/
theorem exists_lt_isCompact [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]
    (hs : AnalyticSet s) {r : ℝ≥0∞} (hr : r < μ s) : ∃ K, K ⊆ s ∧ IsCompact K ∧ r < μ K := by
  obtain ⟨Z, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
  have : Nonempty Z := by
    by_contra h
    simp [range_eq_empty_iff.mpr (not_nonempty_iff.mp h)] at hr
  obtain ⟨p, hp, hpZ⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
  have hf : Continuous (g ∘ p) := hg.comp hp
  rw [← hpZ.range_comp g] at hr ⊢
  obtain ⟨t, hrt, ht⟩ := exists_between hr
  obtain ⟨b, hb⟩ := exists_forall_lt_measure_image ht
  refine ⟨g ∘ p '' Iic b, image_subset_range _ _, (isCompact_Iic_nat_nat b).image hf,
    hrt.trans_le ?_⟩
  have hanti : Antitone fun k ↦ closure (g ∘ p '' {x | ∀ i < k, x i ≤ b i}) := fun j k hjk ↦
    closure_mono (image_mono (ofPred_subset_ofPred.mpr fun x hx i hi ↦ hx i (hi.trans_le hjk)))
  calc
    t ≤ ⨅ k, μ (closure (g ∘ p '' {x | ∀ i < k, x i ≤ b i})) :=
      le_iInf fun k ↦ (hb k).le.trans (measure_mono subset_closure)
    _ = μ (⋂ k, closure (g ∘ p '' {x | ∀ i < k, x i ≤ b i})) :=
      (hanti.measure_iInter (fun k ↦ isClosed_closure.measurableSet.nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩).symm
    _ ≤ μ (g ∘ p '' Iic b) := measure_mono (iInter_closure_image_subset hf b)

/-- **Null-measurability of analytic sets in Hausdorff spaces.** Let `μ` be an s-finite measure on a
Hausdorff space `X` whose σ-algebra contains the open sets. Every analytic subset `s` of `X` is
null-measurable for `μ`: it differs from a measurable set by a `μ`-null set. -/
theorem nullMeasurableSet [T2Space X] [OpensMeasurableSpace X] [SFinite μ]
    (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  obtain ⟨ν, _, hμν, -⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  refine NullMeasurableSet.mono_ac ?_ hμν
  obtain h0 | h0 := eq_or_ne (ν s) 0
  · exact .of_null h0
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.mpr h0)
  choose K hKs hK huK using fun n ↦ hs.exists_lt_isCompact (hu n).2
  have hKm : NullMeasurableSet (⋃ n, K n) ν :=
    (MeasurableSet.iUnion fun n ↦ (hK n).measurableSet).nullMeasurableSet
  exact hKm.congr (ae_eq_of_subset_of_measure_ge (iUnion_subset hKs)
    (le_of_tendsto' hlim fun n ↦ (huK n).le.trans (measure_mono (subset_iUnion K n))) hKm
    (measure_ne_top ν s))

/-- **Analytic sets are universally measurable.** Every analytic subset `s` of a Polish space `X`
belongs to the completion of the Borel σ-algebra of `X` with respect to every Borel probability
measure `μ` on `X`: it differs from a Borel set by a `μ`-null set.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978, Section 7.6, Proposition 7.42 and Corollary 7.42.1, pp. 167–169
(not read; unverified). -/
theorem universallyMeasurable [PolishSpace X] [BorelSpace X] (hs : AnalyticSet s)
    (μ : Measure X) [IsProbabilityMeasure μ] : NullMeasurableSet s μ :=
  hs.nullMeasurableSet

end AnalyticSet

end MeasureTheory
