/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EntranceIndependence

/-! # Supermultiplicativity of upper half-space crossing probabilities -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation StatMech MeasureTheory Filter Topology
open scoped NNReal

variable {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (m : V → V → A)

omit [Countable V] [G.LocallyFinite] in
private theorem upper_concat {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hf : ∀ x y : V, (suborbit Γ x y).Finite) {o y : V} {s t : ℝ} (ht : 0 ≤ t)
    (F K : Finset (Sym2 V)) : entranceEvent G (modularRatio Γ) o t F y ∩
      halfSpaceWindow G (modularRatio Γ) y s K ⊆ halfSpaceEvent G (modularRatio Γ) o (t+s) := by
  rintro ω ⟨⟨hoy, hpre⟩, hpost⟩
  obtain ⟨z, hz, hw⟩ := Set.mem_iUnion₂.mp hpost
  have hy := (Real.one_le_exp ht).trans hoy
  have hnest := upperGraph_le_of_height G hf hy
  refine ⟨z, ?_, (hpre.mono inf_le_left).trans
    (hw.mono (inf_le_left.trans (inf_le_inf_left _ hnest)))⟩
  rw [Real.exp_add, ← modularRatio_mul Γ hf o y z]
  exact mul_le_mul hoy hz (Real.exp_pos _).le (zero_le_one.trans hy)

/-- **Concatenating half-space crossings.** In a connected, locally finite countable graph
with a transitive group of mark-preserving automorphisms, the probabilities for its modular
half-spaces satisfy $A_p(t)A_p(s)\le A_p(t+s)$ for $t>0$ and $s\ge0$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceProb_mul_le (hc : G.Connected) (htm : MarkTransitive G m) (o : V)
    (p : ℝ≥0) (hp : p ≤ 1) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    let D := modularRatio (markedAut G m)
    halfSpaceProb G D o p hp t * halfSpaceProb G D o p hp s ≤ halfSpaceProb G D o p hp (t+s) := by
  classical
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  have hf := finite_markedAut_suborbit G m hc
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  have hroot : D o o < Real.exp t := by
    have hn := Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self o) (hf o o)
    change (↑(suborbit Γ o o).ncard : ℝ) / ↑(suborbit Γ o o).ncard < _
    rw [div_self (Nat.cast_ne_zero.mpr hn)]; exact Real.one_lt_exp_iff.mpr ht
  have hshift (y : V) : halfSpaceProb G D o p hp s = halfSpaceProb G D y p hp s := by
    obtain ⟨g, hg⟩ := exists_markedAut_smul G m htm o y
    exact hg ▸ halfSpaceProb_iso (markedAutIso G m g) D D o
      (fun x => modularRatio_smul Γ g o x) p hp s
  apply le_of_tendsto ((tendsto_halfSpaceWindow G D o p hp t).mul_const _) (Eventually.of_forall ?_)
  intro F
  let U := F.biUnion Sym2.toFinset
  let T := U.filter (fun y => Real.exp t ≤ D o y)
  let P := entranceEvent G D o t F
  obtain ⟨C, hC, hdis, hdep, hcov⟩ := disjoint_cylinder_selection T P (lowerWindow D o t F)
    (fun y _ => entrance_dependsOn G D o t F y)
  have hcover : (⋃ i ∈ T, C i) = halfSpaceWindow G D o t F := by
    rw [hcov, halfSpaceWindow_entrances G D o t F hroot]
    ext ω
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi, hw⟩ => ⟨i, (Finset.mem_filter.mp hi).1, hw⟩,
      fun ⟨i, hi, hw⟩ => ⟨i, Finset.mem_filter.mpr ⟨hi, hw.1⟩, hw⟩⟩
  have hmeas (y : V) : MeasurableSet (C y) := Percolation.measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event (hdep y))
  have hsum := measureReal_biUnion_finset (μ := μ) hdis (fun i _ => hmeas i)
  rw [hcover] at hsum
  change μ.real (halfSpaceWindow G D o t F) * halfSpaceProb G D o p hp s ≤ _
  rw [hsum, Finset.sum_mul]
  have hlim := tendsto_finsetSum T fun i _ =>
    (tendsto_halfSpaceWindow G D i p hp s).const_mul (μ.real (C i))
  simp_rw [← hshift] at hlim
  apply le_of_tendsto hlim (Eventually.of_forall ?_)
  intro K
  let B i := halfSpaceWindow G D i s K
  have hI (i : V) (hi : i ∈ T) : μ.real (C i) * μ.real (B i) = μ.real (C i ∩ B i) := by
    have hd := lower_disjoint_upper G hf (Finset.mem_filter.mp hi).2 F K
    exact (StatMech.Percolation.indep_cylinder_inf p hp _ _ _ _ hd
      (ih_indicator_dependsOn_of_event (hdep i))
      (ih_indicator_dependsOn_of_event (halfSpaceWindow_trim_dep G D i s K))).symm
  calc (∑ i ∈ T, μ.real (C i) * μ.real (B i)) = ∑ i ∈ T, μ.real (C i ∩ B i) :=
         Finset.sum_congr rfl hI
       _ = μ.real (⋃ i ∈ T, C i ∩ B i) :=
         (measureReal_biUnion_finset (hdis.mono (fun _ => Set.inter_subset_left))
           (fun i _ => (hmeas i).inter (Percolation.measurableSet_of_dependsOn
             (ih_indicator_dependsOn_of_event (halfSpaceWindow_properties G D i s K).2)))).symm
       _ ≤ _ := measureReal_mono (μ := μ) (Set.iUnion₂_subset (fun i _ ω h =>
         upper_concat G hf ht.le F K ⟨hC i h.1, h.2⟩)) (measure_ne_top μ _)

end MathlibExt.Probability.PercolationLocality
