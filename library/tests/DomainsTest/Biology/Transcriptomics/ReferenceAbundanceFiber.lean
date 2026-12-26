/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Transcriptomics.ReferenceAbundanceFiber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Fixed reference paths at a two-choice switch

Four distinct paths choose one of two incoming junctions, cross a shared arc, and choose one of
two outgoing junctions. Equal singleton-junction totals need not give equal fragment laws for
normalized conditional emissions supported on precisely the same compatible transcripts. The
first checks use transcript sampling probabilities. The effective-length checks instead start
from relative molecule counts, weight transcript selection by length, and normalize each
conditional distribution by the same positive length.
-/

namespace DomainsTest.Biology.Transcriptomics.ReferenceAbundanceFiber

open Domains.Biology.Transcriptomics.ReferenceAbundanceFiber
open MathlibExt.Combinatorics.Graph.ArcNetwork Convexity Matrix Set

private def leftArc (j : Fin 4) : Fin 6 := if j < 2 then 0 else 1

private def rightArc (j : Fin 4) : Fin 6 := if j = 0 ∨ j = 2 then 3 else 4

private def tail (e : Fin 6) : Fin 4 := if e < 2 ∨ e = 5 then 0 else if e = 2 then 1 else 2

private def head (e : Fin 6) : Fin 4 := if e < 2 then 1 else if e = 2 then 2 else 3

private def route (j : Fin 4) : List (Fin 6) := [leftArc j, 2, rightArc j]

private def panel : Panel (Fin 4) (Fin 6) (Fin 4) (Fin 6) where
  tail := tail
  head := head
  start := 0
  finish := 3
  endpoints_ne := by decide
  source := by decide
  sink := by decide
  forward := ⟨Fin.val, by decide⟩
  path := route
  valid j := by
    fin_cases j <;> simp [IsArcWalk, route, leftArc, rightArc, tail, head, List.isChain_cons_cons]
  distinct := by decide +kernel
  pattern i := [i]
  phasing i := ⟨by simp, tail i, head i, by simp [IsArcWalk]⟩

private theorem incidence_entry (i : Fin 6) (j : Fin 4) : incidence panel i j =
    if i = leftArc j ∨ i = 2 ∨ i = rightArc j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def diag : StdSimplex ℝ (Fin 4) :=
  .duple 0 3 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def offDiag : StdSimplex ℝ (Fin 4) :=
  .duple 1 2 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private theorem equal_totals :
    incidence panel *ᵥ diag.weights = incidence panel *ᵥ offDiag.weights := by
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, incidence_entry, diag, offDiag,
      StdSimplex.weights_duple, Finsupp.single_apply, leftArc, rightArc]

private def leftRead (j : Fin 4) : Fin 4 := if j < 2 then 0 else 1

private def rightRead (j : Fin 4) : Fin 4 := if j = 0 ∨ j = 2 then 2 else 3

private def junction (z : Fin 4) : Fin 6 := ![0, 1, 3, 4] z

private noncomputable def leftChance (biased : Bool) (j : Fin 4) : ℝ :=
  if biased then if j = 0 ∨ j = 3 then 3 / 4 else 1 / 4 else 1 / 2

private noncomputable def emission (biased : Bool) (j : Fin 4) : PMF (Fin 4) :=
  let p := leftChance biased j
  let w : StdSimplex ℝ (Fin 4) := .duple (leftRead j) (rightRead j) (s := p) (t := 1 - p)
    (by dsimp [p, leftChance]; split_ifs <;> norm_num)
    (by dsimp [p, leftChance]; split_ifs <;> norm_num) (by ring)
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (w.weights z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ w.weights_nonneg z), w.total_of_fintype]
    exact ENNReal.ofReal_one)

private theorem emission_mass (b : Bool) (j z : Fin 4) : (emission b j z).toReal =
    (if leftRead j = z then leftChance b j else 0) +
      (if rightRead j = z then 1 - leftChance b j else 0) := by
  unfold emission
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (StdSimplex.weights_nonneg _)]
  by_cases hz : rightRead j = z <;>
    simp [StdSimplex.weights_duple, Finsupp.single_apply, hz, eq_comm]

-- Both normalized kernels have exactly the same support on each of the four actual paths.
private theorem compatible (b : Bool) (j z : Fin 4) :
    0 < (emission b j z).toReal ↔ (panel.pattern (junction z)).IsInfix (panel.path j) := by
  change 0 < (emission b j z).toReal ↔ [junction z].IsInfix (route j)
  rw [emission_mass]
  cases b <;> fin_cases j <;> fin_cases z <;>
    norm_num [leftRead, rightRead, leftChance, junction, route, leftArc, rightArc] <;> decide

private theorem shared_factors : FactorsThrough (emission false) panel := by
  let φ : Matrix (Fin 4) (Fin 6) ℝ := fun z i ↦ if i = junction z then 1 / 2 else 0
  refine ⟨φ, ?_, ?_⟩
  · intro z i
    dsimp [φ]
    split_ifs <;> norm_num
  · ext z j
    rw [emission_mass, Matrix.mul_apply, Finset.sum_eq_single (junction z)]
    · fin_cases z <;> fin_cases j <;>
        norm_num [φ, incidence_entry, junction, leftRead, rightRead, leftChance, leftArc, rightArc]
    · intro i _ hi
      simp [φ, hi]
    · simp

private theorem biased_masses :
    ((fragmentLaw (emission true) diag) 0).toReal = 3 / 8 ∧
      ((fragmentLaw (emission true) offDiag) 0).toReal = 1 / 8 := by
  constructor <;>
    norm_num [fragmentLaw_mass, Matrix.mulVec, dotProduct, Fin.sum_univ_four, emission_mass,
      diag, offDiag, Finsupp.single_apply, leftRead, rightRead, leftChance]

-- A normalized same-support kernel breaks the putative unrestricted fiber statement.
example : fragmentLaw (emission true) diag ≠ fragmentLaw (emission true) offDiag := by
  intro heq
  have h := congrArg (fun p : PMF (Fin 4) ↦ (p 0).toReal) heq
  change ((fragmentLaw _ diag) 0).toReal = ((fragmentLaw _ offDiag) 0).toReal at h
  rw [biased_masses.1, biased_masses.2] at h
  norm_num at h

-- The shared kernel really factors, and the positive theorem equates its whole laws.
example : fragmentLaw (emission false) diag = fragmentLaw (emission false) offDiag :=
  fragmentLaw_eq_of_totals_eq panel shared_factors equal_totals

-- The unused single-arc row contributes zero for *every* abundance, not just these examples.
example (w : Fin 4 → ℝ) : (incidence panel *ᵥ w) 5 = 0 := by
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, incidence_entry, leftArc, rightArc]

-- Whole-path phasing distinguishes the two abundance mixtures that have the same
-- single-junction totals.
private def phased : Panel (Fin 4) (Fin 6) (Fin 4) (Fin 4) :=
  { panel with pattern := route, phasing := fun i ↦ ⟨by simp [route], 0, 3, panel.valid i⟩ }

private theorem whole_entry (i j : Fin 4) : incidence phased i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem whole_totals (w : Fin 4 → ℝ) : incidence phased *ᵥ w = w := by
  funext i
  simp [Matrix.mulVec, dotProduct, whole_entry, ite_mul]

-- A subsequence that skips the shared arc is not a contiguous phasing occurrence.
example : ¬ ([0, 3] : List (Fin 6)).IsInfix (panel.path 0) := by decide

-- Full-path incidence permits even an informative kernel reporting the exact transcript.
-- With no reads all weights are globally optimal, including weights outside the anchor's fiber.
example : FactorsThrough (PMF.pure : Fin 4 → PMF (Fin 4)) phased ∧
    (∀ w, IsMaxOn (likelihood (PMF.pure : Fin 4 → PMF (Fin 4)) []) univ w) ∧
    (offDiag.weights : Fin 4 → ℝ) ∉ fiber phased diag := by
  have hA : incidence phased = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp [whole_entry, Matrix.one_apply]
  let mat : Matrix (Fin 4) (Fin 4) ℝ := fun z j ↦ (PMF.pure j z).toReal
  refine ⟨⟨mat, fun _ _ ↦ ENNReal.toReal_nonneg, ?_⟩, ?_, ?_⟩
  · change mat = mat * incidence phased
    rw [hA, Matrix.mul_one]
  · exact fun _ ↦ isMaxOn_iff.mpr fun _ _ ↦ le_rfl
  intro h
  have ht : incidence phased *ᵥ offDiag.weights = incidence phased *ᵥ diag.weights := h.2
  rw [whole_totals, whole_totals] at ht
  have h0 := congrFun ht 0
  norm_num [diag, offDiag, Finsupp.single_apply] at h0

example : likelihood (emission true) [0, 0] diag = (3 / 8 : ℝ) ^ 2 := by
  simp [likelihood, biased_masses.1, pow_two]

-- Full-path incidence makes every coordinate range degenerate.
example : (fun w ↦ w 0) '' fiber phased diag = Icc (1 / 2 : ℝ) (1 / 2) := by
  have h0 : diag.weights 0 = 1 / 2 := by norm_num [diag, Finsupp.single_apply]
  rw [Icc_self]
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    have ht : incidence phased *ᵥ w = incidence phased *ᵥ diag.weights := hw.2
    rw [whole_totals, whole_totals] at ht
    exact (congrFun ht 0).trans h0
  · rintro rfl
    exact ⟨_, weights_mem_fiber phased diag, h0⟩

-- With singleton-junction rows the same coordinate instead fills [0, 1/2].
example : (fun w ↦ w 0) '' fiber panel diag = Icc 0 (1 / 2 : ℝ) := by
  let S := (fun w : Fin 4 → ℝ ↦ w 0) '' fiber panel diag
  have h₀ : (0 : ℝ) ∈ S := ⟨_, ⟨⟨offDiag, rfl⟩, equal_totals.symm⟩, by
    norm_num [offDiag, Finsupp.single_apply]⟩
  have h₁ : (1 / 2 : ℝ) ∈ S := ⟨_, weights_mem_fiber panel diag, by
    norm_num [diag, Finsupp.single_apply]⟩
  refine subset_antisymm ?_ (((convex_fiber panel diag).linear_image
    (LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)).ordConnected.out h₀ h₁)
  rintro _ ⟨_, ⟨⟨w, rfl⟩, ht⟩, rfl⟩
  have h := congrFun (show incidence panel *ᵥ w.weights = incidence panel *ᵥ diag.weights from ht) 0
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, incidence_entry, diag,
    Finsupp.single_apply, leftArc, rightArc] at h
  exact ⟨w.weights_nonneg 0, h ▸ le_add_of_nonneg_right (w.weights_nonneg 1)⟩

open scoped NNReal

-- Four read outcomes on the four branch junctions, with per-copy affinities 1, 1, 1, 3.
private def coefficients : Matrix (Fin 4) (Fin 6) ℝ≥0 := fun z i ↦
  if i = junction z then (if z = 3 then 3 else 1) else 0

private def intensities : Matrix (Fin 4) (Fin 4) ℝ :=
  coefficients.map (fun x ↦ (x : ℝ)) * incidence panel

private theorem intensities_entry (z j : Fin 4) : intensities z j =
    (if z = 3 then (3 : ℝ) else 1) * incidence panel (junction z) j := by
  rw [intensities, Matrix.mul_apply, Finset.sum_eq_single (junction z)]
  · fin_cases z <;> simp [Matrix.map_apply, coefficients]
  · intro i _ hi
    simp [coefficients, Matrix.map_apply, hi]
  · simp

private theorem four_lengths (j : Fin 4) :
    ∑ z, intensities z j = if j = 1 ∨ j = 3 then 4 else 2 := by
  fin_cases j <;>
    norm_num [Fin.sum_univ_four, intensities_entry, incidence_entry, junction, leftArc, rightArc]

private noncomputable def switchAffinity : Affinity (Fin 4) (Fin 4) where
  mass := intensities
  nonneg z j := by
    rw [intensities_entry, incidence_entry]
    split_ifs <;> norm_num
  column_pos j := by rw [four_lengths]; split_ifs <;> norm_num

private theorem switch_length (j : Fin 4) :
    switchAffinity.length j = if j = 1 ∨ j = 3 then 4 else 2 := four_lengths j

private theorem mean_lengths : switchAffinity.totalMass diag = 3 ∧
    switchAffinity.totalMass offDiag = 3 := by
  constructor <;> norm_num [Affinity.totalMass, Fin.sum_univ_four, switch_length, diag, offDiag,
    Finsupp.single_apply]

-- With unequal effective lengths, equal junction totals in copy units do not imply equal
-- junction totals in transcript-selection probability units.
example : (incidence panel *ᵥ (switchAffinity.selection diag).weights) 0 = 1 / 3 ∧
    (incidence panel *ᵥ (switchAffinity.selection offDiag).weights) 0 = 2 / 3 := by
  constructor <;> simp only [mulVec, dotProduct, Fin.sum_univ_four, Affinity.selection_apply,
    mean_lengths.1, mean_lengths.2] <;>
    norm_num [incidence_entry, switch_length, diag, offDiag, Finsupp.single_apply,
      leftArc, rightArc]

private theorem copy_laws_equal : switchAffinity.copyLaw diag = switchAffinity.copyLaw offDiag :=
  switchAffinity.copyLaw_eq_of_totals_eq panel (φ := coefficients) rfl equal_totals

-- The whole PMF in copy units is (1/6, 1/6, 1/6, 1/2), including under unequal lengths.
private theorem copy_masses (z : Fin 4) :
    (switchAffinity.copyLaw diag z).toReal = if z = 3 then 1 / 2 else 1 / 6 := by
  rw [Affinity.copyLaw_mass, mean_lengths.1]
  change (intensities *ᵥ diag.weights) z / 3 = _
  fin_cases z <;>
    norm_num [mulVec, dotProduct, Fin.sum_univ_four, intensities_entry, incidence_entry, junction,
      leftArc, rightArc, diag, Finsupp.single_apply]

-- Mistaking the same copy fractions for sampling probabilities changes even a single read.
private theorem unweighted_masses :
    ((fragmentLaw switchAffinity.conditional diag) 0).toReal = 1 / 4 ∧
    ((fragmentLaw switchAffinity.conditional offDiag) 0).toReal = 1 / 8 := by
  constructor <;>
    simp only [fragmentLaw_mass, mulVec, dotProduct, Fin.sum_univ_four, Affinity.conditional_apply,
      switch_length] <;>
    norm_num [switchAffinity, intensities_entry, incidence_entry, junction, leftArc, rightArc,
      diag, offDiag, Finsupp.single_apply]

example : ¬ FactorsThrough switchAffinity.conditional panel := by
  intro h
  have he := fragmentLaw_eq_of_totals_eq panel h equal_totals
  have h0 := congrArg (fun p : PMF (Fin 4) ↦ (p 0).toReal) he
  change ((fragmentLaw _ diag) 0).toReal = ((fragmentLaw _ offDiag) 0).toReal at h0
  rw [unweighted_masses.1, unweighted_masses.2] at h0
  norm_num at h0

example : switchAffinity.copyLikelihood [0, 0] offDiag = (1 / 36 : ℝ) := by
  change (([0, 0] : List (Fin 4)).map fun z ↦ (switchAffinity.copyLaw offDiag z).toReal).prod = _
  rw [← copy_laws_equal]
  norm_num [copy_masses]

-- Normalized probabilities themselves furnish the unit-length specialization.
example :
    (Affinity.ofConditional (emission true)).copyLaw diag = fragmentLaw (emission true) diag :=
  Affinity.copyLaw_ofConditional _ _

-- Unequal lengths do not preclude normalized factorization for every observation panel:
-- whole-path incidence here is the identity, and thus factors every conditional kernel.
example : FactorsThrough switchAffinity.conditional phased := by
  have hA : incidence phased = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp [whole_entry, Matrix.one_apply]
  let B : Matrix (Fin 4) (Fin 4) ℝ := fun z j ↦ (switchAffinity.conditional j z).toReal
  refine ⟨B, fun _ _ ↦ ENNReal.toReal_nonneg, ?_⟩
  change B = B * incidence phased
  rw [hA, Matrix.mul_one]

-- The empty iid objective still permits zero-copy coordinates and all copy-simplex maximizers.
example : IsMaxOn (switchAffinity.copyLikelihood []) univ offDiag :=
  switchAffinity.copyOptimal_on_fiber panel (φ := coefficients) rfl [] (τ := diag)
    (isMaxOn_iff.mpr fun _ _ ↦ le_rfl) ⟨⟨offDiag, rfl⟩, equal_totals.symm⟩

namespace VariableCopyTotal

-- The two measured junctions occupy one, two, and one positions in the three references.
private def route3 (j : Fin 3) : List (Fin 5) := ![[0, 4], [0, 1, 2], [3, 2]] j

private def panel3 : Panel (Fin 4) (Fin 5) (Fin 3) (Fin 2) where
  tail := ![0, 1, 2, 0, 1]
  head := ![1, 2, 3, 2, 3]
  start := 0
  finish := 3
  endpoints_ne := by decide
  source := by decide
  sink := by decide
  forward := ⟨Fin.val, by decide⟩
  path := route3
  valid j := by fin_cases j <;> simp [route3, IsArcWalk, List.isChain_cons_cons]
  distinct := by decide +kernel
  pattern i := [if i = 0 then 0 else 2]
  phasing i := by
    fin_cases i
    · exact ⟨by decide, 0, 1, by simp [IsArcWalk]⟩
    · exact ⟨by decide, 2, 3, by simp [IsArcWalk]⟩

private theorem entry3 (i : Fin 2) (j : Fin 3) : incidence panel3 i j =
    if (i = 0 ∧ j ≠ 2) ∨ (i = 1 ∧ j ≠ 0) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem totals3 (w : Fin 3 → ℝ) : incidence panel3 *ᵥ w = ![w 0 + w 1, w 1 + w 2] := by
  funext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, entry3]

private noncomputable def u : Affinity (Fin 2) (Fin 3) where
  mass := incidence panel3
  nonneg i j := by unfold incidence; split_ifs <;> norm_num
  column_pos j := by
    fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [entry3]

private theorem factored : u.mass = (1 : Matrix (Fin 2) (Fin 2) ℝ≥0).map (fun x ↦ (x : ℝ)) *
    incidence panel3 := by
  have hm : (1 : Matrix (Fin 2) (Fin 2) ℝ≥0).map (fun x ↦ (x : ℝ)) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, h]
  rw [hm, Matrix.one_mul]
  rfl

private noncomputable def outer : StdSimplex ℝ (Fin 3) :=
  .duple 0 2 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def middle : StdSimplex ℝ (Fin 3) := .single 1

private theorem scaled : incidence panel3 *ᵥ middle.weights = (2 : ℝ) •
    (incidence panel3 *ᵥ outer.weights) := by
  rw [totals3, totals3]
  funext i
  fin_cases i <;> norm_num [middle, outer, Finsupp.single_apply]

private theorem on_ray : (middle.weights : Fin 3 → ℝ) ∈ proportionalFiber panel3 outer :=
  (u.mem_proportionalFiber_iff panel3 factored middle outer).2 ⟨2, by norm_num, scaled⟩

-- The law agrees even though one phasing profile is twice the other in molecule-fraction units.
example : u.copyLaw middle = u.copyLaw outer :=
  u.copyLaw_eq_of_proportional panel3 factored (by norm_num : (0 : ℝ) < 2) scaled

-- At raw total 1/2 the middle-only copies satisfy exactly the same constraints as the outer
-- mixture at raw total 1. But the normalized middle-only fraction is outside the equality fiber.
example : incidence panel3 *ᵥ ((1 / 2 : ℝ) • (middle.weights : Fin 3 → ℝ)) =
      incidence panel3 *ᵥ ((1 : ℝ) • (outer.weights : Fin 3 → ℝ)) ∧
    (middle.weights : Fin 3 → ℝ) ∉ fiber panel3 outer := by
  constructor
  · apply (raw_totals_eq_iff panel3 middle outer (by norm_num : (0 : ℝ) < 1 / 2)).2
    convert scaled using 1
    norm_num
  · intro h
    have he : incidence panel3 *ᵥ middle.weights = incidence panel3 *ᵥ outer.weights := h.2
    rw [totals3, totals3] at he
    have h0 := congrFun he 0
    norm_num [middle, outer, Finsupp.single_apply] at h0

-- The effective lengths of the three *actual* references are 1, 2, 1; either mixture gives
-- fragment probability 1/2 at both phasing rows.
example : (∀ j, u.length j = (![1, 2, 1] : Fin 3 → ℝ) j) ∧
    ∀ z, (u.copyLaw middle z).toReal = 1 / 2 := by
  constructor
  · intro j
    change ∑ z, incidence panel3 z j = _
    rw [Fin.sum_univ_two]
    fin_cases j <;> norm_num [entry3]
  · intro z
    rw [Affinity.copyLaw_mass, Affinity.totalMass_eq_sum]
    change (incidence panel3 *ᵥ middle.weights) z / ∑ q, (incidence panel3 *ᵥ middle.weights) q = _
    rw [totals3, Fin.sum_univ_two]
    fin_cases z <;> norm_num [middle, Finsupp.single_apply]

-- Exact totals on the unit simplex force the middle reference to have zero copy fraction.
example : (fun x ↦ x 1) '' fiber panel3 outer = Icc (0 : ℝ) 0 := by
  rw [Icc_self]
  apply subset_antisymm
  · rintro _ ⟨_, ⟨⟨w, rfl⟩, he⟩, rfl⟩
    have ht : incidence panel3 *ᵥ w.weights = incidence panel3 *ᵥ outer.weights := he
    rw [totals3, totals3] at ht
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    have hs := w.total_of_fintype
    rw [Fin.sum_univ_three] at hs
    norm_num [outer, Finsupp.single_apply] at h0 h1
    change w.weights 1 = 0
    linarith
  · rintro x rfl
    exact ⟨_, weights_mem_fiber panel3 outer, by norm_num [outer, Finsupp.single_apply]⟩

-- Allowing the raw total molecule count to vary gives the entire unit interval instead.
example : (fun x ↦ x 1) '' proportionalFiber panel3 outer = Icc (0 : ℝ) 1 := by
  have hz : (0 : ℝ) ∈ (fun x ↦ x 1) '' proportionalFiber panel3 outer :=
    ⟨_, fiber_subset_proportionalFiber _ _ (weights_mem_fiber _ _), by
      norm_num [outer, Finsupp.single_apply]⟩
  have ho : (1 : ℝ) ∈ (fun x ↦ x 1) '' proportionalFiber panel3 outer :=
    ⟨_, on_ray, by norm_num [middle, Finsupp.single_apply]⟩
  refine subset_antisymm ?_ (((convex_proportionalFiber panel3 outer).linear_image
    (LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)).ordConnected.out hz ho)
  rintro _ ⟨_, ⟨⟨w, rfl⟩, _⟩, rfl⟩
  exact ⟨w.weights_nonneg 1, w.weights_apply_le_one 1⟩

end VariableCopyTotal

end DomainsTest.Biology.Transcriptomics.ReferenceAbundanceFiber
