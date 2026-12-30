/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.OpenCoverRealization

/-! # Tests of the weights and the quotient topology of a cover realization -/

open Topology CoverRealization Set Function Convexity Filter
open scoped unitInterval
noncomputable section
namespace CoverRealizationTest

-- The second chart stops at zero. Its positive weights may tend to zero without defining
-- a continuous section in the quotient topology, even for this finite open cover.
private def U (i : Bool) : Set I := if i then Ioi 0 else univ
private def w (x : I) : StdSimplex ℝ Bool := .duple false true
  (unitInterval.nonneg (unitInterval.symm x)) (unitInterval.nonneg x) (by simp)
private theorem w_true (x : I) : (w x).weights true = x.val := by simp [w]
private theorem w_false (x : I) : (w x).weights false = 1 - x.val := by
  simp [w, unitInterval.coe_symm_eq]
private def bad (x : I) : CoverRealization U :=
  ⟨x, w x, fun i hi ↦ by
    cases i
    · exact mem_univ _
    · change 0 < x; apply lt_of_le_of_ne bot_le; intro eq
      apply hi; rw [w_true, ← eq]; rfl⟩

private def window : Set (CoverRealization U) :=
  {z | z.base = 0 ∨ z.coords.weights true < z.base.val}
private theorem open_window : IsOpen window := by
  apply (CoverRealization.isOpen_iff U _).mpr; intro k
  by_cases ht : true ∈ k
  · have eq : piece U k ⁻¹' window =
        {z : Piece U k | (piece U k z).coords.weights true < z.1.val.val} := by
      ext z; change (_ ∨ _) ↔ _; rw [piece_base]
      have hp : 0 < z.1.val := z.1.2 true ht; simp [ne_of_gt hp]
    rw [eq]; exact isOpen_lt ((StdSimplex.continuous_weights_apply ℝ true).comp
      ((continuous_coords U).comp (continuous_piece U k)))
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  · suffices eq : piece U k ⁻¹' window = univ by rw [eq]; exact isOpen_univ
    apply eq_univ_of_forall; intro z
    change (piece U k z).base = 0 ∨ (piece U k z).coords.weights true < (piece U k z).base.val
    rw [piece_base, piece_coords, StdSimplex.weights_map,
      Finsupp.mapDomain_of_notMem_range _ _ (by simpa using ht)]
    exact eq_or_lt_of_le z.1.val.2.1 |>.imp (fun e ↦ Subtype.ext e.symm) id

example : (∀ x, (bad x).base = x) ∧ (∀ i, Continuous (fun x ↦ (bad x).coords.weights i)) ∧
    ¬ Continuous bad := by
  refine ⟨fun _ ↦ rfl, ?_, ?_⟩
  · intro i; cases i
    · simp only [bad, w_false]; fun_prop
    · simpa only [bad, w_true] using (continuous_subtype_val (p := fun x : ℝ ↦ x ∈ I))
  · intro h; have eq : bad ⁻¹' window = {0} := by ext t; simp [window, bad, w_true]
    have ho : IsOpen ({0} : Set I) := eq ▸ open_window.preimage h
    have cl : (0 : I) ∈ closure (Ioi (0 : I)) := by
      rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact (show (0 : I) ≤ 0 from le_rfl)
    obtain ⟨t, ht, hp⟩ := mem_closure_iff_nhds.mp cl _ (ho.mem_nhds (mem_singleton _))
    exact (show (0 : I) < t from hp).ne' ht

-- A genuinely nonvertex partition on two copies of the base: check the halfway weight
-- from a pure false vertex over 1/4, the fixed section, and the unchanged base coordinate.
private abbrev allU (_ : Bool) : Set I := univ
private def partition : PartitionOfUnity Bool I where
  toFun i := if i then ⟨Subtype.val, continuous_subtype_val⟩
    else ⟨fun t ↦ 1 - t.val, continuous_const.sub continuous_subtype_val⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := by cases i <;> simp [x.2.1, x.2.2]
  sum_eq_one' x _ := by simp [finsum_eq_sum_of_fintype]
  sum_le_one' x := by simp [finsum_eq_sum_of_fintype]
private theorem subord : partition.IsSubordinate allU := fun _ ↦ subset_univ _
private def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private def vertex : CoverRealization allU := ⟨quarter, .single false, fun _ _ ↦ mem_univ _⟩
private abbrev D := deformation allU partition subord (fun _ ↦ isOpen_univ)

example : (D (half, vertex)).coords.weights true = 1 / 8 ∧
    proj allU (D (half, vertex)) = quarter := by
  constructor
  · rw [deformation_weights allU partition subord (fun _ ↦ isOpen_univ)]
    have h : partition true vertex.base = (1 / 4 : ℝ) := rfl
    rw [h]; norm_num [vertex, half, StdSimplex.single]
  · exact deformation_base ..

example (t x : I) : D (t, sectionMap allU partition subord (fun _ ↦ isOpen_univ) x) =
    sectionMap allU partition subord (fun _ ↦ isOpen_univ) x :=
  D.prop' t _ (mem_range_self x)

end CoverRealizationTest
