/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.TriangleProjection

/-! # Tests for triangle projections and closed variable-height families -/

open Topology Convexity TriangleProjection Set Filter
open scoped unitInterval
noncomputable section
namespace TriangleProjectionTest

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
private abbrev vertex := (StdSimplex.single 2 : StdSimplex ℝ (Fin 3))

private theorem quarterHeight : height half quarter = half := by
  apply le_antisymm
  · have h := ((le_height_iff half quarter _).mp le_rfl).1
    change 1 / 2 * _ ≤ 1 / 4 at h; change _ ≤ (1 / 2 : ℝ); linarith
  · apply (le_height_iff ..).mpr; norm_num [half, quarter]

-- The apex lies above the midpoint. Move the base from 1/2 through 1/4 and back;
-- the lifted third weight must be 1/2 in the exhibited lift, and the apex is restored.
example : ∃ L : C(I, StdSimplex ℝ (Fin 3)), L 0 = vertex ∧
    project half (L half) = quarter ∧ (L half).weights 2 = 1 / 2 ∧ L 1 = vertex := by
  let f : C(I, I) := ⟨fun t ↦ ⟨max (t.val / 2) ((1 - t.val) / 2),
      le_max_of_le_left (div_nonneg t.2.1 (by norm_num)),
      max_le (by linarith [t.2.2]) (by linarith [t.2.1])⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  have f0 : f 0 = half := Subtype.ext (by norm_num [f, half])
  have fh : f half = quarter := Subtype.ext (by norm_num [f, half, quarter])
  have f1 : f 1 = half := Subtype.ext (by norm_num [f, half])
  let g := ContinuousMap.const Unit vertex
  have pv : project half vertex = half := by apply Subtype.ext; simp [project, vertex]
  obtain ⟨L, hL, pL, back, vert⟩ :=
    exists_regularLift half g (f.comp .fst) (fun _ ↦ pv.trans f0.symm)
  refine ⟨L.comp ((ContinuousMap.id I).prodMk (.const I ())), hL _,
    (pL (half, ())).trans fh, ?_, back (1, ()) (f1.trans f0.symm)⟩
  change (L (half, ())).weights 2 = _
  rw [vert]; change min (vertex.weights 2) ((height half (f half)).val) = _
  rw [fh, quarterHeight]; norm_num [vertex, half]

-- Sending the third vertex to the left endpoint does not collapse that fiber;
-- it collapses the right endpoint instead, where even a singleton chart cannot exist.
example : height 0 0 = 1 ∧ height 0 1 = 0 ∧
    ∀ e : Bundle.Trivialization PUnit (project 0), (1 : I) ∉ e.baseSet := by
  have h0 : height 0 0 = 1 := le_antisymm le_top ((le_height_iff ..).mpr (by norm_num))
  have h1 : height 0 1 = 0 := by
    have h := ((le_height_iff 0 1 _).mp le_rfl).2
    apply Subtype.ext; change _ = (0 : ℝ); change (1 - (0:ℝ)) * _ ≤ 1 - 1 at h
    exact le_antisymm (by linarith) (height 0 1).2.1
  exact ⟨h0, h1, not_mem_baseSet h1⟩

-- A single tall exceptional fiber gives a closed subset of the square, but its
-- projection cannot lift all disk homotopies. This detects the converse direction.
private def spike (t : I) : I := if t = 0 then 1 else 0

example : ¬ (IntervalFamily.proj spike).IsSerreFibration := by
  have eq : {p : I × I | p.2 ≤ spike p.1} =
      (Prod.fst ⁻¹' ({0} : Set I)) ∪ (Prod.snd ⁻¹' ({0} : Set I)) := by
    ext ⟨b, v⟩; change (v ≤ spike b) ↔ b = 0 ∨ v = 0
    by_cases hb : b = 0 <;> simp [spike, hb, show v ≤ 1 from le_top]
  have hc := eq ▸ ((isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_snd))
  intro h; have cont := (IntervalFamily.isSerreFibration_iff hc).mp h
  have ho : IsOpen (spike ⁻¹' Ioi 0) := isOpen_Ioi.preimage cont
  have nb := ho.mem_nhds (x := 0) (by simp [spike])
  have cl : (0 : I) ∈ closure (Ioi (0 : I)) := by rw [closure_Ioi' ⟨1, zero_lt_one⟩]; exact le_rfl
  obtain ⟨t, ht, pos⟩ := mem_closure_iff_nhds.mp cl _ nb
  change (0 : I) < t at pos
  change (0 : I) < spike t at ht; simp [spike, ne_of_gt pos] at ht

end TriangleProjectionTest
