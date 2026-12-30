/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.StatisticalMechanics.RandomCluster.EdgePartitionFunction

/-!
# Wired density collapse on genuine box edges

The collapse condition ranges over the fixed box's edges, not over all coordinates of a
configuration. In dimension zero there are no edges, but there is still a loop coordinate.
-/

open Filter Topology StatMech.FK

example (d N : ℕ) : wpd_AvgWiredDensityCollapse (d := d) N ↔
    ∀ e ∈ (boxGraph d N).edgeFinset, ∀ t : ℝ,
      Tendsto (fun n => wpd_avgWiredDensity (boxGraph d n) (boxBoundary d n) 2 t) atTop
        (𝓝 (wiredEdgeDensity d 2 (edgeIncl d N e) (fsc_logistic t))) :=
  Iff.rfl

-- In positive dimension the existing growing-box limit supplies the condition at every radius.
example (d N : ℕ) (hd : 1 ≤ d) : wpd_AvgWiredDensityCollapse (d := d) N :=
  ecz_genuineWiredCollapse_n1 hd N fun _ hn => ecz_box_edge_pos d hd hn

-- In dimension zero there are no edges. The average is zero, whereas the loop has density 1/2.
example (N : ℕ) : wpd_AvgWiredDensityCollapse (d := 0) N ∧
    ¬ ∀ (e : Sym2 (boxVerts 0 N)) (t : ℝ),
      Tendsto (fun n => wpd_avgWiredDensity (boxGraph 0 n) (boxBoundary 0 n) 2 t) atTop
        (𝓝 (wiredEdgeDensity 0 2 (edgeIncl 0 N e) (fsc_logistic t))) := by
  have hempty (n : ℕ) : (boxGraph 0 n).edgeFinset = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact he.ne (Subtype.ext (funext fun i => i.elim0))
  constructor
  · intro e he
    simp [hempty] at he
  · intro h
    let z : boxVerts 0 N := ⟨0, ocs_zero_mem_box 0 N⟩
    have hloop := fpe2_wired_density_nonEdge N s(z, z) (by simp [hempty])
      (fsc_logistic_pos 0) (fsc_logistic_lt_one 0)
    have hlim := h s(z, z) 0
    rw [hloop] at hlim
    simp only [wpd_avgWiredDensity, hempty, Finset.card_empty, Nat.cast_zero, div_zero,
      zero_mul] at hlim
    have : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at this

-- This really is a limit on a nonempty edge set in dimension one.
example (t : ℝ) :
    Tendsto (fun n => wpd_avgWiredDensity (boxGraph 1 n) (boxBoundary 1 n) 2 t) atTop
      (𝓝 (wiredEdgeDensity 1 2 (edgeIncl 1 1 (ocs_unitEdge 1 1 le_rfl (0, true)))
        (fsc_logistic t))) := by
  have h : wpd_AvgWiredDensityCollapse (d := 1) 1 :=
    ecz_genuineWiredCollapse_n1 le_rfl 1 fun _ hn => ecz_box_edge_pos 1 le_rfl hn
  exact fpe2_genuineWiredCollapse_of_all 1 h _ (ocs_unitEdge1_mem_edgeFinset 1 (0, true)) t
