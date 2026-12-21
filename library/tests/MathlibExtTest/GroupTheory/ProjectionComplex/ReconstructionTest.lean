/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProjectionComplex.Reconstruction

/-!
# Clients of projection-distance reconstruction
-/

-- The named checks stay private so the test module does not add library declarations.
set_option linter.privateModule false

open ProjectionComplex SimpleGraph
open scoped ENNReal NNReal

private def zeroProjection (_ _ _ : Fin 2) : ℝ≥0∞ := 0

private theorem zeroProjection_axioms : ProjectionAxioms zeroProjection 0 where
  diagonal := by intros; exact le_rfl
  behrstock := by intros; exact le_rfl
  finite := fun _ _ => Set.toFinite _
  symmetry := by intros; rfl
  triangle := by intros; exact zero_le

private theorem zeroProjection_reconstructs :
    ∃ d : Fin 2 → Fin 2 → Fin 2 → ℝ≥0∞,
      StrongProjectionAxioms d 0 ∧
      (projectionGraph d 0).Adj 0 1 ∧
      (projectionGraph d 0).IsQuasiTree := by
  obtain ⟨d, hd, hclose, _, hqt, _⟩ :=
    exists_strongProjectionDistances_of_projectionAxioms.{0, 0, 0} (fun _ : Fin 2 => ℝ)
      0 zeroProjection (by simpa using zeroProjection_axioms)
  have hEmpty : largeProjections d 0 (0 : Fin 2) 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hy0, hy1, hlarge⟩ := mem_largeProjections.mp hy
    have hle : d y 0 1 ≤ 0 := by
      simpa [zeroProjection] using (hclose y 0 1 hy0.symm hy1.symm).2
    exact (not_lt_of_ge hle) hlarge
  refine ⟨d, by simpa using hd,
    (SimpleGraph.fromRel_adj _ 0 1).mpr ⟨by decide, Or.inl hEmpty⟩, ?_⟩
  simpa using hqt 0 (by simp)

private theorem zeroProjection_vertexMetric :
    ∃ (d : Fin 2 → Fin 2 → Fin 2 → ℝ≥0∞) (hQ : (projectionGraph d 0).Preconnected),
      @Dist.dist (Fin 2) ((projectionGraph d 0).graphPseudoMetric hQ).toDist 0 1 = 1 ∧
      ∃ (V : Type) (T : SimpleGraph V) (hT : T.Preconnected), T.IsAcyclic ∧
        @Metric.QuasiIsometric (Fin 2) V ((projectionGraph d 0).graphPseudoMetric hQ)
          (T.graphPseudoMetric hT) := by
  obtain ⟨d, _, hadj, hqt⟩ := zeroProjection_reconstructs
  obtain ⟨hQ, V, T, hT, hac, hqi⟩ := (isQuasiTree_iff_quasiIsometric _).mp hqt
  refine ⟨d, hQ, ?_, V, T, hT, hac, hqi⟩
  rw [graphPseudoMetric_dist, dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]

private abbrev unitAction : MulAction PUnit.{1} (Fin 2) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

set_option linter.style.haveILetI false in
private theorem zeroProjection_acylindrical :
    ∃ d : Fin 2 → Fin 2 → Fin 2 → ℝ≥0∞,
      @IsAcylindrical (Fin 2) PUnit.{1} _ unitAction (projectionGraph d 0) := by
  letI := unitAction
  let A : IsometricFamilyAction (fun _ : Fin 2 => ℝ) PUnit.{1} :=
    { fiber := fun _ _ => IsometryEquiv.refl ℝ
      one_fiber := fun _ _ => rfl
      mul_fiber := fun _ _ _ _ => rfl }
  let π : Fin 2 → Fin 2 → Set ℝ := fun _ _ => ∅
  obtain ⟨d, _, _, _, _, hrealize⟩ :=
    exists_strongProjectionDistances_of_projectionAxioms.{0, 0, 0} (fun _ : Fin 2 => ℝ)
      0 zeroProjection (by simpa using zeroProjection_axioms)
  obtain ⟨π', _, _, hAction⟩ := hrealize π (by simp [π, zeroProjection])
  obtain ⟨heq, hGeometry⟩ := hAction PUnit.{1} A (by simp [π])
  have hActionOnGraph := hGeometry 0 (by simp)
  have hAcyl : IsAcylindrical PUnit.{1} (projectionGraph d 0) := by
    apply hActionOnGraph.2 0 1
    intros
    exact Set.encard_le_one_iff.mpr fun a b _ _ => Subsingleton.elim a b
  exact ⟨d, hAcyl⟩

private theorem threshold_is_strict :
    (2 : Fin 3) ∉ largeProjections (fun _ _ _ => (1 : ℝ≥0∞)) 1 0 1 := by
  intro h
  exact (lt_irrefl _) (mem_largeProjections.mp h).2.2

private theorem large_projections_can_remove_edges :
    ¬ (projectionGraph (fun (_ _ _ : Fin 3) => (1 : ℝ≥0∞)) 0).Adj 0 1 := by
  intro h
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
  · have hm : (2 : Fin 3) ∈ largeProjections (fun _ _ _ => (1 : ℝ≥0∞)) 0 0 1 :=
      mem_largeProjections.mpr ⟨by decide, by decide, zero_lt_one⟩
    exact (Set.notMem_empty 2) (h ▸ hm)
  · have hm : (2 : Fin 3) ∈ largeProjections (fun _ _ _ => (1 : ℝ≥0∞)) 0 1 0 :=
      mem_largeProjections.mpr ⟨by decide, by decide, zero_lt_one⟩
    exact (Set.notMem_empty 2) (h ▸ hm)

private theorem disconnected_graph_is_not_a_quasiTree :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsQuasiTree := by
  intro h
  obtain ⟨hQ, _, _, _, _, _⟩ := (isQuasiTree_iff_quasiIsometric _).mp h
  exact (by decide : (0 : Fin 2) ≠ 1) (reachable_bot.mp (hQ 0 1))

private theorem empty_graph_is_a_quasiTree : (⊥ : SimpleGraph Empty).IsQuasiTree := by
  let h : (⊥ : SimpleGraph Empty).Preconnected := fun x => isEmptyElim x
  exact (isQuasiTree_iff_quasiIsometric _).mpr
    ⟨h, Empty, ⊥, h, isAcyclic_bot, @Metric.QuasiIsometric.refl Empty (graphPseudoMetric ⊥ h)⟩
