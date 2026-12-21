/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.EuclideanNeighborhoodRetract
import Mathlib.Topology.Instances.RatLemmas

/-! # Nonclosed embeddings and the difference between local and global extension -/

open Set Topology Function Metric
noncomputable section
namespace NeighborhoodRetractTest

private theorem enr_open_real {U : Set ℝ} (hU : IsOpen U) : IsEuclideanNeighborhoodRetract U := by
  let e := (Homeomorph.funUnique (Fin 1) ℝ).symm
  let i : C(U, Fin 1 → ℝ) := (ContinuousMap.ofClass e).comp (ContinuousMap.subtypeVal U)
  exact ⟨1, i, ⟨NeighborhoodRetraction.ofOpenEmbedding i
    (e.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal)⟩⟩

-- This half parabola omits its limiting vertex. The resulting retraction is exactly the
-- inverse parametrization along the whole curve, not merely a constant or a homotopy inverse.
private abbrev P := Ioi (0 : ℝ)
private def parabola : C(P, ℝ × ℝ) := ⟨fun x ↦ (x.val, x.val ^ 2), by fun_prop⟩

example : ¬ IsClosed (range parabola) ∧ ∃ R : NeighborhoodRetraction parabola,
    ∀ t : P, (R.retract ⟨(t.val, t.val ^ 2), R.mem_domain t⟩ : ℝ) = t.val := by
  have emb : IsEmbedding parabola := (isEmbedding_graph (continuous_id.pow 2)).comp
    isOpen_Ioi.isOpenEmbedding_subtypeVal.isEmbedding
  constructor
  · intro h
    have e : (fun t : ℝ ↦ (t, t ^ 2)) ⁻¹' range parabola = P := by
      ext t; constructor
      · rintro ⟨z, eq⟩; exact (show z.val = t from congrArg Prod.fst eq) ▸ z.2
      · intro ht; exact ⟨⟨t, ht⟩, rfl⟩
    have hc : IsClosed P := e ▸ h.preimage (continuous_id.prodMk (continuous_id.pow 2))
    have hx : (0 : ℝ) ∈ closure P := by rw [closure_Ioi]; exact le_rfl
    exact lt_irrefl _ (hc.closure_subset hx)
  · obtain ⟨R⟩ := (enr_open_real isOpen_Ioi).neighborhoodRetraction_of_embedding parabola emb
    exact ⟨R, fun t ↦ congrArg Subtype.val (R.retract_apply t)⟩

-- Neighborhood extension cannot be replaced by extension on the whole real line:
-- the prescribed endpoint values have opposite signs in the punctured target.
private abbrev Ends := ({-1, 1} : Set ℝ)
private abbrev Target := ({0}ᶜ : Set ℝ)
private def signs : C(Ends, Target) := ContinuousMap.inclusion (by
  rintro x (hx | hx) <;> change x ≠ 0 <;> rw [show x = _ from hx] <;> norm_num)

example : (∃ U : Set ℝ, IsOpen U ∧ ∃ hs : Ends ⊆ U, ∃ g : C(U, Target),
      ∀ a : Ends, g ⟨a.val, hs a.2⟩ = signs a) ∧ ¬ ∃ g : C(ℝ, Target), g.restrict Ends = signs := by
  constructor
  · exact (enr_open_real (U := Target) isOpen_compl_singleton).neighborhoodExtensor ℝ Ends
      ((finite_singleton (1 : ℝ)).insert (-1)).isClosed signs
  · rintro ⟨g, hg⟩
    let f : C(ℝ, ℝ) := (ContinuousMap.subtypeVal Target).comp g
    have left : f (-1) = -1 :=
      congrArg Subtype.val (DFunLike.congr_fun hg (⟨-1, by simp [Ends]⟩ : Ends))
    have right : f 1 = 1 :=
      congrArg Subtype.val (DFunLike.congr_fun hg (⟨1, by simp [Ends]⟩ : Ends))
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (a := (-1 : ℝ)) (b := 1) (by norm_num)
      f.continuous.continuousOn (show (0 : ℝ) ∈ Icc (f (-1)) (f 1) by rw [left, right]; norm_num)
    exact (g t).property ht

-- No choice of Euclidean embedding can turn the rational line into an ENR.
example : ¬ IsEuclideanNeighborhoodRetract ℚ := by
  intro h; have := h.locallyCompactSpace
  obtain ⟨K, hc, hK⟩ := exists_compact_mem_nhds (0 : ℚ)
  have hz := mem_interior_iff_mem_nhds.mpr hK
  rw [Rat.interior_compact_eq_empty hc] at hz; exact hz

end NeighborhoodRetractTest
