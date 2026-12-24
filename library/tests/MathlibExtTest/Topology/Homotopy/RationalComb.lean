/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.RationalComb
import MathlibExt.Topology.Homotopy.Contractible
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Connected.LocallyConnected

/-! # Endpoints, irrational base points, and contractions of the triangular comb -/

open Set Topology Metric ContinuousMap RationalComb
open scoped unitInterval

noncomputable section
namespace RationalCombTest

private abbrev tip : Space := ⟨(0, 1), by norm_num, by norm_num, by norm_num, Or.inr ⟨0, by simp⟩⟩
private lemma tip_upper : tip ∈ upper := by change (0 : ℝ) < 1; exact zero_lt_one

private abbrev mid : Space :=
  ⟨(0, 1 / 2), by norm_num, by norm_num, by norm_num, Or.inr ⟨0, by simp⟩⟩
private abbrev other : Space :=
  ⟨(1 / 2, 1 / 2), by norm_num, by norm_num, by norm_num, Or.inr ⟨1 / 2, by norm_num⟩⟩
private abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩
private abbrev later : I := ⟨3 / 4, by constructor <;> norm_num⟩

-- A nullhomotopy of the identity to the apex exists. A homotopy to exactly the same
-- constant that fixes the apex is impossible, even though the space is contractible.
example : (ContinuousMap.id Space).Homotopic (ContinuousMap.const Space tip) ∧
    ¬ (ContinuousMap.id Space).HomotopicRel (ContinuousMap.const Space tip) {tip} := by
  let : ContractibleSpace Space := RationalComb.contractible
  exact ⟨homotopic_of_contractible_codomain _ _,
    fun h => one_ne_zero ((pointed_contraction_iff tip).mp h)⟩

-- A tooth endpoint can be reached within the upper comb from below on the same tooth,
-- but not from a different tooth at the same height, by a path or even a connected set.
example : JoinedIn upper mid tip ∧ ¬ JoinedIn upper mid other ∧
    other ∉ connectedComponentIn upper mid := by
  have hm : mid ∈ upper := by change (0 : ℝ) < 1 / 2; norm_num
  have ho : other ∈ upper := by change (0 : ℝ) < 1 / 2; norm_num
  have e : x mid ≠ x other := by change (0 : ℝ) ≠ 1 / 2; norm_num
  refine ⟨(joinedIn_upper_iff mid tip hm tip_upper).mpr rfl,
    fun h => e ((joinedIn_upper_iff mid other hm ho).mp h), ?_⟩
  rw [connectedComponentIn_upper mid hm]; exact fun h => e h.2.symm

-- The same contraction remains inside the ball. The first stage halves the height;
-- the second stage moves along the base to an interior abscissa.
example : let p := foot half
    let r := (3 / 4 : ℝ)
    ∃ z : ball p r, z.val = mid ∧
      (ballContraction p rfl r (by norm_num) (quarter, z)).val.val = (0, 1 / 4) ∧
      (ballContraction p rfl r (by norm_num) (later, z)).val.val = (1 / 4, 0) := by
  intro p r
  have h : mid ∈ ball p r := by change max |(0 : ℝ) - 1 / 2| |1 / 2 - 0| < 3 / 4; norm_num
  refine ⟨⟨mid, h⟩, rfl, ?_, ?_⟩ <;> rw [ballContraction_apply, contraction_apply] <;>
    norm_num [p, r, quarter, later, mid, foot, half, x, y]

-- The base segment is not restricted to rational abscissas. There is a strong
-- contraction to an irrational base point, and there is no positive tooth above it.
private def a : I := ⟨Real.sqrt 2 - 1, by
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2 : ℝ); constructor <;> nlinarith⟩

example : (ContinuousMap.id Space).HomotopicRel (ContinuousMap.const Space (foot a)) {foot a} ∧
    ∀ q : Space, x q = (a : ℝ) → y q = 0 := by
  have irr : Irrational (a : ℝ) := by simpa [a] using irrational_sqrt_two.sub_intCast 1
  refine ⟨(pointed_contraction_iff _).mpr rfl, fun q h => ?_⟩
  exact q.property.2.2.2.resolve_right (fun hq => irr (h ▸ hq))

-- A disconnected ambient neighborhood still admits a smaller open neighborhood whose
-- inclusion contracts there while fixing the center. The conclusion is about the inclusion.
example : let p := foot half
    let U := closedBall p (1 / 8) ∪ {tip}
    ¬IsPreconnected U ∧ ∃ (V : Set Space) (hp : p ∈ V) (sub : V ⊆ U), IsOpen V ∧
      (ContinuousMap.inclusion sub).HomotopicRel (ContinuousMap.const V ⟨p, sub hp⟩) {⟨p, hp⟩} := by
  intro p U
  have hU : U ∈ 𝓝 p := Filter.mem_of_superset
    (closedBall_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 8)) subset_union_left
  refine ⟨?_, (contraction p rfl).exists_local_pointed_contraction U hU⟩
  intro hc
  have ht : tip ∈ U := Or.inr rfl
  have hy : Continuous y := continuous_snd.comp continuous_subtype_val
  have hmid : (1 / 2 : ℝ) ∈ Icc (y p) (y tip) := by
    change (1 / 2 : ℝ) ∈ Icc 0 1; constructor <;> norm_num
  obtain ⟨q, hq, he⟩ := hc.intermediate_value (mem_of_mem_nhds hU) ht hy.continuousOn hmid
  rcases hq with hq | (rfl : q = tip)
  · change max |x q - 1 / 2| |y q - 0| ≤ 1 / 8 at hq
    rw [he] at hq; norm_num at hq
  · norm_num [tip, y] at he

-- Positive-height failure applies to the whole neighborhood filter, not just to one
-- chosen ball. In particular the comb is neither locally contractible nor locally connected.
example : ¬ LocallyContractibleSpace Space ∧ ¬ LocallyConnectedSpace Space := by
  refine ⟨fun h => one_ne_zero ((locally_contractible_at_iff tip).mp (h tip)), ?_⟩
  intro h
  obtain ⟨V, sub, ho, hp, hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp h tip
    upper (isOpen_upper.mem_nhds tip_upper)
  exact upper_not_preconnected (p := tip) tip_upper (ho.mem_nhds hp) sub hc.isPreconnected

end RationalCombTest
