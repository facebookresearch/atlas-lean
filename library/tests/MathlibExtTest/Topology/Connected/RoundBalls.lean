/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.RoundBalls
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Set Metric Topology

namespace RoundBallsTest

-- The compact-space formulation includes the radius-zero closed ball, not the empty open ball.
example {X : Type*} [MetricSpace X] [CompactSpace X]
    (h : ∀ c : X, ∀ r > 0, closure (ball c r) = closedBall c r) (c : X) :
    (∀ r : ℝ, 0 ≤ r → IsConnected (closedBall c r)) ∧
      ∀ r : ℝ, 0 < r → IsConnected (ball c r) :=
  RoundBalls.connected_balls c (fun _ _ ↦ isClosed_closedBall.isCompact) (h c)

-- The punctured real line is round at every center, but a ball can cross its missing point.
private abbrev Punctured := {x : ℝ // x ≠ 0}

example (c : Punctured) (r : ℝ) (hr : 0 < r) : closure (ball c r) = closedBall c r := by
  have ho : IsOpen {x : ℝ | x ≠ 0} := isClosed_singleton.isOpen_compl
  change closure (Subtype.val ⁻¹' ball (c : ℝ) r) = Subtype.val ⁻¹' closedBall (c : ℝ) r
  rw [← closure_ball (c : ℝ) hr.ne']
  exact (ho.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
    continuous_subtype_val (ball (c : ℝ) r)).symm

example : ¬ IsPreconnected (ball (⟨1, one_ne_zero⟩ : Punctured) 3) := by
  intro h
  let a : Punctured := ⟨-1, by norm_num⟩
  let b : Punctured := ⟨1, one_ne_zero⟩
  have ha : a ∈ ball b 3 := by change |(-1 : ℝ) - 1| < 3; norm_num
  have hb : b ∈ ball b 3 := mem_ball_self (by norm_num)
  obtain ⟨z, _, hz⟩ := h.intermediate_value ha hb continuous_subtype_val.continuousOn
    (show (0 : ℝ) ∈ Icc (a : ℝ) (b : ℝ) by norm_num [a, b])
  exact z.property hz

-- A monotone L-shaped arc of the max-metric plane. Parameter intervals cut out its balls,
-- yet the entire vertical leg is at distance exactly one from the start.
private def bend (t : ℝ) : ℝ × ℝ := (min t 1, max (t - 1) 0)
private def arc : Set (ℝ × ℝ) := bend '' Icc 0 2

private lemma cont : Continuous bend := by unfold bend; fun_prop

example : IsCompact arc := isCompact_Icc.image cont

private lemma rectangle {u v : Set ℝ} (hu : u.OrdConnected) (hv : v.OrdConnected) :
    IsPreconnected ((Subtype.val : arc → ℝ × ℝ) ⁻¹' (u ×ˢ v)) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  let D := Icc (0 : ℝ) 2 ∩ ((fun t : ℝ ↦ min t 1) ⁻¹' u ∩ (fun t : ℝ ↦ max (t - 1) 0) ⁻¹' v)
  have hd : D.OrdConnected := ordConnected_Icc.inter <|
    (hu.preimage_mono fun _ _ h ↦ min_le_min_right _ h).inter
      (hv.preimage_mono fun _ _ h ↦ max_le_max_right _ (sub_le_sub_right h _))
  have eq : Subtype.val '' ((Subtype.val : arc → ℝ × ℝ) ⁻¹' (u ×ˢ v)) = bend '' D := by
    ext p
    constructor
    · rintro ⟨⟨_, t, ht, rfl⟩, hp, rfl⟩; exact ⟨t, ⟨ht, hp⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h⟩, rfl⟩; exact ⟨⟨bend t, t, ht, rfl⟩, h, rfl⟩
  rw [eq]; exact hd.isPreconnected.image _ cont.continuousOn

example (c : arc) (r : ℝ) : IsPreconnected (ball c r) ∧ IsPreconnected (closedBall c r) := by
  change IsPreconnected (Subtype.val ⁻¹' ball (c : ℝ × ℝ) r) ∧
    IsPreconnected (Subtype.val ⁻¹' closedBall (c : ℝ × ℝ) r)
  rw [← ball_prod_same c.val.1 c.val.2, ← closedBall_prod_same c.val.1 c.val.2]
  simp only [Real.ball_eq_Ioo, Real.closedBall_eq_Icc]
  exact ⟨rectangle ordConnected_Ioo ordConnected_Ioo, rectangle ordConnected_Icc ordConnected_Icc⟩

example : ∃ c : arc, closure (ball c 1) ≠ closedBall c 1 := by
  let c : arc := ⟨bend 0, 0, by norm_num, rfl⟩
  let e : arc := ⟨bend 2, 2, by norm_num, rfl⟩
  have he : e ∈ closedBall c 1 := by
    change max |min (2 : ℝ) 1 - min 0 1| |max (2 - 1 : ℝ) 0 - max (0 - 1) 0| ≤ 1
    norm_num
  let H := {p : arc | p.val.2 = 0}
  have hH : IsClosed H := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have sub : ball c 1 ⊆ H := by
    rintro ⟨_, t, ht, rfl⟩ hp
    change max |min t 1 - min 0 1| |max (t - 1) 0 - max (0 - 1) 0| < 1 at hp
    have hmin := (max_lt_iff.mp hp).1
    change max (t - 1) 0 = 0
    apply max_eq_right
    by_contra! h; rw [min_eq_right (by linarith : 1 ≤ t)] at hmin; norm_num at hmin
  refine ⟨c, fun eq ↦ ?_⟩
  have bad := (closure_minimal sub hH) (eq.symm ▸ he)
  norm_num [H, e, bend] at bad

end RoundBallsTest
