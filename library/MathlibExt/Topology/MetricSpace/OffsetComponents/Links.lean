/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.SingleLinkage
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

/-!
# Strict and weak single-linkage thresholds for ball overlaps
-/

public noncomputable section
open Set Relation Metric MathlibExt.Topology.TDA
namespace Topology.OffsetComponents

/-- **Strict single-linkage distance detects a finite chain of strictly short steps.**
At a positive threshold, the single-linkage distance between two labels is strictly below the
threshold exactly when they are related by a finite chain of strictly shorter dissimilarity
steps, allowing a step to be traversed in either direction. The label set need not be finite.

Source: Derived here for the geometric offset problem in connection with O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem strict_chain {I : Type*} (d : I → I → ℝ) {s : ℝ} (hs : 0 < s) (a b : I) :
    EqvGen (fun x y => d x y < s) a b ↔ slDist d a b < s := by
  constructor
  · intro h; induction h with
    | rel x y edge =>
      have bound : slDist d x y ≤ max 0 (d x y) :=
        csInf_le (slDist_set_bddBelow d x y)
          ⟨le_max_left _ _, EqvGen.rel x y (le_max_right ..)⟩
      exact bound.trans_lt (max_lt hs edge)
    | refl x => simpa only [slDist_self] using hs
    | symm x y _ ih => simpa only [slDist_comm d y x] using ih
    | trans x y z _ _ ih jh => exact (slDist_le_max d x y z).trans_lt (max_lt ih jh)
  · intro h
    obtain ⟨r, _, chain, gap⟩ := exists_slEquiv_lt_slDist_add d a b (sub_pos.mpr h)
    exact EqvGen.mono (fun x y (e : d x y ≤ r) => e.trans_lt (by linarith)) a b chain

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {r : ℝ}

lemma open_links (hr : 0 < r) (a b : S) :
    EqvGen (fun x y : S => (ball (x : E) r ∩ ball (y : E) r).Nonempty) a b ↔
      slDist dist a b < 2 * r := by
  rw [← strict_chain dist (by positivity : 0 < 2 * r)]
  have e (x y : S) : (ball (x : E) r ∩ ball (y : E) r).Nonempty ↔ dist x y < 2 * r := by
    rw [← not_disjoint_iff_nonempty_inter, disjoint_ball_ball_iff hr hr, not_le, two_mul]; rfl
  simp_rw [e]

lemma closed_links (hr : 0 ≤ r) (a b : S) :
    EqvGen (fun x y : S => (closedBall (x : E) r ∩ closedBall (y : E) r).Nonempty) a b ↔
      SLEquiv dist (2 * r) a b := by
  unfold SLEquiv
  have e (x y : S) : (closedBall (x : E) r ∩ closedBall (y : E) r).Nonempty ↔
      dist x y ≤ 2 * r := by
    rw [← not_disjoint_iff_nonempty_inter, disjoint_closedBall_closedBall_iff hr hr, not_lt,
      two_mul]
    rfl
  simp_rw [e]

end Topology.OffsetComponents
