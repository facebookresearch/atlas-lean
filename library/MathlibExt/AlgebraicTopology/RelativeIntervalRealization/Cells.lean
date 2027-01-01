/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.Cumulative
import Mathlib.Order.Fin.InsertNth

/-!
# The closed prism cells

A cell duplicates one vertex. Project the cell by merging the two
weights there and recording the intervening cumulative coordinate.
The disjoint union of these cells maps by a quotient map to the prism.
-/

open CategoryTheory SimplexCategory Convexity Topology
open scoped Simplicial unitInterval

noncomputable section

namespace SSet.IntervalRealization

variable {n : ℕ}

/-- The cut after the first copy of a duplicated vertex. -/
public abbrev cut (k : Fin (n + 1)) : Fin (n + 3) := k.castSucc.succ

/-- The time coordinate of the prism cell, measured from the final endpoint. -/
@[expose] public def time (k : Fin (n + 1)) (p : Point (n + 1)) : I :=
  ⟨before p (cut k), by
    constructor
    · rw [← before_zero p]
      exact before_mono p (Fin.zero_le _)
    · rw [← before_last p]
      exact before_mono p (Fin.le_last _)⟩

/-- A cell is parametrized by the merged weights and the cut coordinate. -/
public lemma cell_injective (k : Fin (n + 1)) {p q : Point (n + 1)}
    (hx : p.map (SimplexCategory.σ k) = q.map (SimplexCategory.σ k))
    (ht : time k p = time k q) : p = q := by
  apply before_injective
  funext i
  induction i using (cut k).succAboveCases
  · exact congrArg Subtype.val ht
  · rename_i i
    exact (before_collapse p k i).symm.trans
      ((congrArg (fun x ↦ before x i) hx).trans (before_collapse q k i))

/-- The cut time lies between the two successive cumulative coordinates
at the duplicated vertex of the projected point. -/
public lemma time_bounds (k : Fin (n + 1)) (p : Point (n + 1)) :
    before (p.map (SimplexCategory.σ k)) k.castSucc ≤ time k p ∧
    (time k p : ℝ) ≤ before (p.map (SimplexCategory.σ k)) k.succ := by
  rw [before_collapse, before_collapse, Fin.succAbove_succ_self, ← Fin.castSucc_succ,
    Fin.succAbove_castSucc_self]
  exact ⟨before_mono p k.castSucc.castSucc_lt_succ.le,
    before_mono p k.succ.castSucc_lt_succ.le⟩

private lemma interval_index (x : Point n) (t : I) :
    ∃ k : Fin (n + 1), before x k.castSucc ≤ t ∧ (t : ℝ) ≤ before x k.succ := by
  by_contra! bad
  have low (i : Fin (n + 2)) : before x i ≤ t := by
    induction i using Fin.induction with
    | zero => rw [before_zero]; exact t.2.1
    | succ i ih => exact (bad i ih).le
  have high := t.2.2
  rw [← before_last x, ← Fin.succ_last] at high
  exact (bad (Fin.last n) (low _)).not_ge high

/-- The projection from the disjoint union of the `n+1` prism cells. -/
@[expose] public def project (n : ℕ) :
    C((Σ _ : Fin (n + 1), Point (n + 1)), Point n × I) where
  toFun a := (a.2.map (SimplexCategory.σ a.1), time a.1 a.2)
  continuous_toFun := continuous_sigma fun k ↦
    (StdSimplex.continuous_map ℝ (SimplexCategory.σ k)).prodMk
      (((StdSimplex.continuous_weights_apply ℝ (0 : Fin 2)).comp
        (StdSimplex.continuous_map ℝ (toMk₁ (cut k)))).subtype_mk _)

/-- The cells cover the prism and their projection gives its quotient topology. -/
public lemma project_quotient (n : ℕ) : IsQuotientMap (project n) := by
  have : T2Space (Point n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  apply (project n).continuous.isClosedMap.isQuotientMap (project n).continuous
  rintro ⟨x, t⟩
  obtain ⟨k, hl, hr⟩ := interval_index x t
  let f := (cut k).insertNth (α := fun _ ↦ ℝ) (t : ℝ) (before x)
  have hf (j : Fin (n + 2)) : f ((cut k).succAbove j) = before x j :=
    Fin.insertNth_apply_succAbove _ _ _ _
  have h₀ := hf 0
  have h₁ := hf (Fin.last _)
  rw [cut, Fin.succAbove_succ_of_le _ _ (Fin.zero_le _), Fin.castSucc_zero, before_zero] at h₀
  rw [cut, Fin.succAbove_succ_of_lt _ _ (Fin.castSucc_lt_last _), Fin.succ_last,
    before_last] at h₁
  obtain ⟨p, hp⟩ := exists_of_before f
    (Fin.insertNth_monotone (before_mono x) k (t : ℝ) hl hr) h₀ h₁
  refine ⟨⟨k, p⟩, Prod.ext (before_injective ?_) (Subtype.ext ?_)⟩
  · change before (p.map (SimplexCategory.σ k)) = before x
    funext j
    rw [before_collapse, hp]
    exact hf j
  · change before p (cut k) = _
    rw [hp]
    exact Fin.insertNth_apply_same _ _ _

end SSet.IntervalRealization
