/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplexCategory.PrismMap
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathlibExt.Topology.Convenient.StdSimplexProductCellGluing
import Mathlib.Tactic.Linarith

/-!
# Cumulative coordinates on the topological simplex

A point is a nondecreasing sequence from zero to one. The weights
are the successive differences. A codegeneracy deletes just one
interior coordinate, which will record the time of a prism point.
-/

open CategoryTheory SimplexCategory Convexity Topology
open scoped Simplicial

noncomputable section

namespace SSet.IntervalRealization

variable {n : ℕ}

/-- The topological simplex in barycentric coordinates. -/
public abbrev Point (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

/-- Mass strictly before the cut `i`, evaluated by the ordinal map to `[1]`. -/
@[expose] public def before (p : Point n) (i : Fin (n + 2)) : ℝ :=
  (p.map (toMk₁ i)).weights 0

private lemma before_eq (p : Point n) (i : Fin (n + 2)) :
    before p i = shuffleCumBefore p i.val := by
  simp only [before, StdSimplex.weights_map, Finsupp.mapDomain_fintype,
    Finsupp.finsetSum_apply, Finsupp.single_apply, shuffleCumBefore, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact if_congr (toMk₁_apply_eq_zero_iff i j) rfl rfl

/-- The empty prefix has mass zero by `shuffleCumBefore_zero`. -/
public lemma before_zero (p : Point n) : before p 0 = 0 :=
  (before_eq p 0).trans (shuffleCumBefore_zero p)

/-- The full prefix has mass one by `shuffleCumBefore_succ_eq_through`
and `shuffleCumThrough_last`. -/
public lemma before_last (p : Point n) : before p (Fin.last _) = 1 :=
  (before_eq p (Fin.last _)).trans
    ((shuffleCumBefore_succ_eq_through p n).trans (shuffleCumThrough_last p))

private lemma difference (p : Point n) (i : Fin (n + 1)) :
    before p i.succ - before p i.castSucc = p.weights i := by
  rw [before_eq, before_eq, Fin.val_succ, Fin.val_castSucc,
    shuffleCumBefore_succ_eq_through, shuffleCumThrough_eq_before_add, add_sub_cancel_left]

/-- The cumulative coordinates of a point are nondecreasing by `shuffleCumBefore_mono`. -/
public lemma before_mono (p : Point n) : Monotone (before p) := by
  intro i j h
  rw [before_eq, before_eq]
  exact shuffleCumBefore_mono p h

/-- All cumulative coordinates together determine a point. -/
public lemma before_injective : Function.Injective (before (n := n)) := by
  intro p q h
  ext i
  rw [← difference, ← difference q, h]

/-- Every nondecreasing list of `n+2` masses starting at zero and ending
at one is realized by an `n`-simplex point. -/
public lemma exists_of_before (f : Fin (n + 2) → ℝ) (hf : Monotone f)
    (h₀ : f 0 = 0) (h₁ : f (Fin.last _) = 1) : ∃ p : Point n, before p = f := by
  let p : Point n := {
    weights := Finsupp.equivFunOnFinite.symm fun i ↦ f i.succ - f i.castSucc
    nonneg := fun i ↦ sub_nonneg.mpr (hf i.castSucc_lt_succ.le)
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      change ∑ i : Fin (n + 1), (f i.succ - f i.castSucc) = 1
      rw [Finset.sum_sub_distrib]
      have e := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
      linarith }
  refine ⟨p, funext fun i ↦ ?_⟩
  induction i using Fin.induction with
  | zero => exact (before_zero p).trans h₀.symm
  | succ i ih =>
    have e : before p i.succ - before p i.castSucc = f i.succ - f i.castSucc :=
      difference p i
    rw [ih] at e
    exact sub_left_inj.mp e

/-- The collapse of the edge at `k` deletes exactly the cumulative
coordinate at `k+1`, by the two codegeneracy formulas for `toMk₁`. -/
public lemma before_collapse (p : Point (n + 1)) (k : Fin (n + 1)) (i : Fin (n + 2)) :
    before (p.map (SimplexCategory.σ k)) i = before p (k.castSucc.succ.succAbove i) := by
  have e : SimplexCategory.σ k ≫ toMk₁ i = toMk₁ (k.castSucc.succ.succAbove i) := by
    rcases le_or_gt i k.castSucc with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h),
        σ_comp_toMk₁_of_le i k h]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr h),
        σ_comp_toMk₁_of_lt i k h]
  unfold before
  rw [← StdSimplex.map_comp, ← e]
  rfl

end SSet.IntervalRealization
