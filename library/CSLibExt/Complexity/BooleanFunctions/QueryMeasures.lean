/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Data.Nat.Find

import CSLibExt.Complexity.BooleanFunctions.Poincare

/-!
# Decision-tree depth and output-specific certificate complexity

We extend the query measures of `Cslib.Computability.QueryComplexity.Measures` with minimum
worst-case decision-tree depth and value-specific certificate complexity. The trees and
path certificates are those of `StatMech.OSSS`.

See Buhrman and de Wolf, [Complexity measures and decision tree complexity:
a survey](https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf), §§3.1 and 4.1–4.2.
-/

@[expose] public section

namespace StatMech.OSSS.DecisionTree

variable {E : Type*}

/-- A tree computes `f` if its evaluation agrees with `f` on every input. -/
def Computes (t : DecisionTree E) (f : (E → Bool) → Bool) : Prop := ∀ x, t.eval x = f x

private theorem fullTree_depth [DecidableEq E] (f : (E → Bool) → Bool) (xs : List E) :
    (Poincare.fullTree f xs).depth = xs.length := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih => simp [Poincare.fullTree, DecisionTree.depth, ih, Nat.add_comm]

/-- Querying each coordinate once gives a computing tree of depth `Fintype.card E`. -/
theorem exists_computes_depth_card [Fintype E] (f : (E → Bool) → Bool) :
    ∃ t : DecisionTree E, t.Computes f ∧ t.depth = Fintype.card E := by
  classical
  exact ⟨Poincare.fullTreeUniv f, Poincare.eval_fullTreeUniv f,
    by simp [Poincare.fullTreeUniv, fullTree_depth]⟩

/-- A Boolean function on finitely many coordinates has a decision tree that computes it. -/
theorem exists_tree_depth [Finite E] (f : (E → Bool) → Bool) :
    ∃ d : ℕ, ∃ t : DecisionTree E, t.Computes f ∧ t.depth = d := by
  let _ : Fintype E := Fintype.ofFinite E
  exact ⟨Fintype.card E, exists_computes_depth_card f⟩

end StatMech.OSSS.DecisionTree

namespace Cslib.QueryComplexity

open StatMech.OSSS

variable {E : Type*}

/-- The minimum depth of a decision tree computing `f` on the entire Boolean cube. -/
noncomputable def decisionTreeDepth [Finite E] (f : (E → Bool) → Bool) : ℕ := by
  classical exact Nat.find (DecisionTree.exists_tree_depth f)

/-- Some tree attains the minimum depth. -/
theorem exists_tree_decisionTreeDepth [Finite E] (f : (E → Bool) → Bool) :
    ∃ t : DecisionTree E, t.Computes f ∧ t.depth = decisionTreeDepth f := by
  classical exact Nat.find_spec (DecisionTree.exists_tree_depth f)

/-- The depth of any tree computing `f` bounds the decision-tree complexity from above. -/
theorem decisionTreeDepth_le [Finite E] {f : (E → Bool) → Bool} {t : DecisionTree E}
    (h : t.Computes f) : decisionTreeDepth f ≤ t.depth := by
  classical exact Nat.find_min' (DecisionTree.exists_tree_depth f) ⟨t, h, rfl⟩

/-- The minimum depth is at most the number of coordinates. -/
theorem decisionTreeDepth_le_card [Fintype E] (f : (E → Bool) → Bool) :
    decisionTreeDepth f ≤ Fintype.card E := by
  obtain ⟨t, h, e⟩ := DecisionTree.exists_computes_depth_card f
  rw [← e]
  exact decisionTreeDepth_le h

variable {n : ℕ}

/-- The coordinates visited by a computing tree form a certificate for that input. -/
theorem isCertificate_queried {f : BooleanFunction n} {t : DecisionTree (Fin n)}
    (ht : t.Computes f) (x : BitString n) : IsCertificate f x (t.queried x) := by
  intro y h
  rw [← ht y, ← ht x]
  exact t.eval_eq_of_agree_on_queried x y h

/-- The worst-case certificate complexity is bounded by the minimum tree depth. -/
theorem certificateComplexity_le_decisionTreeDepth (f : BooleanFunction n) :
    certificateComplexity f ≤ decisionTreeDepth f := by
  obtain ⟨t, ht, e⟩ := exists_tree_decisionTreeDepth f
  rw [← e, certificateComplexity]
  exact Finset.sup_le fun x _ =>
    (certificateComplexityAt_le (isCertificate_queried ht x)).trans (t.card_queried_le_depth x)

/-- The maximum certificate complexity among inputs taking value `b`, or zero if absent. -/
def certificateComplexityFor (f : BooleanFunction n) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (certificateComplexityAt f)

/-- If output `b` is absent, its certificate complexity is zero. -/
theorem certificateComplexityFor_eq_zero_of_absent {f : BooleanFunction n} {b : Bool}
    (h : ∀ x, f x ≠ b) : certificateComplexityFor f b = 0 := by
  simp [certificateComplexityFor, h]

/-- The worst-case certificate complexity is the maximum of the two output-specific measures. -/
theorem certificateComplexity_eq_max (f : BooleanFunction n) :
    certificateComplexity f = max (certificateComplexityFor f false)
      (certificateComplexityFor f true) := by
  have side (b : Bool) : certificateComplexityFor f b ≤ certificateComplexity f := by
    exact Finset.sup_le fun x _ => certificateComplexityAt_le_certificateComplexity f x
  refine le_antisymm ?_ (max_le (side false) (side true))
  apply Finset.sup_le
  intro x hx
  have h : certificateComplexityAt f x ≤ certificateComplexityFor f (f x) :=
    Finset.le_sup (f := certificateComplexityAt f) (Finset.mem_filter.mpr ⟨hx, rfl⟩)
  cases e : f x
  · exact (e ▸ h).trans (le_max_left ..)
  · exact (e ▸ h).trans (le_max_right ..)

end Cslib.QueryComplexity
