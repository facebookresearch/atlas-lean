/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.FiniteFenceTables
import Mathlib.Tactic.FinCases

/-! # Tests of the relative fence criterion and finite decision procedure. -/

open Set ContinuousMap ContinuousMap.Fence SimpleGraph Topology
open scoped unitInterval

namespace FenceTest

-- An order with levels indexed by `⌊i / 2⌋`; the tests use at most two levels. Points at the
-- same level are incomparable unless equal.
private structure Level (n : ℕ) where
  ix : Fin n
  deriving DecidableEq

private def indexEquiv (n : ℕ) : Fin n ≃ Level n :=
  ⟨Level.mk, Level.ix, fun _ => rfl, fun _ => rfl⟩

private instance levelFintype {n : ℕ} : Fintype (Level n) := Fintype.ofEquiv _ (indexEquiv n)

private instance levelOrder {n : ℕ} : PartialOrder (Level n) where
  le a b := a = b ∨ a.ix.val / 2 < b.ix.val / 2
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h k := by
    rcases h with rfl | h; · exact k
    rcases k with rfl | k; · exact Or.inr h
    exact Or.inr (h.trans k)
  le_antisymm _ _ h k := h.elim id fun lt => k.elim Eq.symm fun gt => (lt.asymm gt).elim

private instance levelDecidableLE {n : ℕ} : DecidableLE (Level n) := fun a b =>
  inferInstanceAs (Decidable (a = b ∨ a.ix.val / 2 < b.ix.val / 2))

private instance levelTopology {n : ℕ} : TopologicalSpace (Level n) := Topology.lowerSet _
private instance levelLower {n : ℕ} : Topology.IsLowerSet (Level n) := ⟨rfl⟩

-- The source is a three-point fork. The target has two lower and two upper vertices.
private def red : Level 3 → Level 4 := fun x => ⟨x.ix.castLE (by decide)⟩
private def blue : Level 3 → Level 4 := fun x => if x.ix = 2 then ⟨3⟩ else red x
private def marks : Finset (Level 3) := {⟨0⟩, ⟨1⟩}
private def F : Table marks red := ⟨red, by decide, by decide⟩
private def G : Table marks red := ⟨blue, by decide, by decide⟩

-- There are precisely two admissible maps. The unmarked tip can take either upper
-- value, but there is no fence between them that keeps both lower values fixed.
example : Fintype.card (Table marks red) = 2 := by decide
example : checkRel F F = true := by decide
example : checkRel F G = false := by decide
example : ¬ F.toMap.HomotopicRel G.toMap (marks : Set (Level 3)) := by
  rw [← checkRel_eq_true]; decide

-- With no marks they are homotopic, despite the images of the tip being incomparable.
-- The fence uses the two upper constant maps and the common lower constant map.
example : F.toMap.Homotopic G.toMap := by
  let U := ContinuousMap.const (Level 3) (⟨2⟩ : Level 4)
  let V := ContinuousMap.const (Level 3) (⟨3⟩ : Level 4)
  let L := ContinuousMap.const (Level 3) (⟨0⟩ : Level 4)
  rw [← homotopicRel_empty, homotopicRel_iff_fence]; refine ⟨eqOn_empty .., ?_⟩
  let T := {h : C(Level 3, Level 4) // EqOn h F.toMap ∅}
  let u : T := ⟨U, eqOn_empty ..⟩; let v : T := ⟨V, eqOn_empty ..⟩; let l : T := ⟨L, eqOn_empty ..⟩
  have up : Below F.toMap U := by
    intro x; apply IsLowerSet.specializes_iff_le.mpr; rw [Table.toMap_apply]
    exact (by decide : ∀ i, red i ≤ (⟨2⟩ : Level 4)) x
  have down : Below G.toMap V := by
    intro x; apply IsLowerSet.specializes_iff_le.mpr; rw [Table.toMap_apply]
    exact (by decide : ∀ i, blue i ≤ (⟨3⟩ : Level 4)) x
  have lu : Below L U := fun _ => IsLowerSet.specializes_iff_le.mpr
    (show (⟨0⟩ : Level 4) ≤ ⟨2⟩ by decide)
  have lv : Below L V := fun _ => IsLowerSet.specializes_iff_le.mpr
    (show (⟨0⟩ : Level 4) ≤ ⟨3⟩ by decide)
  exact (Relation.ReflTransGen.single (b := l) ⟨u, up, lu⟩).tail ⟨v, lv, down⟩

-- Distinct endpoint tables can pass the decision test even without a direct edge:
-- the two lower values on a one-point source are connected through the upper value.
private def oneValue (v : Level 3) : Table (∅ : Finset (Level 1)) (fun _ => v) :=
  ⟨fun _ => v, monotone_const, by simp⟩

example : let A : Finset (Level 1) := ∅; let b : Level 1 → Level 3 := fun _ => ⟨0⟩
    let f : Table A b := oneValue ⟨0⟩
    let g : Table A b := ⟨fun _ => ⟨1⟩, monotone_const, by simp [A]⟩
    ¬ (tableGraph A b).Adj f g ∧ checkRel f g = true := by decide

-- At either point the two displayed values are comparable, but the directions differ.
-- There is no homotopy whose slices are restricted to exactly these two maps.
private def crossed (label : Bool) (x : Level 2) : Level 3 :=
  if (x.ix = 0) = (label = true) then ⟨2⟩ else ⟨0⟩
private def eitherMap (i : Bool) : C(Level 2, Level 3) :=
  ⟨crossed i, IsLowerSet.monotone_iff_continuous.mp ((by decide : ∀ j, Monotone (crossed j)) i)⟩

example : (∀ x, (eitherMap false x ⤳ eitherMap true x) ∨ (eitherMap true x ⤳ eitherMap false x)) ∧
    ¬ (eitherMap false).HomotopicWith (eitherMap true) (· ∈ range eitherMap) := by
  constructor
  · intro x; simp only [IsLowerSet.specializes_iff_le]
    exact (by decide : ∀ y, crossed false y ≤ crossed true y ∨ crossed true y ≤ crossed false y) x
  · rw [homotopicWith_iff_reachable_of_finite_range eitherMap (Set.finite_range _)]; intro h
    have no : graph eitherMap = ⊥ := eq_bot_iff_forall_not_adj.mpr (by
      intro i j adj; rcases adj with ⟨ne, hij | hji⟩
      · have h := fun x => IsLowerSet.specializes_iff_le.mp (hij x)
        exact (by decide : ∀ p q, p ≠ q → ¬ (∀ x, crossed p x ≤ crossed q x)) i j ne h
      · have h := fun x => IsLowerSet.specializes_iff_le.mp (hji x)
        exact (by decide : ∀ p q, p ≠ q → ¬ (∀ x, crossed p x ≤ crossed q x)) j i ne.symm h)
    rw [no, reachable_bot] at h; contradiction

-- The Alexandrov condition is substantive when infinitely many slices are allowed.
-- Constant real-valued maps on a one-point source are continuously deformable, but
-- their specialization comparison graph has no edges.
example : let u := fun r : ℝ => ContinuousMap.const Unit r
    (u 0).HomotopicWith (u 1) (· ∈ range u) ∧ ¬ (graph u).Reachable 0 1 := by
  intro u
  constructor
  · let H : C(I × Unit, ℝ) := ⟨fun p => p.1.val, continuous_subtype_val.comp continuous_fst⟩
    exact ⟨⟨⟨H, fun _ => rfl, fun _ => rfl⟩, fun t => ⟨t.val, ContinuousMap.ext fun _ => rfl⟩⟩⟩
  · have eq : graph u = ⊥ := eq_bot_iff_forall_not_adj.mpr (by
      rintro a b ⟨ne, h | h⟩
      · exact ne (specializes_iff_eq.mp (h ()))
      · exact ne (specializes_iff_eq.mp (h ())).symm)
    rw [eq, reachable_bot]; exact zero_ne_one

-- The finite-range variant does not require a finite source, target, or label type.
-- There are infinitely many names but only two real-valued constant functions. Names
-- of the same function communicate; no homotopy through this range changes its value.
example : let c (i : Bool) := ContinuousMap.const ℝ (if i then (1 : ℝ) else 0)
    let u := c ∘ (fun n : ℕ => decide (Odd n))
    (graph u).Adj 0 2 ∧ ¬ (u 0).HomotopicWith (u 1) (· ∈ range u) := by
  intro c u
  have finite : (range u).Finite := (Set.finite_range c).subset (range_comp_subset_range ..)
  have eqs {a b : ℕ} (r : (graph u).Reachable a b) : u a 0 = u b 0 := by
    rw [reachable_iff_reflTransGen] at r; induction r with
    | refl => rfl
    | tail _ e ih =>
      rcases e.2 with h | h
      · exact ih.trans (specializes_iff_eq.mp (h 0))
      · exact ih.trans (specializes_iff_eq.mp (h 0)).symm
  constructor
  · exact ⟨by decide, Or.inl (fun _ => specializes_rfl)⟩
  · rw [homotopicWith_iff_reachable_of_finite_range u finite]
    exact fun h => (zero_ne_one : (0 : ℝ) ≠ 1) (eqs h)

end FenceTest
