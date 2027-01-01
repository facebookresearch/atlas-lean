/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PathFlow
import Mathlib.Tactic.FinCases

/-!
# Coordinates from the two reachability orders

In a rectangularized disk, for each axis count the vertices from which the current
vertex can be reached without a step back along that axis. The count is constant along
perpendicular sides and increases strictly on forward sides by the obstruction to return
paths.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing

/-- Travel a positive integral distance with heading east, north, west or south. -/
def Goes (p q : ℤ × ℤ) (i : Fin 4) : Prop :=
  match i with
  | 0 => p.1 < q.1 ∧ p.2 = q.2
  | 1 => p.1 = q.1 ∧ p.2 < q.2
  | 2 => q.1 < p.1 ∧ p.2 = q.2
  | 3 => p.1 = q.1 ∧ q.2 < p.2

/-- A segment can be traversed backwards with the opposite heading. -/
theorem Goes.rev {p q : ℤ × ℤ} {i : Fin 4} (h : Goes p q i) : Goes q p (i + 2) := by
  fin_cases i <;> simp [Goes, Fin.reduceFinMk, eq_comm] at * <;> tauto

/-- Placement of vertices at lattice points. -/
abbrev Placement := ℕ → ℤ × ℤ

/-- A directed side has the prescribed heading at the given placement. -/
def Fits (p : Placement) (e : Dart) : Prop := Goes (p e.src) (p e.dst) e.dir

variable {V : Finset ℕ} {F : Multiset (List Step)} {i : Fin 4} {e : Dart}

open Classical in
private def before (V : Finset ℕ) (F : Multiset (List Step)) (i : Fin 4) (x : ℕ) :
    Finset ℕ := V.filter fun y => Relation.ReflTransGen (Advance F i) y x

private theorem grows (he : e ∈ sides F) (hn : e.dir ≠ i + 2) :
    before V F i e.src ⊆ before V F i e.dst := by
  classical
  intro x hx
  unfold before at *
  obtain ⟨hv, hp⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hv, hp.tail ⟨_, he, rfl, rfl, hn⟩⟩

private theorem forward (h : Disk V F) (hr : Rectangular F) (he : e ∈ sides F)
    (hi : e.dir = i) :
    (before V F i e.src).card < (before V F i e.dst).card := by
  classical
  subst i
  apply Finset.card_lt_card
  refine ⟨grows he ((by decide : ∀ a : Fin 4, a ≠ a + 2) _), fun hsub => ?_⟩
  apply h.no_return hr he
  unfold before at hsub
  exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨(h.endpoints he).2, .refl⟩))).2

private theorem fixed (h : Disk V F) (he : e ∈ sides F) (hn : e.dir ≠ i + 2)
    (hn' : e.dir ≠ i) :
    (before V F i e.src).card = (before V F i e.dst).card := by
  apply congrArg Finset.card
  exact Finset.Subset.antisymm (grows he hn)
    (grows (h.reverse he) (show e.dir + 2 ≠ i + 2 from fun hx => hn' (add_right_cancel hx)))

/-- A rectangularized disk admits lattice coordinates respecting every heading. -/
theorem Disk.coordinates (h : Disk V F) (hr : Rectangular F) :
    ∃ p : Placement, ∀ e ∈ sides F, Fits p e := by
  refine ⟨fun x => ((before V F 0 x).card, (before V F 1 x).card), ?_⟩
  rintro ⟨u, i, v⟩ he
  have hf {i} := forward (i := i) h hr he
  have hb {i} := forward (i := i) h hr (h.reverse he)
  have hs {i} := fixed (i := i) h he
  fin_cases i
  · exact ⟨Int.ofNat_lt.mpr (hf (i := 0) rfl),
      congrArg Int.ofNat (hs (i := 1) (by simp [show (1 : Fin 4) + 2 = 3 from rfl]) (by simp))⟩
  · exact ⟨congrArg Int.ofNat (hs (i := 0) (by simp) (by simp)),
      Int.ofNat_lt.mpr (hf (i := 1) rfl)⟩
  · exact ⟨Int.ofNat_lt.mpr (hb (i := 0) rfl),
      congrArg Int.ofNat (hs (i := 1) (by simp [show (1 : Fin 4) + 2 = 3 from rfl]) (by simp))⟩
  · exact ⟨congrArg Int.ofNat (hs (i := 0) (by simp) (by simp)),
      Int.ofNat_lt.mpr (hb (i := 1) rfl)⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
