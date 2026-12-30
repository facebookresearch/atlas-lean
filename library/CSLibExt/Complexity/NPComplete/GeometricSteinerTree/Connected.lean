/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Coordinates

/-! # Connectivity of the regions of the diagram -/
@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
open Board (gap Floods ClosedOn cross unit_iff_gap mem_cross)
open Label

private def Good (s : Finset Pt) : Prop := s.Nonempty ∧ Floods s

private def descent (s : Finset Pt) (a : Pt) :=
  a ∈ s ∧ ∀ p ∈ s, p = a ∨ ∃ q ∈ cross p, q ∈ s ∧ gap a q < gap a p

private instance (s : Finset Pt) (a : Pt) : Decidable (descent s a) := by
  unfold descent; infer_instance

private theorem good_of_descent {s : Finset Pt} (a : Pt) (ha : descent s a) : Good s := by
  refine ⟨⟨a, ha.1⟩, ?_⟩
  intro r hr
  have same (n : ℕ) : ∀ p ∈ s, gap a p < n → (r p ↔ r a) := by
    induction n with
    | zero => intro p _ hp; omega
    | succ n ih =>
      intro p hp hn
      rcases ha.2 p hp with rfl | ⟨q, hq, hqs, hlt⟩
      · rfl
      have he := mem_cross.mp hq
      exact Iff.trans ⟨hr _ hp _ hqs he, hr _ hqs _ hp (unitAdj_comm.mp he)⟩
        (ih q hqs (by omega))
  intro p hp h q hq
  exact (same _ _ hq (Nat.lt_succ_self _)).mpr ((same _ _ hp (Nat.lt_succ_self _)).mp h)

private theorem good_shift {s : Finset Pt} (i j : ℕ) (h : Good s) : Good (shift i j s) := by
  obtain ⟨⟨a, ha⟩, h⟩ := h
  have inside (p : Pt) (hp : p ∈ s) : origin i j + p ∈ shift i j s :=
    Finset.mem_image_of_mem _ hp
  refine ⟨⟨_, inside a ha⟩, ?_⟩
  intro r hr p hp hrp q hq
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  refine h (fun z => r (origin i j + z)) ?_ u hu hrp v hv
  intro x hx y hy he
  apply hr _ (inside x hx) _ (inside y hy)
  simpa [UnitAdj] using he

private theorem good_union {s t : Finset Pt} (hs : Good s) (ht : Good t)
    (hp : (s ∩ t).Nonempty) : Good (s ∪ t) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨hps, hpt⟩ := Finset.mem_inter.mp hp
  refine ⟨⟨p, Finset.mem_union_left _ hps⟩, fun r hr => ?_⟩
  have h1 := hs.2 r (fun _ ha _ hb => hr _ (Finset.mem_union_left _ ha)
    _ (Finset.mem_union_left _ hb))
  have h2 := ht.2 r (fun _ ha _ hb => hr _ (Finset.mem_union_right _ ha)
    _ (Finset.mem_union_right _ hb))
  intro u hu hru v hv
  have h := (Finset.mem_union.mp hu).elim (fun h => h1 u h hru p hps)
    (fun h => h2 u h hru p hpt)
  exact (Finset.mem_union.mp hv).elim (h1 p hps h v) (h2 p hpt h v)

private theorem cap_good : Good cap := good_of_descent (0,-9) (by decide +kernel)

private theorem top_good (m n : ℕ) :
    Good ((Finset.range (n+1)).biUnion fun j => shift m j cap) := by
  induction n with
  | zero => simpa using good_shift m 0 cap_good
  | succ n ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert]
    apply good_union (good_shift _ _ cap_good) ih
    let p := origin m (n+1) + (0,-9)
    refine ⟨p, Finset.mem_inter.mpr ⟨?_, Finset.mem_biUnion.mpr ⟨n,
      Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩⟩
    · exact Finset.mem_image.mpr ⟨(0,-9), by decide +kernel, rfl⟩
    · refine Finset.mem_image.mpr ⟨(16,-9), by decide +kernel, ?_⟩
      change origin m n + ((16,-9) : Pt) = p
      ext <;> simp [origin, p]; omega

private theorem anchor1 : Good spine := good_of_descent (0,-3) (by decide +kernel)
private theorem anchor2 : Good (spine ∪ lower) := good_of_descent (0,-12) (by decide +kernel)
private theorem anchor3 : Good (spine ∪ upper) := good_of_descent (0,-3) (by decide +kernel)
private theorem anchor4 : Good (spine ∪ (upper ∪ upperArm)) :=
  good_of_descent (0,-3) (by decide +kernel)

private theorem wire1 : Good stem := good_of_descent (8,-5) (by decide +kernel)
private theorem wire2 : Good (stem ∪ first) := good_of_descent (8,-5) (by decide +kernel)
private theorem wire3 : Good (stem ∪ middle) := good_of_descent (8,-5) (by decide +kernel)
private theorem wire4 : Good (stem ∪ last) := good_of_descent (8,-5) (by decide +kernel)
private theorem wire5 : Good (stem ∪ stemLong) := good_of_descent (8,-5) (by decide +kernel)

private theorem good_fibres (x : Input) (c : Label) : Good (fibres x c) := by
  cases c with
  | root => exact top_good ..
  | bridge i j => exact good_shift _ _ (good_of_descent (0,0) (by decide +kernel))
  | anchor i j =>
    apply good_shift
    unfold anchorPattern
    split
    · unfold extra
      split
      · exact anchor2
      · rw [Finset.union_empty]; exact anchor1
    · unfold extra
      split
      · exact anchor4
      · rw [Finset.union_empty]; exact anchor3
  | left i j =>
    apply good_shift
    unfold leftPattern extra
    split <;> exact good_of_descent (-5,0) (by decide +kernel)
  | right i j =>
    apply good_shift
    unfold rightPattern extra
    split <;> exact good_of_descent (5,0) (by decide +kernel)
  | hub i j =>
    apply good_shift
    unfold hubPattern extra
    split <;> exact good_of_descent (8,0) (by decide +kernel)
  | wire i j =>
    apply good_shift
    unfold wirePattern
    split
    · unfold bottom
      split
      · exact wire2
      split
      · exact wire3
      · exact wire4
    · unfold extra
      split
      · exact wire5
      · rw [Finset.union_empty]; exact wire1

/-- The region of every label is nonempty. -/
theorem nonempty_fibres (x : Input) (c : Label) : (fibres x c).Nonempty := (good_fibres x c).1

/-- The region of every label is connected in the sense of `Board.Floods`. -/
theorem connected_fibres (x : Input) (c : Label) : Floods (fibres x c) := (good_fibres x c).2

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
