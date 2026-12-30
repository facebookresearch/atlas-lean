/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.Ports

/-!
# Local neighborhood certificates

Within each component the neighborhood of a vertex consists of at most two
independent edges. At a port there is only one edge. No vertex of a wire sees
two boundary vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit

/-- Two local vertices are adjacent if their pair occurs in the gadget's edge list in either
order. -/
def Kind.Next (k : Kind) (x y : ℕ) : Prop := (x, y) ∈ k.edges ∨ (y, x) ∈ k.edges

/-- Each gadget lists edges without repetition, with strictly increasing endpoints below `40`. For
a wire, the larger endpoint is at least `4`. -/
theorem Kind.good (k : Kind) :
    k.edges.Nodup ∧ ∀ p ∈ k.edges, p.1 < p.2 ∧ p.2 < 40 ∧ (k.wire → 4 ≤ p.2) := by
  cases k <;> decide +kernel

/-- Adjacent local vertices have labels below `40`, and in a wire at least one label is at least
`4`. -/
theorem Kind.bounds (k : Kind) {x y : ℕ} (h : k.Next x y) :
    x < 40 ∧ y < 40 ∧ (k.wire → 4 ≤ x ∨ 4 ≤ y) := by
  rcases h with h | h
  · have := k.good.2 (x, y) h
    dsimp only at this
    grind
  · have := k.good.2 (y, x) h
    dsimp only at this
    grind

private def near (k : Kind) (x : ℕ) :=
  k.edges.flatMap fun p => (if p.1 = x then [p.2] else []) ++ (if p.2 = x then [p.1] else [])

private theorem mem_near {k : Kind} {x y : ℕ} (h : k.Next x y) : y ∈ near k x := by
  apply List.mem_flatMap.mpr
  rcases h with h | h
  · exact ⟨(x, y), h, by simp⟩
  · exact ⟨(y, x), h, by simp⟩

private instance instDecidableNext (k : Kind) (x y : ℕ) : Decidable (k.Next x y) := by
  unfold Kind.Next
  infer_instance

private def test (k : Kind) (x y z t : ℕ) :=
  decide (x < 2 * k.ports → y ≠ z → k.Next y z) &&
  (decide (k.wire → y < 4 → z < 4 → y = z) &&
  (decide (y ≠ z → y ≠ t → z ≠ t → k.Next y z ∨ k.Next y t ∨ k.Next z t) &&
    decide (k.Next y z → k.Next y t → z = t)))

set_option maxHeartbeats 4000000 in
-- Enumerate only actual neighbors (at most four), not all possible triples of vertices.
private theorem check (k : Kind) : ∀ x ∈ List.range 40, ∀ y ∈ near k x, ∀ z ∈ near k x,
    (x < 2 * k.ports → y ≠ z → k.Next y z) ∧
    (k.wire → y < 4 → z < 4 → y = z) ∧
    ∀ t ∈ near k x, (y ≠ z → y ≠ t → z ≠ t → k.Next y z ∨ k.Next y t ∨ k.Next z t) ∧
      (k.Next y z → k.Next y t → z = t) := by
  have h : ((List.range 40).all fun x => (near k x).all fun y => (near k x).all fun z =>
      (near k x).all (test k x y z)) = true := by cases k <;> decide +kernel
  simp only [List.all_eq_true, test, Bool.and_eq_true, decide_eq_true_eq] at h
  intro x hx y hy z hz
  have g := h x hx y hy z hz
  exact ⟨(g y hy).1, (g y hy).2.1, fun t ht => (g t ht).2.2⟩

/-- Any two distinct neighbors of a port vertex with index below `2 * k.ports` are adjacent. -/
theorem Kind.dense (k : Kind) {x y z : ℕ} (h : k.Next x y) (g : k.Next x z)
    (ht : x < 2 * k.ports) (hne : y ≠ z) : k.Next y z :=
  (check k x (List.mem_range.mpr (k.bounds h).1) y (mem_near h) z (mem_near g)).1 ht hne

/-- Among any three distinct neighbors of a local vertex, at least two are adjacent. -/
theorem Kind.claw (k : Kind) {x y z t : ℕ} (h : k.Next x y) (g : k.Next x z) (l : k.Next x t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t) : k.Next y z ∨ k.Next y t ∨ k.Next z t :=
  ((check k x (List.mem_range.mpr (k.bounds h).1) y (mem_near h) z (mem_near g)).2.2 t
    (mem_near l)).1 hyz hyt hzt

/-- Two adjacent local vertices have at most one common neighbor. -/
theorem Kind.unique (k : Kind) {x y z t : ℕ} (h : k.Next x y) (g : k.Next x z) (l : k.Next x t)
    (p : k.Next y z) (q : k.Next y t) : z = t :=
  ((check k x (List.mem_range.mpr (k.bounds h).1) y (mem_near h) z (mem_near g)).2.2 t
    (mem_near l)).2 p q

/-- In a wire, each local vertex has at most one neighbor with label below `4`. -/
theorem Kind.separated (k : Kind) {x y z : ℕ} (hw : k.wire) (h : k.Next x y) (g : k.Next x z)
    (hy : y < 4) (hz : z < 4) : y = z :=
  (check k x (List.mem_range.mpr (k.bounds h).1) y (mem_near h) z (mem_near g)).2.1 hw hy hz

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit
