/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! # Straightedge stages with a supplied circle -/

@[expose] public section

noncomputable section

namespace CircleStages

open MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted (Plane lineThrough)
open scoped Affine

/-- The four auxiliary points supplied by the adversary, before testing their position.

Source: [Arseniy Akopyan and Roman Fedorov, *Two circles and only a straightedge*
(arXiv:1709.02562v2, §5, p. 9, algorithm preceding Proposition 15, and Remark 16,
p. 10)][akopyanFedorov2019straightedge] (not read; unverified). -/
abbrev Quad := Fin 4 → Plane

/-- **Admissible auxiliary points.** The points are distinct, no three are collinear, and
no two of the six joining segments are parallel. Each pair of indices is taken in increasing
order. There is no condition relative to any marked points or circle.

Source: [Arseniy Akopyan and Roman Fedorov, *Two circles and only a straightedge*
(arXiv:1709.02562v2, §5, p. 9, algorithm preceding Proposition 15, and Remark 16,
p. 10)][akopyanFedorov2019straightedge] (not read; unverified). -/
def admissible (A : Quad) : Prop :=
  Function.Injective A ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → A k ∉ lineThrough (A i) (A j - A i)) ∧
    ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → ¬ (line[ℝ, A i, A j] ∥ line[ℝ, A k, A l])

/-- **Straightedge joins.** All complete lines through two distinct points of a set $M$ in
the plane. The line through $u$ and $v$ has direction $v-u$.

Source: [Arseniy Akopyan and Roman Fedorov, *Two circles and only a straightedge*
(arXiv:1709.02562v2, §5, p. 9, algorithm preceding Proposition 15, and Remark 16,
p. 10)][akopyanFedorov2019straightedge] (not read; unverified). -/
def joins (M : Set Plane) : Set (AffineSubspace ℝ Plane) :=
  {l | ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ (l : Set Plane) = lineThrough u (v - u)}

/-- **Straightedge intersections.** For a collection $L$ of lines and a supplied circle
$\Gamma$ in the plane, take every common point of distinct nonparallel lines of $L$ and every
common point of a line of $L$ with $\Gamma$, including a tangency or both secant points.

Source: [Arseniy Akopyan and Roman Fedorov, *Two circles and only a straightedge*
(arXiv:1709.02562v2, §5, p. 9, algorithm preceding Proposition 15, and Remark 16,
p. 10)][akopyanFedorov2019straightedge] (not read; unverified). -/
def hits (L : Set (AffineSubspace ℝ Plane)) (Γ : Set Plane) : Set Plane :=
  {z | (∃ l ∈ L, ∃ k ∈ L, l ≠ k ∧ ¬ (l ∥ k) ∧ z ∈ l ∧ z ∈ k) ∨
    ∃ l ∈ L, z ∈ l ∧ z ∈ Γ}

/-- **Simultaneous straightedge stages.** Given finite marks $P$, auxiliary points $A$ and the
fixed circle of center $c$ and radius $r$, start with $P$ and the four auxiliary points marked
and no lines. The center is not marked by default. Keep all marks and lines. At each step add
the joins of the old marks and the intersections of old lines with each other and the circle.

Source: [Arseniy Akopyan and Roman Fedorov, *Two circles and only a straightedge*
(arXiv:1709.02562v2, §5, p. 9, algorithm preceding Proposition 15, and Remark 16,
p. 10)][akopyanFedorov2019straightedge] (not read; unverified). -/
def stage (P : Finset Plane) (c : Plane) (r : ℝ) (A : Quad) :
    ℕ → Set Plane × Set (AffineSubspace ℝ Plane)
  | 0 => (↑P ∪ Set.range A, ∅)
  | n + 1 =>
    let S := stage P c r A n
    (S.1 ∪ hits S.2 (Metric.sphere c r), S.2 ∪ joins S.1)

/-- **Straightedge constructibility with a supplied circle.** Given a finite set $P$ of marked
points, a center $c$ and a radius $r$, require $r>0$ and that for every admissible auxiliary
quadruple $A$ the point $a$ occurs among the marks at some finite stage, which may depend on
$A$. The circle is supplied without marking its center. No recognition of $a$ is required.

Source: [Arseniy Akopyan and Roman Fedorov, *Two circles and only a straightedge*
(arXiv:1709.02562v2, §5, p. 9, algorithm preceding Proposition 15, and Remark 16,
p. 10)][akopyanFedorov2019straightedge] (not read; unverified). -/
def constructible (P : Finset Plane) (c : Plane) (r : ℝ) (a : Plane) : Prop :=
  0 < r ∧ ∀ A, admissible A → ∃ n, a ∈ (stage P c r A n).1

/-- **Straightedge stage rules.** For finite marks $P$, a circle of center $c$ and positive
radius $r$ and a target $a$, `lineThrough` gives the carrier of the affine line through the two
endpoints. Admissibility tests distinctness, exclusion of a third point from each line, and
absence of proportional directions for distinct pairs. Joins are the two-point affine spans.
Intersections use distinct nonparallel lines or a line and the distance-$r$ locus about $c$.
The stages start with just $P$ and the auxiliary points and no lines, increase by simultaneous
updates, and add no marks at stage one. Constructibility is membership in the union of the
marked sets for every admissible quadruple.

Source: [Arseniy Akopyan and Roman Fedorov, *Two circles and only a straightedge*
(arXiv:1709.02562v2, §5, p. 9, algorithm preceding Proposition 15, and Remark 16,
p. 10)][akopyanFedorov2019straightedge] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (mem_affineSpan_pair_iff_exists_lineMap_eq,
AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul, Metric.mem_sphere,
monotone_nat_of_le_succ and Set.mem_iUnion)][mathlib-v4-36-0] (not read; unverified). -/
theorem rules (P : Finset Plane) (c : Plane) (r : ℝ) (hr : 0 < r) (a : Plane) :
    (∀ u v : Plane, (line[ℝ, u, v] : Set Plane) = lineThrough u (v - u)) ∧
    (∀ A : Quad, admissible A ↔ Function.Injective A ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → A k ∉ line[ℝ, A i, A j]) ∧
      ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) →
        ¬ ∃ t : ℝˣ, (t : ℝ) • (A l - A k) = A j - A i) ∧
    (∀ M l, l ∈ joins M ↔ ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ l = line[ℝ, u, v]) ∧
    (∀ L z, z ∈ hits L (Metric.sphere c r) ↔
      (∃ l ∈ L, ∃ k ∈ L, l ≠ k ∧ ¬ (l ∥ k) ∧ z ∈ l ∧ z ∈ k) ∨
      ∃ l ∈ L, z ∈ l ∧ dist z c = r) ∧
    (∀ A, stage P c r A 0 = (↑P ∪ Set.range A, ∅)) ∧
    (∀ A n, let S := stage P c r A n
      (stage P c r A (n + 1)).1 = S.1 ∪ hits S.2 (Metric.sphere c r) ∧
      (stage P c r A (n + 1)).2 = S.2 ∪ joins S.1) ∧
    (∀ A, Monotone (stage P c r A)) ∧
    (∀ A, (stage P c r A 1).1 = ↑P ∪ Set.range A) ∧
    (constructible P c r a ↔ ∀ A, admissible A → a ∈ ⋃ n, (stage P c r A n).1) := by
  have hline (u v : Plane) : (line[ℝ, u, v] : Set Plane) = lineThrough u (v - u) := by
    ext z
    rw [AffineSubspace.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact exists_congr fun t => by rw [AffineMap.lineMap_apply_module', add_comm, eq_comm]
  refine ⟨hline, ?_, ?_, fun _ _ => Iff.rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro A
    simp only [admissible, ← hline, AffineSubspace.mem_coe,
      AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul]
    rfl
  · intro M l
    simp only [joins, Set.mem_ofPred_eq, ← hline, AffineSubspace.coe_injective.eq_iff]
  · intro A
    apply monotone_nat_of_le_succ
    intro n
    rw [stage]
    exact ⟨Set.subset_union_left, Set.subset_union_left⟩
  · intro A
    ext z
    simp [stage, hits]
  · simp [constructible, hr]

end CircleStages
