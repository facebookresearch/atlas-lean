/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
# Distances from a point to a compact ultrametric set

## References

* P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
  Proposition 1.26, p. 24.
-/

namespace MetaMathlibExt
open Metric Set Filter Topology
private lemma outside {X : Type*} [MetricSpace X] [IsUltrametricDist X] {s : Set X}
    (hs : IsCompact s) {y : X} (hy : y ∉ s) : ((fun x ↦ dist x y) '' s).Finite := by
  let U (x : X) := ball x (dist x y)
  have cov : s ⊆ ⋃ x ∈ s, U x := by
    intro x hx; refine mem_iUnion₂.mpr ⟨x,hx,?_⟩
    exact mem_ball_self (dist_pos.mpr (fun e ↦ hy (e ▸ hx)))
  obtain ⟨t,_,ft,ht⟩ := hs.elim_finite_subcover_image (fun _ _ ↦ isOpen_ball) cov
  apply (ft.image (fun x ↦ dist x y)).subset
  rintro _ ⟨x,hx,rfl⟩; obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (ht hx)
  refine ⟨z,hz,?_⟩; change dist x z < dist z y at hxz
  change dist z y = dist x y
  rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist x z y hxz.ne,max_eq_right hxz.le]

/-- **The distance spectrum of a compact ultrametric set has no positive accumulation point.**
Let $S$ be a compact subset of an ultrametric space. For a point $y$ outside $S$, the set of
distances from $y$ to points of $S$ is finite. For $y$ in $S$, this set is bounded and no
strictly positive real number is an accumulation point of it.

Source: P. L. Clark, [*Algebraic Number Theory II*](https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf),
Proposition 1.26(a,b), p. 24, gives the two conclusions for compact sets in ultrametric spaces. -/
public theorem compact_ultrametric_distance_spectrum {X : Type*} [MetricSpace X]
    [IsUltrametricDist X] {s : Set X} (hs : IsCompact s) (y : X) :
    let D := (fun x ↦ dist x y) '' s
    (y ∉ s → D.Finite) ∧ (y ∈ s → Bornology.IsBounded D ∧ ∀ r : ℝ, 0 < r → ¬ AccPt r (𝓟 D)) := by
  refine ⟨outside hs,fun _ ↦ ⟨(hs.image (continuous_id.dist continuous_const)).isBounded,?_⟩⟩
  intro r hr hacc
  let T := s ∩ {x | r/2 ≤ dist x y}
  have hT : IsCompact T :=
    hs.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hy : y ∉ T := fun h ↦ by
    have H := h.2; change r/2≤dist y y at H; rw [dist_self] at H; linarith
  let A := (fun x ↦ dist x y) '' T
  have hA : A.Finite := outside hT hy
  have openU : IsOpen ((Ioi (r/2)) ∩ (A \ {r})ᶜ) :=
    isOpen_Ioi.inter (hA.sdiff.isClosed.isOpen_compl)
  have hrU : r ∈ Ioi (r/2) ∩ (A \ {r})ᶜ := ⟨by exact half_lt_self hr,by simp⟩
  obtain ⟨d,⟨hd,⟨x,hx,hxd⟩⟩,hne⟩ := accPt_iff_nhds.mp hacc _ (openU.mem_nhds hrU)
  change dist x y=d at hxd
  have hxy : r/2 ≤ dist x y := by rw [hxd]; exact hd.1.le
  exact hd.2 ⟨⟨x,⟨hx,hxy⟩,hxd⟩,hne⟩

end MetaMathlibExt
