/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import MathlibExt.Combinatorics.NoncrossingPartition.ChordSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The geometric test behind the interval decomposition

In strict counterclockwise boundary order, any increasing triple makes a positive
ordinary turn (the library's `direction`, with its arguments reversed in the determinant,
is negative). The two closed chords of four distinct vertices intersect exactly when the
endpoint indices alternate. Thus the geometric matching constraints imply nesting.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.BottleneckMatching
open NoncrossingPartition Cslib.Algorithms.Lean.Geometry
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strict counterclockwise order of an indexed convex polygon.** Different input
indices have different coordinates and every increasing triple has positive signed area
in the usual orientation (negative `direction`). This is a checkable coordinate
hypothesis; it does not assume anything about segment intersections or matchings.

Source: counterclockwise vertices in convex position in M. Savić and M. Stojaković, *Faster
Bottleneck Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2, p. 2](https://arxiv.org/pdf/1602.04922v1#page=2); strict position is used here. -/
def StrictCCW (n : ℕ) (p : ℕ → K × K) :=
  (∀ a ∈ List.range n, ∀ b ∈ List.range n, a < b → p a ≠ p b) ∧
  ∀ a ∈ List.range n, ∀ b ∈ List.range n, ∀ c ∈ List.range n, a < b → b < c →
    direction (p a) (p b) (p c) < 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rot (A B C : K × K) : direction A B C = direction B C A := by
  simp only [direction,cross,Prod.fst_sub,Prod.snd_sub]; ring
omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem flip (A B C : K × K) : direction A B C = -direction A C B := by
  simp only [direction,cross,Prod.fst_sub,Prod.snd_sub]; ring

private theorem signs {n : ℕ} {p : ℕ → K × K} (h : StrictCCW n p) {a b t : ℕ}
    (ab : a < b) (bn : b < n) (tn : t < n) (ta : t ≠ a) (tb : t ≠ b) :
    let z := direction (p a) (p b) (p t)
    z ≠ 0 ∧ (0 < z ↔ a<t ∧ t<b) ∧ (z < 0 ↔ t<a ∨ b<t) := by
  have ccw {i j k : ℕ} (ij : i < j) (jk : j < k) (kn : k < n) :=
    h.2 i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega))
      k (List.mem_range.mpr kn) ij jk
  by_cases x : t < a
  · have neg := ccw x ab bn; rw [rot (p t) (p a) (p b)] at neg
    exact ⟨neg.ne,⟨fun u => (u.asymm neg).elim,fun e => (e.1.asymm x).elim⟩,
      ⟨fun _ => .inl x,fun _ => neg⟩⟩
  by_cases y : b < t
  · have neg := ccw ab y tn
    exact ⟨neg.ne,⟨fun u => (u.asymm neg).elim,fun e => (e.2.asymm y).elim⟩,
      ⟨fun _ => .inr y,fun _ => neg⟩⟩
  have lo : a<t := by omega
  have hi : t<b := by omega
  have neg := ccw lo hi bn
  have pos : 0 < direction (p a) (p b) (p t) := by rw [flip]; linarith
  exact ⟨pos.ne',⟨fun _ => ⟨lo,hi⟩,fun _ => pos⟩,⟨fun v => (pos.asymm v).elim,by omega⟩⟩

/-- **Chord intersection in strict counterclockwise boundary order.** For four distinct
in-range endpoints, each chord indexed from smaller to larger, the closed segments meet
exactly when the indices alternate. The boundary order matters even for four points in
strict convex position.

Source: the geometric separation used in M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1.2, p.
2](https://arxiv.org/pdf/1602.04922v1#page=2); verified using the segment intersection test. -/
theorem chord_intersection_iff {n : ℕ} {p : ℕ → K × K} (h : StrictCCW n p) {a b c d : ℕ}
    (ab : a < b) (bn : b < n) (cd : c < d) (dn : d < n)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    (segment K (p a) (p b) ∩ segment K (p c) (p d)).Nonempty ↔ Alternates a b c d := by
  obtain ⟨z₁,p₁,n₁⟩ := signs h cd dn (ab.trans bn) ac ad
  obtain ⟨z₂,p₂,n₂⟩ := signs h cd dn bn bc bd
  obtain ⟨z₃,p₃,n₃⟩ := signs h ab bn (cd.trans dn) ac.symm bc.symm
  obtain ⟨z₄,p₄,n₄⟩ := signs h ab bn dn ad.symm bd.symm
  rw [← segmentsIntersect_ret_eq_true_iff,segmentsIntersect_ret]
  simp only [decide_eq_false z₁,decide_eq_false z₂,decide_eq_false z₃,decide_eq_false z₄,
    Bool.false_and,Bool.or_false,decide_eq_true_eq,Straddles,p₁,p₂,p₃,p₄,n₁,n₂,n₃,n₄,Alternates]
  omega

/-- **A geometric noncrossing perfect matching on original indices.** A fixed-point-free
mate involution uses every vertex once and the actual segments of distinct forward pairs
are disjoint. Nothing in this predicate prescribes a split or an interval recursion.

Source: the planar bottleneck matching model of M. Savić and M. Stojaković, *Faster Bottleneck
Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016), [§1, p.
1](https://arxiv.org/pdf/1602.04922v1#page=1). -/
def Planar (n : ℕ) (p : ℕ → K × K) (f : ℕ → ℕ) := PairsUp n f ∧
  ∀ a < n, ∀ b < n, a < f a → b < f b → a ≠ b →
    Disjoint (segment K (p a) (p (f a))) (segment K (p b) (p (f b)))

/-- **The geometric and existing nested matching models coincide in convex position.**
Thus minimizing over nested matchings optimizes against every geometric competitor, and
an attaining nested mate map gives genuinely nonintersecting line segments.

Source: convex polygon split in M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2), connected here to
`NoncrossingPartition.IsNCMatching`. -/
theorem planar_iff_nested {n : ℕ} {p : ℕ → K × K} (ccw : StrictCCW n p) (f : ℕ → ℕ) :
    Planar n p f ↔ IsNCMatching n f := by
  rw [isNCMatching_iff_no_alternation]; unfold Planar; apply and_congr_right; intro perfect
  apply forall_congr'; intro a; apply forall_congr'; intro ha; apply forall_congr'; intro c
  apply forall_congr'; intro hc; apply forall_congr'; intro fa; apply forall_congr'; intro fc
  apply forall_congr'; intro ne; obtain ⟨ad,bc,bd⟩ := perfect.distinct_ends ha hc fa fc ne
  rw [Set.disjoint_iff_inter_eq_empty,← Set.not_nonempty_iff_eq_empty,
    chord_intersection_iff ccw fa (perfect.1 a ha) fc (perfect.1 c hc) ne ad bc bd]


omit [IsStrictOrderedRing K] in
private theorem swap_mem {a b z : K × K} :
    z.swap ∈ segment K a.swap b.swap ↔ z ∈ segment K a b := by
  constructor
  · rintro ⟨u,v,hu,hv,e,eq⟩; refine ⟨u,v,hu,hv,e,?_⟩
    apply Prod.ext
    · exact congrArg Prod.snd eq
    · exact congrArg Prod.fst eq
  · rintro ⟨u,v,hu,hv,e,rfl⟩; exact ⟨u,v,hu,hv,e,rfl⟩

omit [IsStrictOrderedRing K] in
private theorem swap_disjoint (a b c d : K × K) :
    Disjoint (segment K a.swap b.swap) (segment K c.swap d.swap) ↔
      Disjoint (segment K a b) (segment K c d) := by
  simp only [Set.disjoint_left]; constructor
  · intro h z za zc; exact h (swap_mem.mpr za) (swap_mem.mpr zc)
  · intro h z za zc; exact h (a := z.swap) (swap_mem.mp (by simpa using za))
      (swap_mem.mp (by simpa using zc))

/-- **Strict boundary order in either orientation.** Swapping the two coordinates reverses
orientation and preserves both intersections and distances. The condition checks the
input order as given; an unordered point cloud is not silently sorted or relabeled.

Source: convex boundary order in M. Savić and M. Stojaković, *Faster Bottleneck Non-crossing
Matchings of Points in Convex Position*, arXiv:1602.04922v1 (2016),
[§1.2](https://arxiv.org/pdf/1602.04922v1#page=2), extended here to accept clockwise lists as
well. -/
def BoundaryOrder (n : ℕ) (p : ℕ → K × K) := StrictCCW n p ∨ StrictCCW n (fun i => (p i).swap)

/-- **Geometric equivalence is independent of clockwise versus counterclockwise order.**
A competitor is checked using disjoint actual segments, with the original vertex IDs.

Source: orientation symmetry of the convex matching problem in M. Savić and M. Stojaković,
*Faster Bottleneck Non-crossing Matchings of Points in Convex Position*, arXiv:1602.04922v1
(2016), [§1.2, p. 2](https://arxiv.org/pdf/1602.04922v1#page=2). -/
theorem planar_iff_of_boundary {n : ℕ} {p : ℕ → K × K} (h : BoundaryOrder n p) (f : ℕ → ℕ) :
    Planar n p f ↔ IsNCMatching n f := by
  rcases h with ccw|cw
  · exact planar_iff_nested ccw f
  · rw [← planar_iff_nested cw]; simp only [Planar,swap_disjoint]

end Cslib.Algorithms.Lean.BottleneckMatching
