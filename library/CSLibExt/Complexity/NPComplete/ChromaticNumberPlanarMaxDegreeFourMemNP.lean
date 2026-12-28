/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Rat
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum

/-!
# CHROMATIC NUMBER for planar graphs of maximum degree 4 belongs to NP

The certificate contains an ordinary GRAPH COLORING certificate and a list of directed edges.
Each directed edge carries the natural-number positions of its two ends and a port number below 4
at its source. The verifier checks the colouring, that both directions of every edge are listed,
that the positions of a vertex agree and those of different vertices differ, that different
neighbours of a vertex have different ports, and that the segments of different edges meet only at
common ends. Isolated vertices are not listed.

The first part of the file, the namespace `PlanarDrawing`, proves
`PlanarDrawing.exists_nat_drawing`: a finite graph with a crossing-free straight-line drawing in the
real plane has one at points with natural-number coordinates whose binary length is polynomial in
the number of vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour

/-! ### Planar drawings at small natural-number points -/

namespace PlanarDrawing

open Cslib.Algorithms.Lean.Geometry (cross)

section

/-! #### Triangulated drawings and their balanced positions

A position of the vertices of a triangulated drawing is balanced when each inner vertex is a
positive combination of its neighbours. `DrawnTriangulation.face_pos_of_isBalanced`: in a balanced
position in general position with a counterclockwise outer triangle, all bounded faces are
counterclockwise.

The statements and proofs below are derived here.
-/

/-- Twice the signed area of a triangle, positive for a counterclockwise one. -/
private noncomputable def turn (a b c : ℝ × ℝ) : ℝ := cross (b - a) (c - a)

/-- The signed area is invariant under rotating the vertices. -/
private theorem turn_rotate (a b c : ℝ × ℝ) : turn b c a = turn a b c := by
  simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring

/-- Exchanging the last two vertices changes the sign of the signed area. -/
private theorem turn_swap (a b c : ℝ × ℝ) : turn a c b = - turn a b c := by
  simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring

section Balance

open Finset

/-- Euclidean length. -/
private noncomputable def len (a : ℝ × ℝ) : ℝ := Real.sqrt (a.1 ^ 2 + a.2 ^ 2)

/-- The square of the length. -/
private theorem len_sq (a : ℝ × ℝ) : len a ^ 2 = a.1 ^ 2 + a.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Lengths are nonnegative. -/
private theorem len_nonneg (a : ℝ × ℝ) : 0 ≤ len a := Real.sqrt_nonneg _

/-- The tangent of half the angle from `a` to `b`. -/
private noncomputable def half (a b : ℝ × ℝ) : ℝ :=
  (len a * len b - (a.1 * b.1 + a.2 * b.2)) / cross a b

/-- The half-angle tangent is positive for a counterclockwise turn of less than a half circle. -/
private theorem half_pos {a b : ℝ × ℝ} (h : 0 < cross a b) : 0 < half a b := by
  apply div_pos _ h
  have h1 := mul_nonneg (len_nonneg a) (len_nonneg b)
  have h2 : (len a * len b) ^ 2 = (a.1 * b.1 + a.2 * b.2) ^ 2 + cross a b ^ 2 := by
    rw [mul_pow, len_sq, len_sq]; unfold cross; ring
  have h3 := pow_pos h 2
  nlinarith

/-- The first of two vectors with positive cross product is nonzero. -/
private theorem len_pos_left {a b : ℝ × ℝ} (h : 0 < cross a b) : 0 < len a := by
  apply Real.sqrt_pos.mpr
  by_contra hn
  have h1 : a.1 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2]
  have h2 : a.2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2]
  simp [cross, h1, h2] at h

/-- The second of two vectors with positive cross product is nonzero. -/
private theorem len_pos_right {a b : ℝ × ℝ} (h : 0 < cross a b) : 0 < len b := by
  apply Real.sqrt_pos.mpr
  by_contra hn
  have h1 : b.1 = 0 := by nlinarith [sq_nonneg b.1, sq_nonneg b.2]
  have h2 : b.2 = 0 := by nlinarith [sq_nonneg b.1, sq_nonneg b.2]
  simp [cross, h1, h2] at h

/-- The sum of two unit vectors, scaled by the half-angle tangent, is a rotated difference. -/
private theorem half_identity {a b : ℝ × ℝ} (h : 0 < cross a b) :
    half a b * (a.1 / len a + b.1 / len b) = b.2 / len b - a.2 / len a ∧
      half a b * (a.2 / len a + b.2 / len b) = a.1 / len a - b.1 / len b := by
  have ha := (len_pos_left h).ne'
  have hb := (len_pos_right h).ne'
  have ha2 := len_sq a
  have hb2 := len_sq b
  have hc := h.ne'
  unfold half
  constructor
  · rw [div_mul_eq_mul_div, div_eq_iff hc]
    field_simp
    unfold cross
    linear_combination (len b * a.1 * 0 + len b * b.1) * ha2 + (len a * a.1) * hb2
  · rw [div_mul_eq_mul_div, div_eq_iff hc]
    field_simp
    unfold cross
    linear_combination (len b * b.2) * ha2 + (len a * a.2) * hb2

/-- Plane vectors that turn counterclockwise along a permutation, by less than a half circle at each
step, have a linear relation with positive coefficients. -/
private theorem exists_pos_relation {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (z : ι → ℝ × ℝ)
    (h : ∀ i, 0 < cross (z i) (z (σ i))) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i * (z i).1 = 0 ∧ ∑ i, c i * (z i).2 = 0 := by
  let t (i : ι) := half (z i) (z (σ i))
  have ht (i : ι) : 0 < t i := half_pos (h i)
  have hl (i : ι) : 0 < len (z i) := len_pos_left (h i)
  have key (g : ι → ℝ) : ∑ i, (t i + t (σ.symm i)) / len (z i) * g i =
      ∑ i, t i * (g i / len (z i) + g (σ i) / len (z (σ i))) := by
    have h2 : ∑ i, t (σ.symm i) * (g i / len (z i)) = ∑ i, t i * (g (σ i) / len (z (σ i))) := by
      rw [← Equiv.sum_comp σ]; simp
    simp only [mul_add, sum_add_distrib, ← h2]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨fun i => (t i + t (σ.symm i)) / len (z i),
    fun i => div_pos (add_pos (ht _) (ht _)) (hl i), ?_, ?_⟩
  · rw [key fun i => (z i).1, sum_congr rfl fun i _ => (half_identity (h i)).1, sum_sub_distrib,
      Equiv.sum_comp σ fun i => (z i).2 / len (z i), sub_self]
  · rw [key fun i => (z i).2, sum_congr rfl fun i _ => (half_identity (h i)).2, sum_sub_distrib,
      Equiv.sum_comp σ fun i => (z i).1 / len (z i), sub_self]

end Balance

/-- **A straight-line drawing whose faces are triangles.** The outer boundary is the triangle on the
three corners, the bounded faces are listed counterclockwise with every choice of the first vertex,
an edge has at most one face on each side, and an edge with an inner end has one on both sides.
The last field says that the faces are connected through common edges: a property of listed faces
that passes across edges, and holds for one face, holds for some face at every inner vertex. -/
private structure DrawnTriangulation (V : Type*) where
  /-- Two vertices are joined by an edge. -/
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  irrefl : ∀ {a}, ¬ adj a a
  /-- The vertices are, in counterclockwise order, those of a bounded face. -/
  face : V → V → V → Prop
  /-- The vertex is not a corner of the outer triangle. -/
  inner : V → Prop
  /-- The position of a vertex. -/
  point : V → ℝ × ℝ
  face_rotate : ∀ {a b c}, face a b c → face b c a
  face_adj : ∀ {a b c}, face a b c → adj a b
  face_pos : ∀ {a b c}, face a b c → 0 < turn (point a) (point b) (point c)
  face_unique : ∀ {a b c d}, face a b c → face a b d → c = d
  exists_face : ∀ {a b}, adj a b → inner a ∨ inner b → ∃ c, face a b c
  exists_adj : ∀ {v}, inner v → ∃ u, adj v u
  /-- The corners of the outer triangle, in counterclockwise order. -/
  corner : Fin 3 → V
  corner_injective : Function.Injective corner
  inner_iff : ∀ {v}, inner v ↔ ∀ k, v ≠ corner k
  exists_corner_face : ∀ k, ∃ c, face (corner k) (corner (k + 1)) c
  not_corner_face : ∀ k c, ¬ face (corner (k + 1)) (corner k) c
  face_connected : ∀ P : V → V → V → Prop, (∀ {a b c}, P a b c → P b c a) →
    (∀ {u v w w'}, face u v w → face v u w' → P u v w → P v u w') →
    ∀ {a b c}, face a b c → P a b c → ∀ {v}, inner v → ∃ u w, face v u w ∧ P v u w

namespace DrawnTriangulation

variable {V : Type*} (M : DrawnTriangulation V)

/-- The neighbours of a vertex. -/
private abbrev Neighbor (v : V) := {u : V // M.adj v u}

variable {M}

/-- The first and last vertices of a face are adjacent. -/
private theorem face_adj_last {a b c : V} (h : M.face a b c) : M.adj a c :=
  M.symm (M.face_adj (M.face_rotate (M.face_rotate h)))

/-- The first two vertices of a face are different. -/
private theorem face_ne {a b c : V} (h : M.face a b c) : a ≠ b := by
  rintro rfl
  simpa [turn, cross] using M.face_pos h

/-- The neighbour of an inner vertex `v` that follows `u` in counterclockwise order. -/
private noncomputable def next {v : V} (hv : M.inner v) (u : M.Neighbor v) : M.Neighbor v :=
  ⟨(M.exists_face u.2 (Or.inl hv)).choose,
      face_adj_last (M.exists_face u.2 (Or.inl hv)).choose_spec⟩

/-- A neighbour and the next one span a face with the vertex. -/
private theorem face_next {v : V} (hv : M.inner v) (u : M.Neighbor v) : M.face v u (next hv u) :=
  (M.exists_face u.2 (Or.inl hv)).choose_spec

/-- Different neighbours of an inner vertex have different successors. -/
private theorem next_injective {v : V} (hv : M.inner v) : Function.Injective (next hv) := by
  intro u w h
  have h1 := M.face_rotate (M.face_rotate (face_next hv u))
  have h2 := M.face_rotate (M.face_rotate (face_next hv w))
  rw [h] at h1
  exact Subtype.ext (M.face_unique h1 h2)

variable [Finite V]

/-- The permutation of the neighbours of an inner vertex in counterclockwise order. -/
private noncomputable def rotation {v : V} (hv : M.inner v) : Equiv.Perm (M.Neighbor v) :=
  Equiv.ofBijective (next hv) (Finite.injective_iff_bijective.mp (next_injective hv))

/-- A neighbour and its image under the rotation span a face with the vertex. -/
private theorem face_rotation {v : V} (hv : M.inner v) (u : M.Neighbor v) :
    M.face v u (rotation hv u) :=
  face_next hv u

/-- The rotation moves every neighbour. -/
private theorem rotation_ne {v : V} (hv : M.inner v) (u : M.Neighbor v) : rotation hv u ≠ u := by
  intro h
  exact face_ne (M.face_rotate (face_rotation hv u)) (congrArg Subtype.val h).symm

/-- A set of neighbours is invariant under the rotation at `v`. -/
private def RotationInvariant {v : V} (hv : M.inner v) (S : Set (M.Neighbor v)) : Prop :=
  ∀ u, u ∈ S ↔ rotation hv u ∈ S

/-- The vectors from `v` to an invariant set of neighbours have a positive linear relation. -/
private theorem RotationInvariant.exists_relation {v : V} {hv : M.inner v} {S : Set (M.Neighbor v)}
    (hS : RotationInvariant hv S) :
    ∃ c : S → ℝ, (∀ i, 0 < c i) ∧ ∃ (_ : Fintype S),
      ∑ i, c i * ((M.point i.1.1).1 - (M.point v).1) = 0 ∧
      ∑ i, c i * ((M.point i.1.1).2 - (M.point v).2) = 0 := by
  classical
  let : Fintype S := Fintype.ofFinite _
  obtain ⟨c, hc, h1, h2⟩ := exists_pos_relation ((rotation hv).subtypePerm fun u =>
      hS u |>.symm)
    (fun i : S => M.point i.1.1 - M.point v) fun i => M.face_pos (face_rotation hv i.1)
  exact ⟨c, hc, inferInstance, h1, h2⟩

/-- The neighbours `u` such that `u` and its successor lie on different sides of `v` for the height
`h`. -/
private def signChanges {v : V} (hv : M.inner v) (h : V → ℝ) : Set (M.Neighbor v) :=
  {u | h v < h u ↔ ¬ h v < h (rotation hv u)}

/-- The rotation at `v` is transitive on the neighbours of `v`. -/
private def Linked {v : V} (hv : M.inner v) : Prop :=
  ∀ S : Set (M.Neighbor v), RotationInvariant hv S → S.Nonempty → S = Set.univ

/-- An invariant set each of whose nonempty invariant subsets meets both sides of `v` has at least
two sign changes. -/
private theorem two_le_signChanges {v : V} (hv : M.inner v) (h : V → ℝ) (S : Set (M.Neighbor v))
    (hS : RotationInvariant hv S)
    (link : ∀ T ⊆ S, RotationInvariant hv T → T.Nonempty → ∃ u ∈ T, ¬ h v < h u)
    (link' : ∀ T ⊆ S, RotationInvariant hv T → T.Nonempty → ∃ u ∈ T, h v < h u) (hne : S.Nonempty) :
    2 ≤ (S ∩ signChanges hv h).ncard := by
  classical
  have inv_of (T : Set (M.Neighbor v)) (hT : ∀ u ∈ T, rotation hv u ∈ T) :
      RotationInvariant hv T := by
    intro u
    refine ⟨hT u, fun hu => ?_⟩
    have hb := ((Set.toFinite T).injOn_iff_bijOn_of_mapsTo hT).mp (rotation hv).injective.injOn
    obtain ⟨w, hw, he⟩ := hb.surjOn hu
    exact (rotation hv).injective he ▸ hw
  obtain ⟨p, hp, hpp⟩ := link' S subset_rfl hS hne
  obtain ⟨q, hq, hqq⟩ := link S subset_rfl hS hne
  have up : ∃ u ∈ S, h v < h u ∧ ¬ h v < h (rotation hv u) := by
    by_contra! hc
    have ht : RotationInvariant hv {u | u ∈ S ∧ h v < h u} := inv_of _ fun u hu =>
        ⟨(hS u).mp hu.1, hc u hu.1 hu.2⟩
    obtain ⟨u, hu, hn⟩ := link _ (fun _ hu => (show _ ∧ _ from hu).1) ht ⟨p, hp, hpp⟩
    exact hn hu.2
  have dn : ∃ u ∈ S, ¬ h v < h u ∧ h v < h (rotation hv u) := by
    by_contra! hc
    have ht : RotationInvariant hv {u | u ∈ S ∧ ¬ h v < h u} :=
      inv_of _ fun u hu => ⟨(hS u).mp hu.1, not_lt.mpr (hc u hu.1 (not_lt.mp hu.2))⟩
    obtain ⟨u, hu, hn⟩ := link' _ (fun _ hu => (show _ ∧ _ from hu).1) ht ⟨q, hq, hqq⟩
    exact hu.2 hn
  obtain ⟨a, ha, h1, h2⟩ := up
  obtain ⟨b, hb, h3, h4⟩ := dn
  have hab : a ≠ b := fun e => h3 (e ▸ h1)
  rw [← Set.ncard_pair hab]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro u (rfl | rfl)
  · exact ⟨ha, iff_of_true h1 h2⟩
  · exact ⟨hb, iff_of_false h3 (not_not.mpr h4)⟩

/-- The bounded faces, each listed with all three choices of its first vertex. -/
private def faceTriples (M : DrawnTriangulation V) : Set (V × V × V) :=
  {p | M.face p.1 p.2.1 p.2.2}

/-- The height of the first vertex lies between those of the other two. -/
private def FirstBetween (h : V → ℝ) (p : V × V × V) : Prop := h p.1 < h p.2.1 ↔ ¬ h p.1 < h p.2.2

/-- For an injective height, at most a third of the listed faces have their first vertex in between.
-/
private theorem three_mul_firstBetween_le {h : V → ℝ} (hh : Function.Injective h) :
    3 * (M.faceTriples ∩ {p | FirstBetween h p}).ncard ≤ M.faceTriples.ncard := by
  classical
  let r : V × V × V ≃ V × V × V :=
    ⟨fun p => (p.2.1, p.2.2, p.1), fun p => (p.2.2, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩
  have hr (p) : p ∈ M.faceTriples ↔ r p ∈ M.faceTriples :=
      ⟨M.face_rotate, fun h => M.face_rotate (M.face_rotate h)⟩
  have hne {p} (hp : p ∈ M.faceTriples) : h p.1 ≠ h p.2.1 ∧ h p.2.1 ≠ h p.2.2 ∧ h p.2.2 ≠ h p.1 :=
    ⟨hh.ne (face_ne hp), hh.ne (face_ne (M.face_rotate hp)),
        hh.ne (face_ne (M.face_rotate (M.face_rotate hp)))⟩
  let S (k : ℕ) : Set (V × V × V) := M.faceTriples ∩ {p | FirstBetween h (r^[k] p)}
  have hS (k) : (S (k + 1)).ncard = (S k).ncard := by
    have : S (k + 1) = r ⁻¹' S k := by
      ext p
      simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hr p,
        Function.iterate_succ_apply]
    rw [this]
    exact Set.ncard_preimage_of_injective_subset_range r.injective (by simp)
  have h01 : Disjoint (S 0) (S 1) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, h0⟩ ⟨-, h1⟩
    obtain ⟨a, b, c⟩ := hne hp
    simp only [FirstBetween, Set.mem_ofPred_eq, Function.iterate_zero, id, Function.iterate_one, r,
      Equiv.coe_fn_mk] at h0 h1
    grind
  have h2 : Disjoint (S 0 ∪ S 1) (S 2) := by
    rw [Set.disjoint_left]
    rintro p (⟨hp, h0⟩ | ⟨hp, h0⟩) ⟨-, h1⟩ <;> obtain ⟨a, b, c⟩ := hne hp <;>
    simp only [FirstBetween, Set.mem_ofPred_eq, Function.iterate_zero, id,
      Function.iterate_succ_apply, r, Equiv.coe_fn_mk] at h0 h1 <;> grind
  calc
    _ = (S 0 ∪ S 1 ∪ S 2).ncard := by
      rw [Set.ncard_union_eq h2, Set.ncard_union_eq h01, hS 1, hS 0]
      simp only [S, Function.iterate_zero, id]
      omega
    _ ≤ _ := Set.ncard_le_ncard (by
      rintro p ((h | h) | h) <;> exact h.1) (Set.toFinite _)

/-- All sign changes at inner vertices come from faces whose first vertex is in between. -/
private theorem sum_signChanges_le [Fintype {v // M.inner v}] {h : V → ℝ} :
    ∑ v : {v // M.inner v}, (signChanges v.2 h).ncard ≤
        (M.faceTriples ∩ {p | FirstBetween h p}).ncard := by
  classical
  have e : ∑ v : {v // M.inner v}, (signChanges v.2 h).ncard =
      Nat.card (Σ v : {v // M.inner v}, signChanges v.2 h) := by
    rw [Nat.card_sigma]; rfl
  rw [e, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective
    (fun p => ⟨(p.1.1, p.2.1.1, (rotation p.1.2 p.2.1).1), face_rotation p.1.2 p.2.1, p.2.2⟩) ?_
  rintro ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ ⟨⟨w, hw⟩, ⟨z, hz⟩⟩ he
  have h1 : v = w := congrArg (fun p => p.1.1) he
  have h2 : u.1 = z.1 := congrArg (fun p => p.1.2.1) he
  subst h1
  cases Subtype.ext h2
  rfl

/-- If the number of faces is at most `2 i + 1` for `i` inner vertices, and each inner vertex has at
least two sign changes, then none has more than three. -/
private theorem signChanges_le_three (hc : M.faceTriples.ncard ≤
    3 * (2 * Nat.card {v // M.inner v} + 1)) {h : V → ℝ}
    (hh : Function.Injective h) (h2 : ∀ {v} (hv : M.inner v), 2 ≤ (signChanges hv h).ncard)
    {v : V} (hv : M.inner v) : (signChanges hv h).ncard ≤ 3 := by
  classical
  let : Fintype {v // M.inner v} := Fintype.ofFinite _
  have h3 := three_mul_firstBetween_le (M := M) hh
  have hs := sum_signChanges_le (M := M) (h := h)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v, hv⟩ : {v // M.inner v}))] at hs
  have hl := Finset.card_nsmul_le_sum (Finset.univ.erase (⟨v, hv⟩ : {v // M.inner v}))
    (fun v => (signChanges v.2 h).ncard) 2 fun w _ => h2 w.2
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul] at hl
  rw [Nat.card_eq_fintype_card] at hc
  have : 0 < Fintype.card {v // M.inner v} := Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  simp only at hs hl
  omega

/-- A vanishing combination with positive coefficients has terms of both signs. -/
private theorem exists_not_gt_and_gt {ι : Type*} [Fintype ι] {c h : ι → ℝ} {t : ℝ}
    (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i * (h i - t) = 0) (hh : ∀ i, h i ≠ t) [Nonempty ι] :
    (∃ i, ¬ t < h i) ∧ ∃ i, t < h i := by
  constructor
  · by_contra! hn
    exact (Finset.sum_pos (fun i _ => mul_pos (hc i) (sub_pos.mpr (hn i)))
      Finset.univ_nonempty).ne' hs
  · by_contra! hn
    exact (Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hc i)
      (sub_neg.mpr (lt_of_le_of_ne (hn i) (hh i)))) Finset.univ_nonempty).ne hs

/-- A nonempty invariant set of neighbours has members to the left and to the right of `v`. -/
private theorem RotationInvariant.exists_sides {v : V} {hv : M.inner v} {S : Set (M.Neighbor v)}
    (hS : RotationInvariant hv S) (hne : S.Nonempty)
    (hx : Function.Injective fun v => (M.point v).1) :
    (∃ u ∈ S, ¬ (M.point v).1 < (M.point u).1) ∧ ∃ u ∈ S, (M.point v).1 < (M.point u).1 := by
  obtain ⟨c, hc, hf, h, -⟩ := hS.exists_relation
  have : Nonempty S := hne.to_subtype
  obtain ⟨⟨a, ha⟩, b, hb⟩ := exists_not_gt_and_gt (h := fun i : S => (M.point i.1.1).1) hc h
    fun i => hx.ne (face_ne (face_rotation hv i.1)).symm
  exact ⟨⟨a, a.2, ha⟩, b, b.2, hb⟩

/-- There are at most `2 i + 1` bounded faces, where `i` is the number of inner vertices;
`faceTriples` lists each face three times. -/
private def EulerBound (M : DrawnTriangulation V) : Prop :=
  M.faceTriples.ncard ≤ 3 * (2 * Nat.card {v // M.inner v} + 1)

/-- The rotation at each inner vertex is transitive. -/
private theorem linked_of_eulerBound (hc : M.EulerBound) (hx : Function.Injective fun v =>
    (M.point v).1) {v : V}
    (hv : M.inner v) : Linked hv := by
  intro S hS hne
  by_contra hn
  have h2 {w : V} (hw : M.inner w) (T : Set (M.Neighbor w)) (hT : RotationInvariant hw T)
      (ht : T.Nonempty) :
      2 ≤ (T ∩ signChanges hw fun v => (M.point v).1).ncard :=
    two_le_signChanges hw _ T hT (fun U _ hU hu => (hU.exists_sides hu hx).1) (fun U _ hU hu =>
        (hU.exists_sides hu hx).2) ht
  have hc' : RotationInvariant hv Sᶜ := fun u => (hS u).not
  have h3 := signChanges_le_three hc hx (fun {w} hw => by
    obtain ⟨u, hu⟩ := M.exists_adj hw
    simpa using h2 hw Set.univ (fun _ => by simp) ⟨⟨u, hu⟩, trivial⟩) hv
  have h4 := h2 hv S hS hne
  have h5 := h2 hv Sᶜ hc' (Set.nonempty_compl.mpr hn)
  have h6 := Set.ncard_union_eq (s := S ∩ signChanges hv fun v => (M.point v).1)
    (t := Sᶜ ∩ signChanges hv fun v => (M.point v).1)
    (Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left disjoint_compl_right)
  rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter] at h6
  omega

/-- Each inner vertex is placed at a combination of its neighbours with positive coefficients. -/
private def IsBalanced (M : DrawnTriangulation V) (g : V → ℝ × ℝ) : Prop :=
  ∀ {v}, M.inner v → ∃ (_ : Fintype (M.Neighbor v))
  (c : M.Neighbor v → ℝ), (∀ u, 0 < c u) ∧ ∑ u, c u * ((g u).1 - (g v).1) = 0 ∧
    ∑ u, c u * ((g u).2 - (g v).2) = 0

/-- In a balanced position each inner vertex has at least two sign changes for an injective linear
height. -/
private theorem IsBalanced.le_ncard_signChanges {g : V → ℝ × ℝ} (hg : M.IsBalanced g)
    (hl : ∀ {v} (hv : M.inner v), Linked hv)
    (a b : ℝ) (hh : Function.Injective fun v => a * (g v).1 + b * (g v).2) {v : V}
    (hv : M.inner v) : 2 ≤ (signChanges hv fun v => a * (g v).1 + b * (g v).2).ncard := by
  obtain ⟨hf, c, hc, h1, h2⟩ := hg hv
  obtain ⟨u, hu⟩ := M.exists_adj hv
  have : Nonempty (M.Neighbor v) := ⟨⟨u, hu⟩⟩
  have hs : ∑ u : M.Neighbor v, c u * ((a * (g u).1 + b * (g u).2) - (a * (g v).1 + b * (g v).2)) =
      0 := by
    have := congrArg₂ (fun s t => a * s + b * t) h1 h2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_zero, add_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hb := exists_not_gt_and_gt (h := fun u : M.Neighbor v => a * (g u).1 + b * (g u).2) hc hs
    fun i => hh.ne (face_ne (face_rotation hv i)).symm
  have := two_le_signChanges hv (fun v => a * (g v).1 + b * (g v).2) Set.univ (fun _ => by simp)
    (fun T _ hT ht => by rw [hl hv T hT ht]; simpa using hb.1)
    (fun T _ hT ht => by rw [hl hv T hT ht]; simpa using hb.2) ⟨⟨u, hu⟩, trivial⟩
  simpa using this

/-- No three of the points are on a line. -/
private def NoThreeCollinear (g : V → ℝ × ℝ) : Prop :=
  ∀ {a b c}, a ≠ b → b ≠ c → a ≠ c → turn (g a) (g b) (g c) ≠ 0

omit [Finite V] in
/-- Points in general position are different, if there are at least three of them. -/
private theorem NoThreeCollinear.inj {g : V → ℝ × ℝ} (hg : NoThreeCollinear g)
    (hV : ∀ a b : V, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c) :
    Function.Injective g := by
  intro a b h
  by_contra hn
  obtain ⟨c, hac, hbc⟩ := hV a b hn
  exact hg hn hbc hac (by simp [turn, cross, h])

open Filter Topology in
/-- Two injective linear heights that order all points relative to `v` as the line through `v` and
`u` separates them, and that place `u` on different sides of `v`. -/
private theorem exists_tilted_functionals {g : V → ℝ × ℝ} (hg : NoThreeCollinear g)
    (hi : Function.Injective g) {v u : V} (hvu : v ≠ u) :
    ∃ a b a' b' : ℝ, (Function.Injective fun p => a * (g p).1 + b * (g p).2) ∧
      (Function.Injective fun p => a' * (g p).1 + b' * (g p).2) ∧
      a * (g v).1 + b * (g v).2 < a * (g u).1 + b * (g u).2 ∧
      ¬ a' * (g v).1 + b' * (g v).2 < a' * (g u).1 + b' * (g u).2 ∧
      ∀ p, p ≠ v → p ≠ u →
        (a * (g v).1 + b * (g v).2 < a * (g p).1 + b * (g p).2 ↔ 0 < turn (g v) (g u) (g p)) ∧
        (a' * (g v).1 + b' * (g v).2 < a' * (g p).1 + b' * (g p).2 ↔ 0 < turn (g v) (g u)
            (g p)) := by
  let d := g u - g v
  let L (e : ℝ) (p : ℝ × ℝ) := (-d.2 + e * d.1) * p.1 + (d.1 + e * d.2) * p.2
  have hd : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    have hne : d ≠ 0 := sub_ne_zero.mpr (hi.ne hvu.symm)
    by_contra hn
    have := not_lt.mp hn
    exact hne (Prod.ext
      ((pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg d.1, sq_nonneg d.2]))
      ((pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg d.1, sq_nonneg d.2])))
  have cont (p : ℝ × ℝ) : Continuous fun e => L e p := by fun_prop
  have E1 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ p q : V, p ≠ q → L e (g p) ≠ L e (g q) := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun q => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ h => (h hpq).elim
    by_cases h0 : L 0 (g p) = L 0 (g q)
    · filter_upwards [self_mem_nhdsWithin] with e he _ h
      have hs : g p ≠ g q := hi.ne hpq
      simp only [L, zero_mul, add_zero] at h0 h
      have h1 : d.1 * ((g p).1 - (g q).1) + d.2 * ((g p).2 - (g q).2) = 0 := by
        apply mul_left_cancel₀ (show e ≠ 0 from he); linear_combination h - h0
      have h2 : -d.2 * ((g p).1 - (g q).1) + d.1 * ((g p).2 - (g q).2) = 0 := by
        linear_combination h0
      apply hs
      refine Prod.ext (sub_eq_zero.mp (mul_left_cancel₀ hd.ne' ?_))
        (sub_eq_zero.mp (mul_left_cancel₀ hd.ne' ?_))
      · linear_combination d.1 * h1 - d.2 * h2
      · linear_combination d.2 * h1 + d.1 * h2
    · have := (((cont (g p)).sub (cont (g q))).tendsto 0).eventually_ne (sub_ne_zero.mpr h0)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with e he _ h
      exact he (sub_eq_zero.mpr h)
  have T0 (p : V) : L 0 (g p) - L 0 (g v) = turn (g v) (g u) (g p) := by
    simp only [L, d, turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have E2 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ p : V, p ≠ v → p ≠ u →
      (L e (g v) < L e (g p) ↔ 0 < turn (g v) (g u) (g p)) := by
    refine Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.mpr fun p => ?_)
    by_cases hp : p ≠ v ∧ p ≠ u
    · have ht := hg hvu hp.2.symm hp.1.symm
      have hc := ((cont (g p)).sub (cont (g v))).tendsto 0
      rcases lt_or_gt_of_ne ht with h | h
      · filter_upwards [hc.eventually_lt_const (show L 0 (g p) - L 0 (g v) < 0 by rw [T0]; exact h)]
          with e he _ _
        exact iff_of_false (not_lt.mpr (sub_neg.mp he).le) (not_lt.mpr h.le)
      · filter_upwards [hc.eventually_const_lt (show 0 < L 0 (g p) - L 0 (g v) by rw [T0]; exact h)]
          with e he _ _
        exact iff_of_true (sub_pos.mp he) h
    · exact Eventually.of_forall fun _ h1 h2 => (hp ⟨h1, h2⟩).elim
  have hu (e : ℝ) : L e (g u) - L e (g v) = e * (d.1 ^ 2 + d.2 ^ 2) := by
    simp only [L, d, Prod.fst_sub, Prod.snd_sub]; ring
  obtain ⟨e, ⟨he, he1⟩, he2⟩ := (((E1.and E2).filter_mono
    (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx)).and
      self_mem_nhdsWithin).exists
  obtain ⟨e', ⟨he', he1'⟩, he2'⟩ := (((E1.and E2).filter_mono
    (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Iio (0 : ℝ)) => ne_of_lt hx)).and
      self_mem_nhdsWithin).exists
  refine ⟨_, _, _, _, fun p q h => by_contra fun hn => he p q hn h,
    fun p q h => by_contra fun hn => he' p q hn h, ?_, ?_, fun p h1 h2 =>
        ⟨he1 p h1 h2, he1' p h1 h2⟩⟩
  · exact sub_pos.mp ((hu e).symm ▸ mul_pos he2 hd)
  · exact not_lt.mpr (sub_neg.mp ((hu e').symm ▸ mul_neg_of_neg_of_pos he2' hd)).le

/-- Two consecutive faces at an inner vertex have the same orientation in a balanced position. -/
private theorem turn_pos_iff_next (hc : M.EulerBound) (hl : ∀ {v} (hv : M.inner v), Linked hv)
    {g : V → ℝ × ℝ}
    (hg : M.IsBalanced g) (hp : NoThreeCollinear g) (hi : Function.Injective g) {v : V}
    (hv : M.inner v) (w : M.Neighbor v) :
    0 < turn (g v) (g w) (g (rotation hv w)) ↔
      0 < turn (g v) (g (rotation hv w)) (g (rotation hv (rotation hv w))) := by
  have hne (z : M.Neighbor v) : v ≠ z.1 := face_ne (face_rotation hv z)
  set u := rotation hv w with hu
  set z := rotation hv u with hz
  have hwu : w ≠ u := (rotation_ne hv w).symm
  have huz : u ≠ z := (rotation_ne hv u).symm
  obtain ⟨a, b, a', b', h1, h2, h3, h4, h5⟩ := exists_tilted_functionals hp hi (hne u)
  have j1 := signChanges_le_three hc h1 (fun hv => hg.le_ncard_signChanges hl a b h1 hv) hv
  have j2 := signChanges_le_three hc h2 (fun hv => hg.le_ncard_signChanges hl a' b' h2 hv) hv
  have k1 := hg.le_ncard_signChanges hl a b h1 hv
  have k2 := hg.le_ncard_signChanges hl a' b' h2 hv
  by_contra hn
  have hs : 0 < turn (g v) (g u) (g w) ↔ 0 < turn (g v) (g u) (g z) := by
    have : turn (g v) (g w) (g u) ≠ 0 := hp (hne w) (Subtype.coe_injective.ne hwu) (hne u)
    rw [turn_swap] at this hn
    grind
  have side (x : M.Neighbor v) (hx : x ≠ u) := h5 x (hne x).symm (Subtype.coe_injective.ne hx)
  have same (x : M.Neighbor v) (hx : x ≠ u) (hx' : x ≠ w) :
      x ∈ (signChanges hv fun v => a * (g v).1 + b * (g v).2) ↔
        x ∈ (signChanges hv fun v => a' * (g v).1 + b' * (g v).2) := by
    have hx'' : rotation hv x ≠ u := fun h => hx' ((rotation hv).injective h)
    simp only [signChanges, Set.mem_ofPred_eq, side x hx, side _ hx'']
  have big {J K : Set (M.Neighbor v)} (h : ∀ x, x ≠ u → x ≠ w → (x ∈ J ↔ x ∈ K)) (hJ : 2 ≤ J.ncard)
      (hK : K.ncard ≤ 3) (n1 : u ∉ J) (n2 : w ∉ J) (m1 : u ∈ K) (m2 : w ∈ K) : False := by
    have hsub : J ∪ {u, w} ⊆ K := by
      rintro x (hx | rfl | rfl)
      · exact (h x (fun e => n1 (e ▸ hx)) (fun e => n2 (e ▸ hx))).mp hx
      · exact m1
      · exact m2
    have h7 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_union_eq (by simp [n1, n2]), Set.ncard_pair hwu.symm] at h7
    omega
  have sw := side w hwu
  have sz := side z huz.symm
  by_cases hT : 0 < turn (g v) (g u) (g z)
  · refine big same k1 j2 ?_ ?_ ?_ ?_ <;>
      simp only [signChanges, Set.mem_ofPred_eq, ← hu, ← hz, sw, sz, hs, hT, h3, h4] <;> simp
  · refine big (fun x hx hx' => (same x hx hx').symm) k2 j1 ?_ ?_ ?_ ?_ <;>
      simp only [signChanges, Set.mem_ofPred_eq, ← hu, ← hz, sw, sz, hs, hT, h3, h4] <;> simp

/-- All faces at an inner vertex have the same orientation in a balanced position. -/
private theorem turn_pos_of_turn_pos (hc : M.EulerBound) (hl : ∀ {v} (hv : M.inner v), Linked hv)
    {g : V → ℝ × ℝ}
    (hg : M.IsBalanced g) (hp : NoThreeCollinear g) (hi : Function.Injective g) {v : V}
    (hv : M.inner v)
    {a b c d : V} (h1 : M.face v a b) (h2 : M.face v c d) (h : 0 < turn (g v) (g a) (g b)) :
    0 < turn (g v) (g c) (g d) := by
  let S : Set (M.Neighbor v) := {w | 0 < turn (g v) (g w) (g (rotation hv w))}
  have he {x y : V} (hx : M.face v x y) : (rotation hv ⟨x, M.face_adj hx⟩).1 = y :=
    M.face_unique (face_rotation hv ⟨x, M.face_adj hx⟩) hx
  have hS : S = Set.univ := hl hv S (fun w => turn_pos_iff_next hc hl hg hp hi hv w)
    ⟨⟨a, M.face_adj h1⟩, by simpa only [S, Set.mem_ofPred_eq, he h1] using h⟩
  have := hS ▸ Set.mem_univ (⟨c, M.face_adj h2⟩ : M.Neighbor v)
  simpa only [S, Set.mem_ofPred_eq, he h2] using this

/-- Minimum principle: a function that is a positive average at each inner vertex is bounded below
by its values at the corners. -/
private theorem le_of_corner_le (hx : Function.Injective fun v => (M.point v).1) {h : V → ℝ}
    (hh : ∀ {v}, M.inner v → ∃ (_ : Fintype (M.Neighbor v)) (c : M.Neighbor v → ℝ), (∀ u, 0 < c u) ∧
      ∑ u, c u * (h u - h v) = 0) {t : ℝ} (ho : ∀ k, t ≤ h (M.corner k)) (v : V) : t ≤ h v := by
  classical
  by_contra hn
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ h ⟨v, Finset.mem_univ v⟩
  let Z := Finset.univ.filter fun w => h w = h m
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image Z (fun v => (M.point v).1) ⟨m, by simp [Z]⟩
  have hwm : h w = h m := (Finset.mem_filter.mp hw).2
  have hi : M.inner w := M.inner_iff.mpr fun k e => by
    have := ho k
    rw [← e, hwm] at this
    exact hn (this.trans (hm v (Finset.mem_univ v)))
  obtain ⟨hf, c, hc, hs⟩ := hh hi
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hc u).le
    (sub_nonneg.mpr (hwm ▸ hm u.1 (Finset.mem_univ _)))).mp hs
  obtain ⟨u, hu⟩ := M.exists_adj hi
  obtain ⟨-, u, -, hu⟩ := RotationInvariant.exists_sides (hv := hi) (S := Set.univ)
      (fun _ => by simp)
    ⟨⟨u, hu⟩, trivial⟩ hx
  have h0 := (mul_eq_zero.mp (hz u (Finset.mem_univ _))).resolve_left (hc u).ne'
  exact (hmax u.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)).not_gt hu

/-- Of two different elements of `Fin 3` one is the successor of the other. -/
private theorem fin_three_succ (i j : Fin 3) (h : i ≠ j) : j = i + 1 ∨ i = j + 1 := by omega

/-- In a balanced position in general position with a counterclockwise outer triangle, all bounded
faces are counterclockwise. -/
private theorem face_pos_of_isBalanced (hc : M.EulerBound)
    (hx : Function.Injective fun v => (M.point v).1) {g : V → ℝ × ℝ}
    (hg : M.IsBalanced g) (hp : NoThreeCollinear g) (hi : Function.Injective g)
    (h0 : 0 < turn (g (M.corner 0)) (g (M.corner 1)) (g (M.corner 2))) {a b c : V}
    (h : M.face a b c) :
    0 < turn (g a) (g b) (g c) := by
  have hl {v} (hv : M.inner v) : Linked hv := linked_of_eulerBound hc hx hv
  have out {v} (hv : ¬ M.inner v) : ∃ k, v = M.corner k := by
    simpa [M.inner_iff] using hv
  obtain ⟨c0, hc0⟩ := M.exists_corner_face 0
  have first_pos : 0 < turn (g (M.corner 0)) (g (M.corner 1)) (g c0) := by
    have n1 : c0 ≠ M.corner 0 := face_ne (M.face_rotate (M.face_rotate hc0))
    have n2 : M.corner 1 ≠ c0 := face_ne (M.face_rotate hc0)
    by_cases hin : M.inner c0
    · refine lt_of_le_of_ne ?_ (hp (face_ne hc0) n2 n1.symm).symm
      have hz : g (M.corner 0) ≠ g (M.corner 1) := hi.ne (face_ne hc0)
      refine le_of_corner_le (M := M) hx (h := fun v =>
          turn (g (M.corner 0)) (g (M.corner 1)) (g v)) ?_ ?_ c0
      · intro v hv
        obtain ⟨hf, c, hc, h1, h2⟩ := hg hv
        refine ⟨hf, c, hc, ?_⟩
        have := congrArg₂ (fun s t => -((g (M.corner 1)).2 - (g (M.corner 0)).2) * s +
          ((g (M.corner 1)).1 - (g (M.corner 0)).1) * t) h1 h2
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_zero, add_zero] at this
        rw [← this]
        exact Finset.sum_congr rfl fun _ _ => by
          simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
      · intro k
        fin_cases k
        · simp [turn, cross]
        · exact le_of_eq (by simp only [turn, cross, Prod.fst_sub, Prod.snd_sub, Fin.mk_one]; ring)
        · exact h0.le
    · obtain ⟨k, rfl⟩ := out hin
      fin_cases k
      · exact (n1 rfl).elim
      · exact (n2 rfl).elim
      · exact h0
  have step {u v w w'} (h1 : M.face u v w) (h2 : M.face v u w')
      (h3 : 0 < turn (g u) (g v) (g w)) : 0 < turn (g v) (g u) (g w') := by
    by_cases hu : M.inner u
    · have := turn_pos_of_turn_pos hc hl hg hp hi hu h1 (M.face_rotate h2) h3
      rwa [turn_rotate] at this
    by_cases hv : M.inner v
    · exact turn_pos_of_turn_pos hc hl hg hp hi hv (M.face_rotate h1) h2 (by rwa [turn_rotate])
    obtain ⟨i, rfl⟩ := out hu
    obtain ⟨j, rfl⟩ := out hv
    rcases fin_three_succ i j fun e => face_ne h1 (congrArg M.corner e) with rfl | rfl
    · exact (M.not_corner_face _ _ h2).elim
    · exact (M.not_corner_face _ _ h1).elim
  have key {v} (hv : M.inner v) {a b} (h : M.face v a b) : 0 < turn (g v) (g a) (g b) := by
    obtain ⟨u, w, h1, h2⟩ := M.face_connected (fun a b c => 0 < turn (g a) (g b) (g c))
      (fun {a b c} h => by rwa [turn_rotate]) step hc0 first_pos hv
    exact turn_pos_of_turn_pos hc hl hg hp hi hv h1 h h2
  by_cases ha : M.inner a
  · exact key ha h
  by_cases hb : M.inner b
  · rw [← turn_rotate]; exact key hb (M.face_rotate h)
  by_cases hc' : M.inner c
  · rw [← turn_rotate, ← turn_rotate]; exact key hc' (M.face_rotate (M.face_rotate h))
  obtain ⟨i, rfl⟩ := out ha
  obtain ⟨j, rfl⟩ := out hb
  obtain ⟨k, rfl⟩ := out hc'
  have e1 : j = i + 1 := (fin_three_succ i j fun e => face_ne h (congrArg M.corner e)).resolve_right
    fun e => M.not_corner_face j _ (e ▸ h)
  have e2 : k = j + 1 := (fin_three_succ j k fun e =>
      face_ne (M.face_rotate h) (congrArg M.corner e)).resolve_right
    fun e => M.not_corner_face k _ (e ▸ M.face_rotate h)
  subst e1 e2
  fin_cases i
  · exact h0
  · change 0 < turn (g (M.corner 1)) (g (M.corner 2)) (g (M.corner 0)); rwa [turn_rotate]
  · change 0 < turn (g (M.corner 2)) (g (M.corner 0))
      (g (M.corner 1)); rwa [turn_rotate, turn_rotate]

end DrawnTriangulation

end

section

/-! #### Edges of a counterclockwise triangulation do not cross

`DrawnTriangulation.not_cross`: if all bounded faces and the outer triangle are counterclockwise in
a position in general position, two edges without a common end are disjoint segments.
-/

namespace DrawnTriangulation

variable {V : Type*} {M : DrawnTriangulation V} [Finite V]

open Classical in
/-- The directed segment from `a` to `b` passes above `p` from right to left. -/
private noncomputable def passesAbove (p a b : ℝ × ℝ) : ℤ :=
  if b.1 < p.1 ∧ p.1 < a.1 ∧ 0 < turn a b p then 1 else 0

/-- The passes above `p`, counted `1` from right to left and `-1` from left to right. -/
private noncomputable def signedPasses (p a b : ℝ × ℝ) : ℤ := passesAbove p a b - passesAbove p b a

/-- The point `p` is on the left of all three sides of the triangle. -/
private def InTriangle (p a b c : ℝ × ℝ) : Prop := 0 < turn a b p ∧ 0 < turn b c p ∧ 0 < turn c a p

open Classical in
/-- The case of one vertex on one side of the vertical line through `p`. -/
private theorem signedPasses_case {x y z α β γ : ℝ} (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (e : α * y = β * x + γ * z) (h : 0 < x + y + z) :
    let S : ℤ := (if 0 < x then 1 else 0) - if z < 0 then 1 else 0
    0 ≤ S ∧ S ≤ 1 ∧ (0 < x → 0 < z → S = 1) := by
  by_cases hx : 0 < x
  · by_cases hz : z < 0
    · simp [hx, hz, not_lt_of_gt hz]
    · simp [hx, hz]
  · have hz : ¬ z < 0 := by
      intro hz
      have hy : y < 0 := by
        by_contra hn
        nlinarith [mul_nonneg hb.le (neg_nonneg.mpr (not_lt.mp hx)), mul_pos hc (neg_pos.mpr hz),
          mul_nonneg ha.le (not_lt.mp hn)]
      linarith [not_lt.mp hx]
    simp [hx, hz]

/-- The boundary of a counterclockwise triangle passes above a point `0` or `1` times, and once
above a point inside. -/
private theorem signedPasses_face {p a b c : ℝ × ℝ} (h : 0 < turn a b c) (ha : a.1 ≠ p.1)
    (hb : b.1 ≠ p.1)
    (hc : c.1 ≠ p.1) : 0 ≤ signedPasses p a b + signedPasses p b c + signedPasses p c a ∧
      signedPasses p a b + signedPasses p b c + signedPasses p c a ≤ 1 ∧
        (InTriangle p a b c → signedPasses p a b + signedPasses p b c + signedPasses p c a =
            1) := by
  have e1 : turn b a p = - turn a b p := by
    simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : turn c b p = - turn b c p := by
    simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have e3 : turn a c p = - turn c a p := by
    simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have e4 : (c.1 - p.1) * turn a b p + (a.1 - p.1) * turn b c p + (b.1 - p.1) * turn c a p = 0 := by
    simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have e5 : turn a b p + turn b c p + turn c a p = turn a b c := by
    simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [← e5] at h
  have pos {x y z α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
      (e : α * x + β * y + γ * z = 0) (h1 : 0 < x) (h2 : 0 < y) (h3 : 0 < z) : False := by
    linarith [mul_pos hα h1, mul_pos hβ h2, mul_pos hγ h3]
  simp only [signedPasses, passesAbove, e1, e2, e3, InTriangle, neg_pos]
  generalize turn a b p = x at *
  generalize turn b c p = y at *
  generalize turn c a p = z at *
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc <;>
    simp only [ha, hb, hc, not_lt_of_gt ha, not_lt_of_gt hb, not_lt_of_gt hc, true_and, false_and,
      ite_false, sub_zero, zero_sub, zero_add, add_zero]
  · exact ⟨le_rfl, zero_le_one, fun ⟨h1, h2, h3⟩ => (pos (sub_pos.mpr hc) (sub_pos.mpr ha)
      (sub_pos.mpr hb) (by linarith) h1 h2 h3).elim⟩
  · obtain ⟨h1, h2, h3⟩ := signedPasses_case (x := z) (y := x) (z := y) (sub_pos.mpr hc)
      (sub_pos.mpr hb) (sub_pos.mpr ha)
      (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, fun ⟨k1, k2, k3⟩ => by linarith [h3 k3 k2]⟩
  · obtain ⟨h1, h2, h3⟩ := signedPasses_case (x := y) (y := z) (z := x) (sub_pos.mpr hb)
      (sub_pos.mpr ha) (sub_pos.mpr hc)
      (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, fun ⟨k1, k2, k3⟩ => by linarith [h3 k2 k1]⟩
  · obtain ⟨h1, h2, h3⟩ := signedPasses_case (x := z) (y := y) (z := x) (sub_pos.mpr ha)
      (sub_pos.mpr hb) (sub_pos.mpr hc)
      (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, fun ⟨k1, k2, k3⟩ => by linarith [h3 k3 k1]⟩
  · obtain ⟨h1, h2, h3⟩ := signedPasses_case (x := x) (y := y) (z := z) (sub_pos.mpr ha)
      (sub_pos.mpr hc) (sub_pos.mpr hb)
      (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, fun ⟨k1, k2, k3⟩ => by linarith [h3 k1 k3]⟩
  · obtain ⟨h1, h2, h3⟩ := signedPasses_case (x := x) (y := z) (z := y) (sub_pos.mpr hb)
      (sub_pos.mpr hc) (sub_pos.mpr ha)
      (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, fun ⟨k1, k2, k3⟩ => by linarith [h3 k1 k2]⟩
  · obtain ⟨h1, h2, h3⟩ := signedPasses_case (x := y) (y := x) (z := z) (sub_pos.mpr hc)
      (sub_pos.mpr ha) (sub_pos.mpr hb)
      (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, fun ⟨k1, k2, k3⟩ => by linarith [h3 k2 k3]⟩
  · exact ⟨le_rfl, zero_le_one, fun ⟨h1, h2, h3⟩ => (pos (sub_pos.mpr hc) (sub_pos.mpr ha)
      (sub_pos.mpr hb) (by linarith) h1 h2 h3).elim⟩

/-- Reversing a segment changes the sign of its count. -/
private theorem signedPasses_swap (p a b : ℝ × ℝ) :
    signedPasses p b a = - signedPasses p a b := by simp [signedPasses]

/-- A point with the same abscissa as no vertex is inside at most one bounded face. -/
private theorem face_eq_of_inTriangle {g : V → ℝ × ℝ}
    (hp : ∀ {a b c}, M.face a b c → 0 < turn (g a) (g b) (g c))
    (h0 : 0 < turn (g (M.corner 0)) (g (M.corner 1)) (g (M.corner 2))) {p : ℝ × ℝ}
    (hx : ∀ v, (g v).1 ≠ p.1)
    {a b c a' b' c' : V} (h : M.face a b c) (h' : M.face a' b' c')
    (hi : InTriangle p (g a) (g b) (g c))
    (hi' : InTriangle p (g a') (g b') (g c')) :
    a' = a ∧ b' = b ∧ c' = c ∨ a' = b ∧ b' = c ∧ c' = a ∨ a' = c ∧ b' = a ∧ c' = b := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let s (a b : V) : ℤ := signedPasses p (g a) (g b)
  let A : Finset (V × V × V) := Finset.univ.filter fun t => M.face t.1 t.2.1 t.2.2
  have hA {t : V × V × V} : t ∈ A ↔ M.face t.1 t.2.1 t.2.2 := by simp [A]
  let f (t : V × V × V) : ℤ := s t.1 t.2.1 + s t.2.1 t.2.2 + s t.2.2 t.1
  have hf {t} (ht : t ∈ A) := signedPasses_face (hp (hA.mp ht)) (hx t.1) (hx t.2.1) (hx t.2.2)
  let r (t : V × V × V) : V × V × V := (t.2.1, t.2.2, t.1)
  have hr {t} (ht : t ∈ A) : r t ∈ A := hA.mpr (M.face_rotate (hA.mp ht))
  have rot (k : V × V × V → ℤ) : ∑ t ∈ A, k (r t) = ∑ t ∈ A, k t :=
    Finset.sum_bij' (fun t _ => r t) (fun t _ => r (r t)) (fun _ ht => hr ht)
      (fun _ ht => hr (hr ht)) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have e1 : ∑ t ∈ A, f t = 3 * ∑ t ∈ A, s t.1 t.2.1 := by
    simp only [f, Finset.sum_add_distrib]
    have h1 := rot fun t => s t.1 t.2.1
    have h2 := rot fun t => s t.2.1 t.2.2
    simp only [r] at h1 h2
    linarith
  let D : Finset (V × V) := Finset.univ.filter fun e => M.adj e.1 e.2
  have hD {e : V × V} : e ∈ D ↔ M.adj e.1 e.2 := by simp [D]
  have e2 : ∑ e ∈ D, s e.1 e.2 = 0 := by
    have : ∑ e ∈ D, s e.1 e.2 = ∑ e ∈ D, s e.2 e.1 :=
      Finset.sum_bij' (fun e _ => e.swap) (fun e _ => e.swap)
        (fun _ h => hD.mpr (M.symm (hD.mp h))) (fun _ h => hD.mpr (M.symm (hD.mp h)))
        (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
    have h2 : ∑ e ∈ D, s e.2 e.1 = - ∑ e ∈ D, s e.1 e.2 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => signedPasses_swap _ _ _
    linarith
  have e3 : ∑ t ∈ A, s t.1 t.2.1 + ∑ k : Fin 3, s (M.corner (k + 1)) (M.corner k) = 0 := by
    rw [← e2]
    have h1 : ∑ t ∈ A, s t.1 t.2.1 = ∑ e ∈ A.image fun t => (t.1, t.2.1), s e.1 e.2 := by
      rw [Finset.sum_image]
      rintro ⟨x, y, z⟩ h1 ⟨x', y', z'⟩ h2 he
      have he1 : x = x' := (Prod.mk.inj he).1
      have he2 : y = y' := (Prod.mk.inj he).2
      subst he1 he2
      have he3 : z = z' :=
        M.face_unique (hA.mp (Finset.mem_coe.mp h1)) (hA.mp (Finset.mem_coe.mp h2))
      rw [he3]
    have h2 : ∑ k : Fin 3, s (M.corner (k + 1)) (M.corner k) =
        ∑ e ∈ Finset.univ.image fun k : Fin 3 => (M.corner (k + 1), M.corner k), s e.1 e.2 := by
      rw [Finset.sum_image]
      rintro x - y - he
      exact M.corner_injective (Prod.mk.inj he).2
    have hd : Disjoint (A.image fun t => (t.1, t.2.1))
        (Finset.univ.image fun k : Fin 3 => (M.corner (k + 1), M.corner k)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k, -, he⟩ := Finset.mem_image.mp h2
      obtain ⟨h3, h4⟩ := Prod.mk.inj he
      have := hA.mp ht
      rw [← h3, ← h4] at this
      exact M.not_corner_face _ _ this
    rw [h1, h2, ← Finset.sum_union hd]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨x, y⟩
    rw [Finset.mem_union, hD]
    constructor
    · rintro (h | h)
      · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact M.face_adj (hA.mp ht)
      · obtain ⟨k, -, he⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨c, hc⟩ := M.exists_corner_face k
        exact M.symm (M.face_adj hc)
    · intro h
      by_cases ht : ∃ z, M.face x y z
      · obtain ⟨z, hz⟩ := ht
        exact Or.inl (Finset.mem_image.mpr ⟨(x, y, z), hA.mpr hz, rfl⟩)
      · right
        have hn : ¬ M.inner x ∧ ¬ M.inner y := not_or.mp fun hi => ht (M.exists_face h hi)
        simp only [M.inner_iff, not_forall, not_not] at hn
        obtain ⟨⟨i, rfl⟩, j, rfl⟩ := hn
        rcases fin_three_succ i j (by rintro rfl; exact M.irrefl h) with rfl | rfl
        · exact (ht (M.exists_corner_face i)).elim
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have e4 : ∑ t ∈ A, f t ≤ 3 := by
    have h1 := (signedPasses_face h0 (hx _) (hx _) (hx _)).2.1
    rw [Fin.sum_univ_three] at e3
    have a1 := signedPasses_swap p (g (M.corner 0)) (g (M.corner 1))
    have a2 := signedPasses_swap p (g (M.corner 1)) (g (M.corner 2))
    have a3 := signedPasses_swap p (g (M.corner 2)) (g (M.corner 0))
    change _ + (signedPasses p (g (M.corner 1)) (g (M.corner 0)) + signedPasses p (g (M.corner 2))
        (g (M.corner 1)) +
      signedPasses p (g (M.corner 0)) (g (M.corner 2))) = 0 at e3
    rw [e1]
    linarith
  by_contra hn
  let B : Finset (V × V × V) := {(a, b, c), (b, c, a), (c, a, b), (a', b', c')}
  have hB : B ⊆ A := by
    intro t ht
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [hA.mpr h, hA.mpr (M.face_rotate h), hA.mpr (M.face_rotate (M.face_rotate h)), hA.mpr h']
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hB fun t ht _ => (hf ht).1
  have hB1 : ∀ t ∈ B, f t = 1 := by
    intro t ht
    apply (hf (hB ht)).2.2
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [hi, ⟨hi.2.1, hi.2.2, hi.1⟩, ⟨hi.2.2, hi.1, hi.2.1⟩, hi']
  have hab := face_ne h
  have hbc := face_ne (M.face_rotate h)
  have hca := face_ne (M.face_rotate (M.face_rotate h))
  have hcard : B.card = 4 := by
    have n1 : (a, b, c) ∉ ({(b, c, a), (c, a, b), (a', b', c')} : Finset (V × V × V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (h | h | h)
      · exact hab h.1
      · exact hca h.1.symm
      · exact hn (Or.inl ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)
    have n2 : (b, c, a) ∉ ({(c, a, b), (a', b', c')} : Finset (V × V × V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (h | h)
      · exact hbc h.1
      · exact hn (Or.inr (Or.inl ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩))
    have n3 : (c, a, b) ∉ ({(a', b', c')} : Finset (V × V × V)) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      exact fun h => hn (Or.inr (Or.inr ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩))
    rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
      Finset.card_insert_of_notMem n3, Finset.card_singleton]
  have : ∑ t ∈ B, f t = 4 := by rw [Finset.sum_congr rfl hB1]; simp [hcard]
  change ∑ t ∈ B, f t ≤ ∑ t ∈ A, f t at hs
  linarith


open Filter Topology in
/-- Two triangles with crossing sides have a common interior point, with abscissa different from
given ones. -/
private theorem exists_inTriangle_inTriangle {U W C S T D E q : ℝ × ℝ} {g : V → ℝ × ℝ} {s t : ℝ}
    (ht : 0 < t) (ht' : t < 1)
    (hq : q = ((1 - t) * U.1 + t * W.1, (1 - t) * U.2 + t * W.2)) (hs : 0 < s) (hs' : s < 1)
    (hq' : q = ((1 - s) * S.1 + s * T.1, (1 - s) * S.2 + s * T.2)) (hE : E = S ∨ E = T)
    (h1 : 0 < turn U W E) (h2 : 0 < turn U W C) (h3 : 0 < turn S T D) :
    ∃ p, InTriangle p U W C ∧ InTriangle p S T D ∧ ∀ v, (g v).1 ≠ p.1 := by
  let P (e : ℝ) : ℝ × ℝ := (q.1 + e * (E.1 - q.1) + e ^ 2 * (D.1 - q.1),
    q.2 + e * (E.2 - q.2) + e ^ 2 * (D.2 - q.2))
  have hc (a b : ℝ × ℝ) : Continuous fun e => turn a b (P e) := by
    simp only [turn, cross, P, Prod.fst_sub, Prod.snd_sub]; fun_prop
  have h0 (a b : ℝ × ℝ) : turn a b (P 0) = turn a b q := by simp [P]
  have pos (a b : ℝ × ℝ) (h : 0 < turn a b q) : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < turn a b (P e) :=
    (((hc a b).tendsto 0).eventually_const_lt (by rwa [h0])).filter_mono nhdsWithin_le_nhds
  have e1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < turn U W (P e) := by
    have hl : Tendsto (fun e : ℝ => turn U W E + e * (turn U W D)) (𝓝 0) (𝓝 (turn U W E + 0 * _)) :=
      (by fun_prop : Continuous fun e : ℝ => turn U W E + e * (turn U W D)).tendsto 0
    filter_upwards [(hl.eventually_const_lt (by simpa using h1)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with e he he'
    have : turn U W (P e) = e * (turn U W E + e * turn U W D) := by
      simp only [turn, cross, P, hq, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]
    exact mul_pos he' he
  have e2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < turn S T (P e) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have : turn S T (P e) = e ^ 2 * turn S T D := by
      rcases hE with rfl | rfl <;>
      simp only [turn, cross, P, hq', Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [this]
    exact mul_pos (pow_pos he 2) h3
  have e3 := pos W C (by
    have : turn W C q = (1 - t) * turn U W C := by
      simp only [turn, cross, hq, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact mul_pos (sub_pos.mpr ht') h2)
  have e4 := pos C U (by
    have : turn C U q = t * turn U W C := by
      simp only [turn, cross, hq, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact mul_pos ht h2)
  have e5 := pos T D (by
    have : turn T D q = (1 - s) * turn S T D := by
      simp only [turn, cross, hq', Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact mul_pos (sub_pos.mpr hs') h3)
  have e6 := pos D S (by
    have : turn D S q = s * turn S T D := by
      simp only [turn, cross, hq', Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact mul_pos hs h3)
  have e7 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ v, (g v).1 ≠ (P e).1 := by
    refine eventually_all.mpr fun v => ?_
    by_cases hv : (g v).1 = q.1
    · by_cases hE' : E.1 = q.1
      · have hD : D.1 ≠ q.1 := by
          intro hD
          have hST : T.1 = S.1 := by
            have := congrArg Prod.fst hq'
            simp only at this
            rcases hE with rfl | rfl
            · apply mul_left_cancel₀ hs.ne'; linarith
            · apply mul_left_cancel₀ (sub_pos.mpr hs').ne'; linarith
          have : D.1 = S.1 := by
            have := congrArg Prod.fst hq'
            simp only at this
            rw [hD, this, hST]; ring
          simp [turn, cross, hST, this] at h3
        filter_upwards [self_mem_nhdsWithin] with e he h
        have : e ^ 2 * (D.1 - q.1) = 0 := by simp only [P, hE'] at h; linarith
        exact (mul_ne_zero (pow_pos he 2).ne' (sub_ne_zero.mpr hD)) this
      · have hl : Tendsto (fun e : ℝ => (E.1 - q.1) + e * (D.1 - q.1)) (𝓝 0)
            (𝓝 ((E.1 - q.1) + 0 * (D.1 - q.1))) :=
          (by fun_prop : Continuous fun e : ℝ => (E.1 - q.1) + e * (D.1 - q.1)).tendsto 0
        filter_upwards [(hl.eventually_ne (by simpa using sub_ne_zero.mpr hE')).filter_mono
          nhdsWithin_le_nhds, self_mem_nhdsWithin] with e he he' h
        apply mul_ne_zero (ne_of_gt he') he
        simp only [P] at h; linarith
    · have hl : Tendsto (fun e => (P e).1) (𝓝 0) (𝓝 (P 0).1) :=
        (by simp only [P]; fun_prop : Continuous fun e => (P e).1).tendsto 0
      filter_upwards [(hl.eventually_ne (by simpa [P] using Ne.symm hv)).filter_mono
        nhdsWithin_le_nhds] with e he h
      exact he h.symm
  obtain ⟨e, ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩⟩ :=
    ((((((e1.and e2).and e3).and e4).and e5).and e6).and e7).exists
  exact ⟨P e, ⟨k1, k3, k4⟩, ⟨k2, k5, k6⟩, k7⟩

omit [Finite V] in
/-- Each edge is a side of a bounded face. -/
private theorem exists_face_or {a b : V} (h : M.adj a b) : (∃ c, M.face a b c) ∨ ∃ c,
    M.face b a c := by
  by_cases hi : M.inner a ∨ M.inner b
  · exact Or.inl (M.exists_face h hi)
  · have hn := not_or.mp hi
    simp only [M.inner_iff, not_forall, not_not] at hn
    obtain ⟨⟨i, rfl⟩, j, rfl⟩ := hn
    rcases fin_three_succ i j (by rintro rfl; exact M.irrefl h) with rfl | rfl
    · exact Or.inl (M.exists_corner_face i)
    · exact Or.inr (M.exists_corner_face j)

/-- If the bounded faces and the outer triangle are counterclockwise in a position of the vertices
in general position, then two edges with four different ends have no common point. -/
private theorem not_cross {g : V → ℝ × ℝ}
    (hp : ∀ {a b c}, M.face a b c → 0 < turn (g a) (g b) (g c))
    (h0 : 0 < turn (g (M.corner 0)) (g (M.corner 1)) (g (M.corner 2))) (hg : NoThreeCollinear g)
    {a b c d : V}
    (h : M.adj a b) (h' : M.adj c d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {s t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (e1 : (1 - t) * (g a).1 + t * (g b).1 = (1 - s) * (g c).1 + s * (g d).1)
    (e2 : (1 - t) * (g a).2 + t * (g b).2 = (1 - s) * (g c).2 + s * (g d).2) : False := by
  have hab : a ≠ b := by rintro rfl; exact M.irrefl h
  have hcd : c ≠ d := by rintro rfl; exact M.irrefl h'
  -- a point on a line has zero turn
  have t0 : t ≠ 0 := by
    rintro rfl
    apply hg hcd had.symm hac.symm
    simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination ((g d).1 - (g c).1) * e2 - ((g d).2 - (g c).2) * e1
  have t1 : t ≠ 1 := by
    rintro rfl
    apply hg hcd hbd.symm hbc.symm
    simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination ((g d).1 - (g c).1) * e2 - ((g d).2 - (g c).2) * e1
  have s0 : s ≠ 0 := by
    rintro rfl
    apply hg hab hbc hac
    simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination -((g b).1 - (g a).1) * e2 + ((g b).2 - (g a).2) * e1
  have s1 : s ≠ 1 := by
    rintro rfl
    apply hg hab hbd had
    simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination -((g b).1 - (g a).1) * e2 + ((g b).2 - (g a).2) * e1
  replace ht := lt_of_le_of_ne ht t0.symm
  replace ht' := lt_of_le_of_ne ht' t1
  replace hs := lt_of_le_of_ne hs s0.symm
  replace hs' := lt_of_le_of_ne hs' s1
  have main {a b c d : V} {s t : ℝ} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
      (hab : a ≠ b) (hcd : c ≠ d)
      (ht : 0 < t) (ht' : t < 1) (hs : 0 < s) (hs' : s < 1)
      (e1 : (1 - t) * (g a).1 + t * (g b).1 = (1 - s) * (g c).1 + s * (g d).1)
      (e2 : (1 - t) * (g a).2 + t * (g b).2 = (1 - s) * (g c).2 + s * (g d).2)
      {x y : V} (hx : M.face a b x) (hy : M.face c d y) : False := by
    have hz : (1 - s) * turn (g a) (g b) (g c) + s * turn (g a) (g b) (g d) = 0 := by
      simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]
      linear_combination -((g b).1 - (g a).1) * e2 + ((g b).2 - (g a).2) * e1
    obtain ⟨E, hE, hE'⟩ : ∃ E, (E = g c ∨ E = g d) ∧ 0 < turn (g a) (g b) E := by
      by_cases hc : 0 < turn (g a) (g b) (g c)
      · exact ⟨_, Or.inl rfl, hc⟩
      · have hc' := lt_of_le_of_ne (not_lt.mp hc) (hg hab hbc hac)
        refine ⟨_, Or.inr rfl, ?_⟩
        by_contra hd
        linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hs') hc',
          mul_nonneg hs.le (neg_nonneg.mpr (not_lt.mp hd))]
    obtain ⟨p, h1, h2, h3⟩ := exists_inTriangle_inTriangle (g :=
        g) ht ht' rfl hs hs' (Prod.ext e1 e2) hE hE' (hp hx) (hp hy)
    rcases face_eq_of_inTriangle hp h0 h3 hx hy h1 h2 with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h1, -⟩
    · exact hac h1.symm
    · exact hbc h1.symm
    · exact had h1.symm
  have r1 : (1 - (1 - t)) * (g b).1 + (1 - t) * (g a).1 = (1 - s) * (g c).1 + s * (g d).1 := by
    linarith
  have r2 : (1 - (1 - t)) * (g b).2 + (1 - t) * (g a).2 = (1 - s) * (g c).2 + s * (g d).2 := by
    linarith
  have q1 := sub_pos.mpr ht'
  have q2 : 1 - t < 1 := by linarith
  have q3 := sub_pos.mpr hs'
  have q4 : 1 - s < 1 := by linarith
  rcases exists_face_or h with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases exists_face_or h' with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact main hac had hbc hbd hab hcd ht ht' hs hs' e1 e2 hx hy
  · exact main had hac hbd hbc hab hcd.symm ht ht' q3 q4 (by linarith) (by linarith) hx hy
  · exact main hbc hbd hac had hab.symm hcd q1 q2 hs hs' r1 r2 hx hy
  · exact main hbd hbc had hac hab.symm hcd.symm q1 q2 q3 q4 (by linarith) (by linarith) hx hy

end DrawnTriangulation

end

section

/-! #### Balanced positions at small natural-number points

`DrawnTriangulation.exists_nat_isBalanced`: a triangulated drawing in general position has a
balanced position at natural-number points bounded by `drawingBound`, in general position and with
a counterclockwise outer triangle.
-/

namespace DrawnTriangulation

variable {V : Type*} {M : DrawnTriangulation V} [Finite V]

/-- The given drawing is balanced. -/
private theorem isBalanced_point : M.IsBalanced M.point := by
  intro v hv
  let : Fintype (M.Neighbor v) := Fintype.ofFinite _
  obtain ⟨c, hc, h1, h2⟩ := exists_pos_relation (rotation hv)
      (fun u : M.Neighbor v => M.point u - M.point v)
    fun u => M.face_pos (face_rotation hv u)
  exact ⟨inferInstance, c, hc, h1, h2⟩

end DrawnTriangulation

section Pick

/-- A real quadratic function that does not vanish identically has at most two zeros. -/
private theorem exists_finset_quadratic_roots (a b c : ℝ) (h : ∃ s, a + b * s + c * s ^ 2 ≠ 0) :
    ∃ F : Finset ℝ, F.card ≤ 2 ∧ ∀ s, a + b * s + c * s ^ 2 = 0 → s ∈ F := by
  let p : Polynomial ℝ := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X ^ 2
  have he (s : ℝ) : p.eval s = a + b * s + c * s ^ 2 := by simp [p]
  have hp : p ≠ 0 := by
    rintro h0
    obtain ⟨s, hs⟩ := h
    rw [← he, h0] at hs
    simp at hs
  refine ⟨p.roots.toFinset, ?_, fun s hs => ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans ?_)
    simp only [p]; compute_degree
  · simp [hp, he, hs]

/-- Finitely many functions of finitely many variables that are quadratic in each variable, and all
nonzero at one point, are all nonzero at a point with small positive integer coordinates. -/
private theorem exists_nat_ne_zero {E ι : Type*} [Finite E] [DecidableEq E] [Fintype ι]
    (Q : ι → (E → ℝ) → ℝ)
    (hQ : ∀ i w e, ∃ a b c : ℝ, ∀ s, Q i (Function.update w e s) = a + b * s + c * s ^ 2)
    (w0 : E → ℝ) (h0 : ∀ i, Q i w0 ≠ 0) :
    ∃ w : E → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 2 * Fintype.card ι + 1) ∧ ∀ i, Q i (fun e => w e) ≠ 0 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have step (S : Finset E) : ∃ w : E → ℝ, (∀ e ∈ S, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * Fintype.card ι + 1 ∧
      w e = k) ∧ ∀ i, Q i w ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨w0, by simp, h0⟩
    | insert e S he ih =>
      obtain ⟨w, hw, hq⟩ := ih
      choose a b c h using fun i => hQ i w e
      choose F hF hF' using fun i => exists_finset_quadratic_roots (a i) (b i) (c i) ⟨w e, by
        rw [← h i, Function.update_eq_self]; exact hq i⟩
      let B := Finset.univ.biUnion F
      let N : Finset ℝ := (Finset.Icc 1 (2 * Fintype.card ι + 1)).image fun k : ℕ => (k : ℝ)
      have hB : B.card < N.card := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
        have := Finset.card_biUnion_le_card_mul (Finset.univ : Finset ι) F 2 fun i _ => hF i
        rw [Finset.card_univ] at this
        simp only [B]
        omega
      obtain ⟨s, hs, hs'⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      refine ⟨Function.update w e k, fun e' he' => ?_, fun i hi => ?_⟩
      · by_cases h : e' = e
        · subst h; exact ⟨k, hk1, hk2, by simp⟩
        · rw [Function.update_of_ne h]
          exact hw e' ((Finset.mem_insert.mp he').resolve_left h)
      · rw [h] at hi
        exact hs' (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hF' i _ hi⟩)
  obtain ⟨w, hw, hq⟩ := step Finset.univ
  choose k h1 h2 h3 using fun e => hw e (Finset.mem_univ e)
  refine ⟨k, fun e => ⟨h1 e, h2 e⟩, ?_⟩
  rwa [show (fun e => (k e : ℝ)) = w from funext fun e => (h3 e).symm]

/-- A determinant is an affine function of a parameter that enters one row affinely. -/
private theorem det_affine_of_row {V : Type*} [Fintype V] [DecidableEq V] (A : ℝ → Matrix V V ℝ)
    (v : V)
    (h1 : ∀ i, i ≠ v → ∀ j s, A s i j = A 0 i j) (h2 : ∀ j, ∃ a b : ℝ, ∀ s, A s v j = a + b * s) :
    ∃ a b : ℝ, ∀ s, (A s).det = a + b * s := by
  choose a b h using h2
  refine ⟨((A 0).updateRow v a).det, ((A 0).updateRow v b).det, fun s => ?_⟩
  have : A s = (A 0).updateRow v (a + s • b) := by
    ext i j
    by_cases hi : i = v
    · subst hi; simp [h j s, mul_comm]
    · rw [Matrix.updateRow_ne hi]; exact h1 i hi j s
  rw [this, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

end Pick

namespace DrawnTriangulation

section Solve

variable {V : Type*} [Fintype V] [DecidableEq V] (M : DrawnTriangulation V)

open Classical in
/-- The weighted Laplacian at the inner vertices and the identity at the corners. -/
private noncomputable def weightMatrix {R : Type*} [CommRing R] (w : V × V → R) : Matrix V V R :=
  fun v u =>
  if M.inner v then (if v = u then ∑ z, if M.adj v z then w (v, z) else 0 else
    if M.adj v u then - w (v, u) else 0) else if v = u then 1 else 0

/-- A row of an inner vertex computes a weighted sum of differences. -/
private theorem weightMatrix_mulVec_inner {w : V × V → ℝ} (h : V → ℝ) {v : V} (hv : M.inner v) :
    ∃ (_ : Fintype (M.Neighbor v)), (M.weightMatrix w).mulVec h v = - ∑ u : M.Neighbor v,
        w (v, u) * (h u - h v) := by
  classical
  refine ⟨inferInstance, ?_⟩
  have h1 : ∑ u : M.Neighbor v, w (v, u) * (h u - h v) =
      ∑ u, if M.adj v u then w (v, u) * (h u - h v) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun u => by simp) fun u => w (v, u) * (h u - h v)).symm
  rw [h1]
  simp only [Matrix.mulVec, dotProduct, weightMatrix, hv, ite_true]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ite_eq_left rfl, Finset.sum_mul,
    ← Finset.sum_neg_distrib, ← Finset.add_sum_erase (Finset.univ) (fun z =>
        (if M.adj v z then w (v, z) else 0) * h v) (Finset.mem_univ v),
    ← Finset.add_sum_erase (Finset.univ) (fun z => - (if M.adj v z then _ else _))
        (Finset.mem_univ v)]
  simp only [M.irrefl, ite_false, zero_mul, neg_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hu).symm]
  split_ifs <;> ring

/-- A row of a corner computes the value there. -/
private theorem weightMatrix_mulVec_corner {R : Type*} [CommRing R] {w : V × V → R} (h : V → R)
    {v : V} (hv : ¬ M.inner v) :
    (M.weightMatrix w).mulVec h v = h v := by
  simp [Matrix.mulVec, dotProduct, weightMatrix, hv]

variable {M}

/-- The matrix is nonsingular for positive weights. -/
private theorem det_weightMatrix_ne_zero (hx : Function.Injective fun v => (M.point v).1)
    {w : V × V → ℝ}
    (hw : ∀ e, 0 < w e) : (M.weightMatrix w).det ≠ 0 := by
  intro h0
  obtain ⟨h, hne, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hh (h : V → ℝ) (hz : (M.weightMatrix w).mulVec h = 0) (v : V) : 0 ≤ h v := by
    refine le_of_corner_le (M := M) hx (h := h) (fun {v} hv => ?_) (fun k => ?_) v
    · obtain ⟨hf, h1⟩ := M.weightMatrix_mulVec_inner (w := w) h hv
      rw [hz] at h1
      exact ⟨hf, fun u => w (v, u), fun u => hw _, by simpa using h1.symm⟩
    · have := M.weightMatrix_mulVec_corner (w := w) h (v := M.corner k) fun h =>
        M.inner_iff.mp h k rfl
      rw [hz] at this
      exact this.le
  apply hne
  funext v
  have h1 := hh h hz v
  have h2 := hh (-h) (by rw [Matrix.mulVec_neg, hz, neg_zero]) v
  simp only [Pi.neg_apply, Pi.zero_apply] at h2 ⊢
  linarith

/-- Affine functions of one real variable. -/
private def IsAffine (f : ℝ → ℝ) : Prop := ∃ a b : ℝ, ∀ s, f s = a + b * s

/-- Constants are affine. -/
private theorem IsAffine.const (c : ℝ) : IsAffine fun _ => c := ⟨c, 0, by simp⟩

/-- Negatives of affine functions are affine. -/
private theorem IsAffine.neg {f : ℝ → ℝ} (h : IsAffine f) : IsAffine fun s => - f s := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨-a, -b, fun s => by simp only [h]; ring⟩

/-- Sums of affine functions are affine. -/
private theorem IsAffine.sum {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i, IsAffine (f i)) :
    IsAffine fun s => ∑ i ∈ t, f i s := by
  choose a b h using h
  exact ⟨∑ i ∈ t, a i, ∑ i ∈ t, b i, fun s => by
    simp only [h, Finset.sum_add_distrib, Finset.sum_mul]⟩

/-- Coordinates of an updated point are affine in the new value. -/
private theorem IsAffine.update {E : Type*} [DecidableEq E] (w : E → ℝ) (e e' : E) :
    IsAffine fun s => Function.update w e s e' := by
  by_cases h : e' = e
  · subst h; exact ⟨0, 1, by simp⟩
  · exact ⟨w e', 0, by simp [Function.update_of_ne h]⟩

/-- Cramer's numerators are affine in each weight. -/
private theorem isAffine_cramer (w : V × V → ℝ) (e : V × V) (b : V → ℝ) (a : V) :
    IsAffine fun s => (M.weightMatrix (Function.update w e s)).cramer b a := by
  classical
  simp only [Matrix.cramer_apply]
  refine det_affine_of_row _ e.1 (fun i hi j s => ?_) fun j => ?_
  · by_cases hj : j = a
    · subst hj; simp
    · rw [Matrix.updateCol_ne hj, Matrix.updateCol_ne hj]
      have hne (z : V) (s : ℝ) : Function.update w e s (i, z) = w (i, z) :=
        Function.update_of_ne (fun h => hi (congrArg Prod.fst h)) _ _
      simp only [weightMatrix, hne]
  · by_cases hj : j = a
    · subst hj; exact ⟨b e.1, 0, by simp⟩
    · simp only [Matrix.updateCol_ne hj, weightMatrix]
      split_ifs
      · refine IsAffine.sum _ fun z => ?_
        split_ifs
        · exact IsAffine.update _ _ _
        · exact IsAffine.const 0
      · exact (IsAffine.update _ _ _).neg
      · exact IsAffine.const 0
      · exact IsAffine.const 1
      · exact IsAffine.const 0

/-- The signed area of a triangle with affine coordinates is quadratic. -/
private theorem turn_quadratic {f : Fin 6 → ℝ → ℝ} (h : ∀ i, IsAffine (f i)) : ∃ a b c : ℝ, ∀ s,
    turn (f 0 s, f 1 s) (f 2 s, f 3 s) (f 4 s, f 5 s) = a + b * s + c * s ^ 2 := by
  choose a b h using h
  simp only [turn, cross, h, Prod.mk_sub_mk]
  refine ⟨(a 2 - a 0) * (a 5 - a 1) - (a 3 - a 1) * (a 4 - a 0),
    (a 2 - a 0) * (b 5 - b 1) + (b 2 - b 0) * (a 5 - a 1) - (a 3 - a 1) * (b 4 - b 0) -
      (b 3 - b 1) * (a 4 - a 0), (b 2 - b 0) * (b 5 - b 1) - (b 3 - b 1) * (b 4 - b 0),
    fun s => by ring⟩

/-- The right-hand side that prescribes `1` at one corner and `0` at the other two. -/
private def cornerIndicator (M : DrawnTriangulation V) (R : Type*) [CommRing R] (k : Fin 3) : V →
    R := fun v => if v = M.corner k then 1 else 0

omit [Fintype V] in
/-- The right-hand side vanishes at inner vertices. -/
private theorem cornerIndicator_inner {k : Fin 3} {v : V} (hv : M.inner v) :
    M.cornerIndicator ℝ k v = 0 := by
  simp [cornerIndicator, M.inner_iff.mp hv k]

/-- Cramer's rule for a given solution. -/
private theorem cramer_solution {A : Matrix V V ℝ} {b x : V → ℝ} (h : A.mulVec x = b) :
    A.cramer b = A.det • x := by
  rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

omit [Fintype V] [DecidableEq V] in
/-- The vertices that are not inner are the three corners. -/
private theorem outer_cases {v : V} (hv : ¬ M.inner v) : v = M.corner 0 ∨ v = M.corner 1 ∨ v =
    M.corner 2 := by
  have : ∃ k, v = M.corner k := by simpa [M.inner_iff] using hv
  obtain ⟨k, rfl⟩ := this
  fin_cases k <;> simp

/-- Positive weights whose solution is an affine image of the given drawing, with corners at `(0,
0)`, `(1, 0)` and `(0, 1)`. -/
private theorem exists_standard_weights (hgp : NoThreeCollinear M.point) : ∃ w : V × V → ℝ,
    (∀ e, 0 < w e) ∧ ∃ d : ℝ, d ≠ 0 ∧
    ∃ f : V → ℝ × ℝ, (M.weightMatrix w).mulVec (fun v => (f v).1) = M.cornerIndicator ℝ 1 ∧
      (M.weightMatrix w).mulVec (fun v => (f v).2) = M.cornerIndicator ℝ 2 ∧
      ∀ a b c, turn (f a) (f b) (f c) = d * turn (M.point a) (M.point b) (M.point c) := by
  classical
  choose hf c hc h1 h2 using @isBalanced_point V M _
  have n01 : M.corner 0 ≠ M.corner 1 := M.corner_injective.ne (by decide)
  have n12 : M.corner 1 ≠ M.corner 2 := M.corner_injective.ne (by decide)
  have n02 : M.corner 0 ≠ M.corner 2 := M.corner_injective.ne (by decide)
  have hd := hgp n01 n12 n02
  set d := turn (M.point (M.corner 0)) (M.point (M.corner 1)) (M.point (M.corner 2)) with hdd
  let w (e : V × V) : ℝ := if h : M.inner e.1 ∧ M.adj e.1 e.2 then c h.1 ⟨e.2, h.2⟩ else 1
  have hw {v : V} (hv : M.inner v) (u : M.Neighbor v) : w (v, u) = c hv u := by
    simp only [w]; rw [dite_eq_left ⟨hv, u.2⟩]
  refine ⟨w, fun e => ?_, d⁻¹, inv_ne_zero hd,
    fun v => (d⁻¹ * turn (M.point (M.corner 0)) (M.point v) (M.point (M.corner 2)),
      d⁻¹ * turn (M.point (M.corner 0)) (M.point (M.corner 1)) (M.point v)), ?_, ?_, fun a b c =>
          ?_⟩
  · simp only [w]; split_ifs with h
    · exact hc _ _
    · exact one_pos
  · funext v
    by_cases hv : M.inner v
    · obtain ⟨hf', h⟩ := M.weightMatrix_mulVec_inner (w := w)
        (fun v => d⁻¹ * turn (M.point (M.corner 0)) (M.point v) (M.point (M.corner 2))) hv
      rw [h, cornerIndicator_inner hv, neg_eq_zero]
      have e := congrArg₂ (fun s t => d⁻¹ *
          (((M.point (M.corner 2)).2 - (M.point (M.corner 0)).2) * s -
        ((M.point (M.corner 2)).1 - (M.point (M.corner 0)).1) * t)) (h1 hv) (h2 hv)
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_zero, sub_zero] at e
      rw [← e]
      refine Finset.sum_congr (by ext; simp) fun u _ => ?_
      rw [hw hv u]; simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
    · rw [M.weightMatrix_mulVec_corner _ hv]
      rcases outer_cases hv with rfl | rfl | rfl
      · simp [cornerIndicator, n01, turn, cross]
      · simp only [cornerIndicator, ite_true]; exact inv_mul_cancel₀ hd
      · simp [cornerIndicator, n12.symm, turn, cross, mul_comm]
  · funext v
    by_cases hv : M.inner v
    · obtain ⟨hf', h⟩ := M.weightMatrix_mulVec_inner (w := w)
        (fun v => d⁻¹ * turn (M.point (M.corner 0)) (M.point (M.corner 1)) (M.point v)) hv
      rw [h, cornerIndicator_inner hv, neg_eq_zero]
      have e := congrArg₂ (fun s t => d⁻¹ *
          (((M.point (M.corner 1)).1 - (M.point (M.corner 0)).1) * t -
        ((M.point (M.corner 1)).2 - (M.point (M.corner 0)).2) * s)) (h1 hv) (h2 hv)
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_zero, sub_zero] at e
      rw [← e]
      refine Finset.sum_congr (by ext; simp) fun u _ => ?_
      rw [hw hv u]; simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
    · rw [M.weightMatrix_mulVec_corner _ hv]
      rcases outer_cases hv with rfl | rfl | rfl
      · simp [cornerIndicator, n02, turn, cross]
      · simp [cornerIndicator, n12, turn, cross, mul_comm]
      · simp only [cornerIndicator, ite_true]; exact inv_mul_cancel₀ hd
  · have hz : d⁻¹ * d = 1 := inv_mul_cancel₀ hd
    have : turn (d⁻¹ * turn (M.point (M.corner 0)) (M.point a) (M.point (M.corner 2)),
        d⁻¹ * turn (M.point (M.corner 0)) (M.point (M.corner 1)) (M.point a))
        (d⁻¹ * turn (M.point (M.corner 0)) (M.point b) (M.point (M.corner 2)),
        d⁻¹ * turn (M.point (M.corner 0)) (M.point (M.corner 1)) (M.point b))
        (d⁻¹ * turn (M.point (M.corner 0)) (M.point c) (M.point (M.corner 2)),
        d⁻¹ * turn (M.point (M.corner 0)) (M.point (M.corner 1)) (M.point c)) =
        d⁻¹ * (d⁻¹ * d) * turn (M.point a) (M.point b) (M.point c) := by
      rw [hdd]; simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this, hz, mul_one]

/-- Bound for the coordinates of a small balanced position on `n` vertices. -/
private def drawingBound (n : ℕ) : ℕ := n.factorial * (n * (2 * n ^ 3 + 1)) ^ n

omit [DecidableEq V] in
/-- A triangulation drawn in general position, with different abscissas, has a balanced position at
natural-number points bounded by `drawingBound`, in general position and with a counterclockwise
outer triangle. -/
private theorem exists_nat_isBalanced (hx : Function.Injective fun v => (M.point v).1)
    (hgp : NoThreeCollinear M.point) :
    ∃ G : V → ℕ × ℕ, (∀ v, (G v).1 ≤ drawingBound (Fintype.card V) ∧ (G v).2 ≤
        drawingBound (Fintype.card V)) ∧
      NoThreeCollinear (fun v => (((G v).1 : ℝ), ((G v).2 : ℝ))) ∧ M.IsBalanced (fun v =>
          (((G v).1 : ℝ), ((G v).2 : ℝ))) ∧
      0 < turn (((G (M.corner 0)).1 : ℝ), ((G (M.corner 0)).2 : ℝ))
          (((G (M.corner 1)).1 : ℝ), ((G (M.corner 1)).2 : ℝ))
        (((G (M.corner 2)).1 : ℝ), ((G (M.corner 2)).2 : ℝ)) := by
  classical
  obtain ⟨w0, hw0, d, hd, f, hf1, hf2, hft⟩ := exists_standard_weights hgp
  let T := {t : V × V × V // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}
  let X (k : Fin 3) (w : V × V → ℝ) (v : V) : ℝ :=
      (M.weightMatrix w).cramer (M.cornerIndicator ℝ k) v
  let Q (t : T) (w : V × V → ℝ) : ℝ := turn (X 1 w t.1.1, X 2 w t.1.1)
      (X 1 w t.1.2.1, X 2 w t.1.2.1)
    (X 1 w t.1.2.2, X 2 w t.1.2.2)
  have hQ (t : T) (w e) : ∃ a b c : ℝ, ∀ s, Q t (Function.update w e s) = a + b * s + c * s ^ 2 :=
    turn_quadratic (f := ![fun s => X 1 (Function.update w e s) t.1.1,
      fun s => X 2 (Function.update w e s) t.1.1, fun s => X 1 (Function.update w e s) t.1.2.1,
      fun s => X 2 (Function.update w e s) t.1.2.1, fun s => X 1 (Function.update w e s) t.1.2.2,
      fun s => X 2 (Function.update w e s) t.1.2.2]) (by
        intro i; fin_cases i <;> exact isAffine_cramer _ _ _ _)
  have hQ0 (t : T) : Q t w0 ≠ 0 := by
    have hD := M.det_weightMatrix_ne_zero hx hw0
    have e1 (v) : X 1 w0 v = (M.weightMatrix w0).det * (f v).1 := by
      simp only [X, cramer_solution hf1, Pi.smul_apply, smul_eq_mul]
    have e2 (v) : X 2 w0 v = (M.weightMatrix w0).det * (f v).2 := by
      simp only [X, cramer_solution hf2, Pi.smul_apply, smul_eq_mul]
    have : Q t w0 = (M.weightMatrix w0).det ^ 2 * turn (f t.1.1) (f t.1.2.1) (f t.1.2.2) := by
      simp only [Q, e1, e2, turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this, hft]
    exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hd (hgp t.2.1 t.2.2.1 t.2.2.2))
  obtain ⟨w, hw, hq⟩ := exists_nat_ne_zero Q hQ w0 hQ0
  let W (e : V × V) : ℝ := w e
  have hW (e) : 0 < W e := Nat.cast_pos.mpr (hw e).1
  let D := (M.weightMatrix W).det
  have hD : D ≠ 0 := M.det_weightMatrix_ne_zero hx hW
  let wz (e : V × V) : ℤ := w e
  -- integer solutions
  let Z (k : Fin 3) (v : V) : ℤ := ((M.weightMatrix wz).updateCol v (M.cornerIndicator ℤ k)).det
  have hZ (k v) : (Z k v : ℝ) = X k W v := by
    simp only [Z, X, Matrix.cramer_apply]
    change (Int.castRingHom ℝ) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, weightMatrix,
        cornerIndicator, wz, W,
      Int.coe_castRingHom]
    split_ifs <;> push_cast <;> rfl
  have eqn (k) : (M.weightMatrix W).mulVec (X k W) = D • M.cornerIndicator ℝ k :=
      Matrix.mulVec_cramer _ _
  let g (k : Fin 3) (v : V) : ℝ := X k W v / D
  have gX (k v) : X k W v = D * g k v := (mul_div_cancel₀ _ hD).symm
  have gin (k) {v} (hv : M.inner v) : ∃ (_ : Fintype (M.Neighbor v)),
      ∑ u : M.Neighbor v, W (v, u) * (g k u - g k v) = 0 := by
    obtain ⟨hf, h⟩ := M.weightMatrix_mulVec_inner (w := W) (X k W) hv
    rw [eqn, Pi.smul_apply, cornerIndicator_inner hv, smul_zero] at h
    refine ⟨hf, mul_left_cancel₀ hD ?_⟩
    rw [mul_zero, Finset.mul_sum, ← neg_eq_zero, h]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun u _ => ?_)
    rw [gX, gX]; ring
  have gout (k j) : g k (M.corner j) = if j = k then 1 else 0 := by
    have := congrFun (eqn k) (M.corner j)
    rw [M.weightMatrix_mulVec_corner _ fun h =>
        M.inner_iff.mp h j rfl, Pi.smul_apply, smul_eq_mul] at this
    simp only [g, this, cornerIndicator, M.corner_injective.eq_iff]
    exact mul_div_cancel_left₀ _ hD
  have g0 (k v) : 0 ≤ g k v := by
    refine le_of_corner_le (M := M) hx (h := g k) (fun {v} hv => ?_) (fun j => ?_) v
    · obtain ⟨hf, h⟩ := gin k hv
      exact ⟨hf, fun u => W (v, u), fun u => hW _, h⟩
    · rw [gout]; split_ifs <;> norm_num
  have g1 (k v) : g k v ≤ 1 := by
    have := le_of_corner_le (M := M) hx (h := fun v => - g k v) (t := -1) (fun {v} hv => ?_)
      (fun j => ?_) v
    · linarith
    · obtain ⟨hf, h⟩ := gin k hv
      refine ⟨hf, fun u => W (v, u), fun u => hW _, ?_⟩
      rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    · rw [gout]; split_ifs <;> norm_num
  have cast (k v) : ((Z k v).natAbs : ℝ) = |D| * g k v := by
    rw [Nat.cast_natAbs, Int.cast_abs, hZ, gX, abs_mul, abs_of_nonneg (g0 k v)]
  have hturn (a b c) : turn (((Z 1 a).natAbs : ℝ), ((Z 2 a).natAbs : ℝ))
      (((Z 1 b).natAbs : ℝ), ((Z 2 b).natAbs : ℝ)) (((Z 1 c).natAbs : ℝ), ((Z 2 c).natAbs : ℝ)) =
      D ^ 2 * turn (g 1 a, g 2 a) (g 1 b, g 2 b) (g 1 c, g 2 c) := by
    rw [cast, cast, cast, cast, cast, cast, ← sq_abs D]
    simp only [turn, cross, Prod.mk_sub_mk]; ring
  have hB : |D| ≤ drawingBound (Fintype.card V) := by
    let n := Fintype.card V
    have hT : Fintype.card T ≤ n ^ 3 := by
      refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
      simp only [Fintype.card_prod, n]; ring
    have hwn (e) : W e ≤ 2 * n ^ 3 + 1 := by
      have : w e ≤ 2 * n ^ 3 + 1 := (hw e).2.trans (by omega)
      change ((w e : ℕ) : ℝ) ≤ _
      exact_mod_cast this
    have ent (i j) : |M.weightMatrix W i j| ≤ ((n * (2 * n ^ 3 + 1) : ℕ) : ℝ) := by
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
      have hK : (1 : ℝ) ≤ 2 * n ^ 3 + 1 := by linarith [pow_nonneg (by linarith : (0:ℝ) ≤ n) 3]
      push_cast
      simp only [weightMatrix]
      split_ifs
      · rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by split_ifs; exacts [(hW _).le, le_rfl])]
        refine (Finset.sum_le_card_nsmul _ _ (2 * (n : ℝ) ^ 3 + 1) fun z _ => ?_).trans ?_
        · split_ifs
          · exact hwn _
          · linarith
        · rw [Finset.card_univ, nsmul_eq_mul]
      · rw [abs_neg, abs_of_pos (hW _)]
        exact (hwn _).trans (le_mul_of_one_le_left (by linarith) hn)
      · rw [abs_zero]; positivity
      · rw [abs_one]; exact one_le_mul_of_one_le_of_one_le hn hK
      · rw [abs_zero]; positivity
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := M.weightMatrix W) ent
    simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at this
    simp only [drawingBound]
    exact_mod_cast this
  refine ⟨fun v => ((Z 1 v).natAbs, (Z 2 v).natAbs), fun v => ?_, ?_, ?_, ?_⟩
  · have key (k) : (Z k v).natAbs ≤ drawingBound (Fintype.card V) := by
      have : ((Z k v).natAbs : ℝ) ≤ drawingBound (Fintype.card V) := by
        rw [cast]
        exact (mul_le_of_le_one_right (abs_nonneg _) (g1 k v)).trans hB
      exact_mod_cast this
    exact ⟨key 1, key 2⟩
  · intro a b c hab hbc hac
    simp only [hturn]
    refine mul_ne_zero (pow_ne_zero 2 hD) fun h => hq ⟨(a, b, c), hab, hbc, hac⟩ ?_
    have : Q ⟨(a, b, c), hab, hbc, hac⟩ W = D ^ 2 * turn (g 1 a, g 2 a) (g 1 b, g 2 b)
        (g 1 c, g 2 c) := by
      simp only [Q, gX, turn, cross, Prod.mk_sub_mk]; ring
    change Q ⟨(a, b, c), hab, hbc, hac⟩ W = 0
    rw [this, h, mul_zero]
  · intro v hv
    obtain ⟨hf, h1⟩ := gin 1 hv
    obtain ⟨hf', h2⟩ := gin 2 hv
    refine ⟨hf, fun u => W (v, u), fun u => hW _, ?_, ?_⟩
    · have := congrArg (|D| * ·) h1
      simp only [Finset.mul_sum, mul_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [cast]; ring
    · have := congrArg (|D| * ·) h2
      simp only [Finset.mul_sum, mul_zero] at this
      rw [← this]
      refine Finset.sum_congr (by ext; simp) fun u _ => ?_
      simp only [cast]; ring
  · simp only [hturn, gout]
    have : (0 : ℝ) < D ^ 2 := by positivity
    simpa [turn, cross] using this

end Solve

end DrawnTriangulation

end

section

/-! #### Planar graphs

`exists_nat_drawing`: a finite graph with a crossing-free straight-line drawing in the real plane
has one at points with natural-number coordinates at most `drawingBound (n + 3)`, where `n` is the
number of vertices. The faces of a triangulated drawing come from the triangulations of integer
point sets in `CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal`.
-/

open Filter Topology

/-- A quadratic function that does not vanish identically has no zero at small positive arguments.
-/
private theorem eventually_quadratic_ne_zero (a b c : ℝ) (h : ∃ s, a + b * s + c * s ^ 2 ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), a + b * e + c * e ^ 2 ≠ 0 := by
  obtain ⟨F, -, hF⟩ := exists_finset_quadratic_roots a b c h
  have : ∀ᶠ e in cofinite, a + b * e + c * e ^ 2 ≠ 0 :=
    (F.finite_toSet.subset fun s hs => hF s (not_not.mp hs))
  exact (this.filter_mono (nhdsNE_le_cofinite 0)).filter_mono
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun x hx => ne_of_gt hx)

/-- Every property that holds near a finite family of points holds for a scaled family of integer
points in general position with different abscissas. -/
private theorem exists_int_noThreeCollinear {N : ℕ} (F0 : Fin N → ℝ × ℝ)
    {E : (Fin N → ℝ × ℝ) → Prop}
    (hE : ∀ᶠ F in 𝓝 F0, E F) : ∃ (P : Fin N → ℤ × ℤ) (M : ℝ), 0 < M ∧
      E (fun v => (((P v).1 : ℝ) / M, ((P v).2 : ℝ) / M)) ∧
      Function.Injective (fun v => ((P v).1 : ℝ)) ∧
      DrawnTriangulation.NoThreeCollinear (fun v => (((P v).1 : ℝ), ((P v).2 : ℝ))) := by
  let K (e : ℝ) (v : Fin N) : ℝ × ℝ :=
    ((F0 v).1 + e * (v.val : ℝ), (F0 v).2 + e * (v.val : ℝ) ^ 2)
  have hK : Tendsto K (𝓝[>] 0) (𝓝 F0) := by
    have : Continuous K := by fun_prop
    have h := this.tendsto 0
    rw [show K 0 = F0 by funext v; simp [K]] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ne {a b : Fin N} (h : a ≠ b) : (a.val : ℝ) - b.val ≠ 0 :=
    sub_ne_zero.mpr fun e => h (Fin.ext (Nat.cast_injective e))
  have g1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ a b : Fin N, a ≠ b → (K e a).1 ≠ (K e b).1 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => (h hab).elim
    filter_upwards [eventually_quadratic_ne_zero ((F0 a).1 - (F0 b).1) ((a.val : ℝ) - b.val) 0
      (by
        by_contra! hc
        have h0 := hc 0
        have h1 := hc 1
        exact ne hab (by linarith))] with e he _ h
    apply he
    simp only [K] at h
    linarith
  have g2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ a b c : Fin N, a ≠ b → b ≠ c → a ≠ c →
      turn (K e a) (K e b) (K e c) ≠ 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c => ?_
    by_cases h : a ≠ b ∧ b ≠ c ∧ a ≠ c
    · obtain ⟨hab, hbc, hac⟩ := h
      let x (v : Fin N) := (v.val : ℝ)
      filter_upwards [eventually_quadratic_ne_zero (turn (F0 a) (F0 b) (F0 c))
        (((F0 b).1 - (F0 a).1) * (x c ^ 2 - x a ^ 2) + (x b - x a) * ((F0 c).2 - (F0 a).2) -
          ((F0 b).2 - (F0 a).2) * (x c - x a) - (x b ^ 2 - x a ^ 2) * ((F0 c).1 - (F0 a).1))
        ((x b - x a) * (x c - x a) * (x c - x b)) (by
          by_contra! hc
          have h0 := hc 0
          have h1 := hc 1
          have h2 := hc (-1)
          exact mul_ne_zero (mul_ne_zero (ne hab.symm) (ne hac.symm)) (ne hbc.symm)
            (by linarith))] with e he _ _ _ h
      apply he
      rw [← h]
      simp only [K, x, turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
    · exact Eventually.of_forall fun _ h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ := ((g1.and g2).and (hK.eventually hE.eventually_nhds)).exists
  have o1 : ∀ᶠ F in 𝓝 (K e), ∀ a b : Fin N, a ≠ b → (F a).1 ≠ (F b).1 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => (h hab).elim
    have hc : Continuous fun F : Fin N → ℝ × ℝ => (F a).1 - (F b).1 := by fun_prop
    filter_upwards [(hc.tendsto (K e)).eventually_ne (sub_ne_zero.mpr (h1 a b hab))] with F hF _ h
    exact hF (sub_eq_zero.mpr h)
  have o2 : ∀ᶠ F in 𝓝 (K e), ∀ a b c : Fin N, a ≠ b → b ≠ c → a ≠ c →
      turn (F a) (F b) (F c) ≠ 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c => ?_
    by_cases h : a ≠ b ∧ b ≠ c ∧ a ≠ c
    · have hc : Continuous fun F : Fin N → ℝ × ℝ => turn (F a) (F b) (F c) := by
        simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; fun_prop
      filter_upwards [(hc.tendsto (K e)).eventually_ne (h2 a b c h.1 h.2.1 h.2.2)] with F hF _ _ _
      exact hF
    · exact Eventually.of_forall fun _ h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  have hd : DenseRange fun (q : Fin N → ℚ × ℚ) v => (((q v).1 : ℝ), ((q v).2 : ℝ)) :=
    DenseRange.piMap fun _ => (Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast
  obtain ⟨q, ⟨q1, q2⟩, q3⟩ := hd.mem_nhds ((h3.and o1).and o2)
  let M : ℕ := ∏ v, (q v).1.den * (q v).2.den
  have hM : 0 < M := Finset.prod_pos fun v _ => Nat.mul_pos (q v).1.pos (q v).2.pos
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have int (r : ℚ) (h : r.den ∣ M) : ∃ z : ℤ, (z : ℝ) = M * (r : ℝ) := by
    obtain ⟨k, hk⟩ := h
    refine ⟨r.num * k, ?_⟩
    have : ((r.num * k : ℤ) : ℚ) = M * r := by
      rw [hk]; push_cast
      calc (r.num : ℚ) * k = k * (r * r.den) := by rw [Rat.mul_den_eq_num]; ring
        _ = _ := by ring
    exact_mod_cast this
  have dv (v : Fin N) := Finset.dvd_prod_of_mem (fun v => (q v).1.den * (q v).2.den)
      (Finset.mem_univ v)
  choose a ha using fun v => int (q v).1 ((Nat.dvd_mul_right _ _).trans (dv v))
  choose b hb using fun v => int (q v).2 ((Nat.dvd_mul_left _ _).trans (dv v))
  refine ⟨fun v => (a v, b v), M, hM', ?_, ?_, ?_⟩
  · convert q1 using 2 with v
    simp only [ha, hb]
    rw [mul_div_cancel_left₀ _ hM'.ne', mul_div_cancel_left₀ _ hM'.ne']
  · intro u v h
    by_contra hn
    apply q2 u v hn
    simp only [ha] at h
    exact mul_left_cancel₀ hM'.ne' h
  · intro u v w h1 h2 h3 h
    apply q3 u v w h1 h2 h3
    simp only [ha, hb] at h
    have : (M : ℝ) ^ 2 * turn (((q u).1 : ℝ), ((q u).2 : ℝ)) (((q v).1 : ℝ), ((q v).2 : ℝ))
        (((q w).1 : ℝ), ((q w).2 : ℝ)) = 0 := by
      rw [← h]; simp only [turn, cross, Prod.mk_sub_mk]; ring
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hM'.ne')

open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter
open MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation (SegmentsMeetAtEndpoints point
  coord)

/-- `turn` and `Orient` agree. -/
private theorem turn_eq_orient {n : ℕ} (pts : Fin n → ℝ × ℝ) (a b c : Fin n) :
    turn (pts a) (pts b) (pts c) = Orient pts a b c := rfl

/-- Inside a triangle there is a point from which `q` is seen past all given points. Mirrors the
private lemma of this name in
`CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter`. -/
private theorem exists_generic_start {n : ℕ} {A B C G q : ℝ × ℝ} {pts : Fin n → ℝ × ℝ}
    (h : 0 < turn A B C)
    (hG : G ∈ interior (convexHull ℝ {A, B, C})) :
    ∃ p ∈ interior (convexHull ℝ {A, B, C}), ∀ w, pts w ∉ openSegment ℝ p q := by
  let P (e : ℝ) : ℝ × ℝ := (G.1 + e * (B.1 - A.1) + e ^ 2 * (C.1 - A.1),
    G.2 + e * (B.2 - A.2) + e ^ 2 * (C.2 - A.2))
  have e1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), P e ∈ interior (convexHull ℝ {A, B, C}) := by
    have hc : Continuous P := by fun_prop
    exact ((hc.tendsto 0).eventually (isOpen_interior.mem_nhds (by simpa [P] using hG))).filter_mono
      nhdsWithin_le_nhds
  have e2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), P e ≠ q := by
    by_cases h1 : ∃ s, (G.1 - q.1) + (B.1 - A.1) * s + (C.1 - A.1) * s ^ 2 ≠ 0
    · filter_upwards [eventually_quadratic_ne_zero _ _ _ h1] with e he h2
      exact he (by have := congrArg Prod.fst h2; simp only [P] at this; linarith)
    · by_cases h2 : ∃ s, (G.2 - q.2) + (B.2 - A.2) * s + (C.2 - A.2) * s ^ 2 ≠ 0
      · filter_upwards [eventually_quadratic_ne_zero _ _ _ h2] with e he h2
        exact he (by have := congrArg Prod.snd h2; simp only [P] at this; linarith)
      · push Not at h1 h2
        have a1 : B.1 - A.1 = 0 := by linarith [h1 1, h1 (-1)]
        have a2 : B.2 - A.2 = 0 := by linarith [h2 1, h2 (-1)]
        simp [turn, cross, a1, a2] at h
  have e3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ w, pts w ≠ q → cross (P e - q) (pts w - q) ≠ 0 := by
    refine eventually_all.mpr fun w => ?_
    by_cases hw : pts w = q
    · exact Eventually.of_forall fun _ h => (h hw).elim
    let u := pts w - q
    filter_upwards [eventually_quadratic_ne_zero (cross (G - q) u) (cross (B - A) u)
        (cross (C - A) u) (by
      by_contra! hc
      have h0 := hc 0
      have h1 := hc 1
      have h2 := hc (-1)
      have a1 : cross (B - A) u = 0 := by linarith
      have a2 : cross (C - A) u = 0 := by linarith
      simp only [cross] at a1 a2
      simp only [turn, cross] at h
      apply hw
      refine Prod.ext (sub_eq_zero.mp (mul_left_cancel₀ h.ne' ?_))
        (sub_eq_zero.mp (mul_left_cancel₀ h.ne' ?_))
      · change _ * u.1 = _
        linear_combination (C - A).1 * a1 - (B - A).1 * a2
      · change _ * u.2 = _
        linear_combination (C - A).2 * a1 - (B - A).2 * a2)] with e he _ h
    apply he
    rw [← h]
    simp only [P, u, cross, Prod.fst_sub, Prod.snd_sub]; ring
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and e3).exists
  refine ⟨P e, h1, fun w hw => ?_⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := hw
  have hz : pts w - q = a • (P e - q) := by
    rw [← he, show b = 1 - a by linarith]; module
  by_cases hq : pts w = q
  · rw [hq, sub_self] at hz
    exact h2 (sub_eq_zero.mp ((smul_eq_zero.mp hz.symm).resolve_left ha.ne'))
  · apply h3 w hq
    rw [hz]; simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Three points around the square of half-width `L`. -/
private noncomputable def outerTriangle (L : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(-(4 * L), -L), (4 * L, -L), (0, 4 * L)]

/-- The points of the square are on the left of the sides of the outer triangle. -/
private theorem turn_outerTriangle_pos {L : ℝ} {p : ℝ × ℝ} (h1 : |p.1| < L) (h2 : |p.2| < L)
    (k : Fin 3) :
    0 < turn (outerTriangle L k) (outerTriangle L (k + 1)) p := by
  have hL : 0 < L := (abs_nonneg _).trans_lt h1
  obtain ⟨a, b⟩ := abs_lt.mp h1
  obtain ⟨c, d⟩ := abs_lt.mp h2
  fin_cases k
  · change 0 < turn (-(4 * L), -L) (4 * L, -L) p
    have : turn (-(4 * L), -L) (4 * L, -L) p = 8 * L * (p.2 + L) := by
      simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  · change 0 < turn (4 * L, -L) (0, 4 * L) p
    have : turn (4 * L, -L) (0, 4 * L) p = L * (16 * L - 4 * p.2 - 5 * p.1) := by
      simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact mul_pos hL (by linarith)
  · change 0 < turn (0, 4 * L) (-(4 * L), -L) p
    have : turn (0, 4 * L) (-(4 * L), -L) p = L * (16 * L - 4 * p.2 + 5 * p.1) := by
      simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]; exact mul_pos hL (by linarith)

/-- The outer triangle is counterclockwise. -/
private theorem turn_outerTriangle_self_pos {L : ℝ} (hL : 0 < L) (k : Fin 3) :
    0 < turn (outerTriangle L k) (outerTriangle L (k + 1)) (outerTriangle L (k + 2)) := by
  have h : 0 < 40 * L ^ 2 := by positivity
  fin_cases k
  · change 0 < turn (-(4 * L), -L) (4 * L, -L) (0, 4 * L)
    convert h using 1; simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
  · change 0 < turn (4 * L, -L) (0, 4 * L) (-(4 * L), -L)
    convert h using 1; simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
  · change 0 < turn (0, 4 * L) (-(4 * L), -L) (4 * L, -L)
    convert h using 1; simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; ring

/-- A drawing can be moved to integer points in general position inside a triangle, without
crossings. -/
private theorem exists_int_drawing {m : ℕ} (H : SimpleGraph (Fin m)) (hp : H.IsPlanar) :
    ∃ P : Fin (m + 3) → ℤ × ℤ, Function.Injective (fun v => ((P v).1 : ℝ)) ∧
      DrawnTriangulation.NoThreeCollinear (fun v => (((P v).1 : ℝ), ((P v).2 : ℝ))) ∧
      (∀ u v w z, H.Adj u v → H.Adj w z →
        ¬ Crosses (fun v => (((P v).1 : ℝ), ((P v).2 : ℝ))) (Fin.castAdd 3 u) (Fin.castAdd 3 v)
          (Fin.castAdd 3 w) (Fin.castAdd 3 z)) ∧
      ∀ (k : Fin 3) (v : Fin (m + 3)), ((∃ u, v = Fin.castAdd 3 u) ∨ v = Fin.natAdd m (k + 2)) →
        0 < turn ((P (Fin.natAdd m k)).1, (P (Fin.natAdd m k)).2)
          ((P (Fin.natAdd m (k + 1))).1, (P (Fin.natAdd m (k + 1))).2) ((P v).1, (P v).2) := by
  classical
  obtain ⟨f, hf, hm⟩ : ∃ f : Fin m → ℝ × ℝ, Function.Injective f ∧
      ∀ ⦃v w x y⦄, H.Adj v w → H.Adj x y → ({v, w} : Set (Fin m)) ≠ {x, y} →
        SimpleGraph.Segment (f v) (f w) ∩ SimpleGraph.Segment (f x) (f y) ⊆
          ({f v, f w} : Set (ℝ × ℝ)) ∩ {f x, f y} := by
    rcases hp with h | ⟨f, hf, -, hm⟩
    · have : IsEmpty (Fin m) := not_nonempty_iff.mp h
      exact ⟨fun v => isEmptyElim v, fun v => isEmptyElim v, fun v => isEmptyElim v⟩
    · exact ⟨f, hf, hm⟩
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 < L ∧ ∀ v, |(f v).1| < L ∧ |(f v).2| < L := by
    let g (v : Fin m) : ℝ := |(f v).1| + |(f v).2|
    refine ⟨∑ v, g v + 1, by positivity, fun v => ?_⟩
    have := Finset.single_le_sum (f := g) (fun v _ => by positivity) (Finset.mem_univ v)
    simp only [g] at this ⊢
    constructor <;> linarith [abs_nonneg (f v).1, abs_nonneg (f v).2]
  let F0 : Fin (m + 3) → ℝ × ℝ := Fin.addCases f (outerTriangle L)
  let E (F : Fin (m + 3) → ℝ × ℝ) : Prop :=
    (∀ u v w z : Fin m, H.Adj u v → H.Adj w z → u ≠ w → u ≠ z → v ≠ w → v ≠ z →
      ∃ (l : ℝ × ℝ →L[ℝ] ℝ) (c : ℝ), l (F (Fin.castAdd 3 u)) < c ∧ l (F (Fin.castAdd 3 v)) < c ∧
        c < l (F (Fin.castAdd 3 w)) ∧ c < l (F (Fin.castAdd 3 z))) ∧
    ∀ (k : Fin 3) (v : Fin (m + 3)), ((∃ u, v = Fin.castAdd 3 u) ∨ v = Fin.natAdd m (k + 2)) →
      0 < turn (F (Fin.natAdd m k)) (F (Fin.natAdd m (k + 1))) (F v)
  have hE : ∀ᶠ F in 𝓝 F0, E F := by
    refine Filter.Eventually.and ?_ ?_
    · refine eventually_all.mpr fun u => eventually_all.mpr fun v => eventually_all.mpr fun w =>
        eventually_all.mpr fun z => ?_
      by_cases h : H.Adj u v ∧ H.Adj w z ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z
      swap
      · exact Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 => (h ⟨h1, h2, h3, h4, h5, h6⟩).elim
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      have hd : Disjoint (segment ℝ (f u) (f v)) (segment ℝ (f w) (f z)) := by
        rw [Set.disjoint_left]
        intro p hp hq
        have hne : ({u, v} : Set (Fin m)) ≠ {w, z} := by
          intro he
          have : u ∈ ({w, z} : Set (Fin m)) := he ▸ Set.mem_insert u _
          exact this.elim h3 h4
        have := hm h1 h2 hne (by rw [segment_eq_segment, segment_eq_segment]; exact ⟨hp, hq⟩)
        rcases this with ⟨rfl | rfl, he | he⟩
        exacts [h3 (hf he), h4 (hf he), h5 (hf he), h6 (hf he)]
      have cpt (a b : ℝ × ℝ) : IsCompact (segment ℝ a b) := by
        rw [← convexHull_pair]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
      obtain ⟨l, s, t, k1, k2, k3⟩ := geometric_hahn_banach_compact_closed (convex_segment _ _)
        (cpt (f u) (f v)) (convex_segment _ _) (cpt (f w) (f z)).isClosed hd
      have ev (j : Fin m) : Tendsto (fun F : Fin (m + 3) → ℝ × ℝ => l (F (Fin.castAdd 3 j))) (𝓝 F0)
          (𝓝 (l (f j))) := by
        have : Continuous fun F : Fin (m + 3) → ℝ × ℝ => l (F (Fin.castAdd 3 j)) :=
          l.continuous.comp (continuous_apply _)
        simpa [F0] using this.tendsto F0
      filter_upwards [(ev u).eventually_lt_const (k1 _ (left_mem_segment _ _ _)),
        (ev v).eventually_lt_const (k1 _ (right_mem_segment _ _ _)),
        (ev w).eventually_const_lt (k2.trans (k3 _ (left_mem_segment _ _ _))),
        (ev z).eventually_const_lt (k2.trans (k3 _ (right_mem_segment _ _ _)))]
        with F a1 a2 a3 a4 _ _ _ _ _ _
      exact ⟨l, s, a1, a2, a3, a4⟩
    · refine eventually_all.mpr fun k => eventually_all.mpr fun v => ?_
      by_cases h : (∃ u, v = Fin.castAdd 3 u) ∨ v = Fin.natAdd m (k + 2)
      swap
      · exact Eventually.of_forall fun _ h' => (h h').elim
      have hc : Continuous fun F : Fin (m + 3) → ℝ × ℝ => turn (F (Fin.natAdd m k))
          (F (Fin.natAdd m (k + 1))) (F v) := by
        simp only [turn, cross, Prod.fst_sub, Prod.snd_sub]; fun_prop
      refine ((hc.tendsto F0).eventually_const_lt ?_).mono fun _ h _ => h
      rcases h with ⟨u, rfl⟩ | rfl <;>
        simp only [F0, Fin.addCases_left, Fin.addCases_right]
      · exact turn_outerTriangle_pos (hL u).1 (hL u).2 k
      · exact turn_outerTriangle_self_pos hL0 k
  obtain ⟨P, M, hM, ⟨h1, h2⟩, h3, h4⟩ := exists_int_noThreeCollinear F0 hE
  refine ⟨P, h3, h4, fun u v w z huv hwz hcr => ?_, fun k v => ?_⟩
  · obtain ⟨-, -, a1, a2, a3, a4⟩ := hcr.distinct
    obtain ⟨l, c, b1, b2, b3, b4⟩ := h1 u v w z huv hwz (ne_of_apply_ne _ a1) (ne_of_apply_ne _ a2)
      (ne_of_apply_ne _ a3) (ne_of_apply_ne _ a4)
    obtain ⟨t, s, t0, t1, s0, s1, e⟩ : ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
        (1 - t) • (((P (Fin.castAdd 3 u)).1 : ℝ), ((P (Fin.castAdd 3 u)).2 : ℝ)) +
          t • (((P (Fin.castAdd 3 v)).1 : ℝ), ((P (Fin.castAdd 3 v)).2 : ℝ)) =
        (1 - s) • (((P (Fin.castAdd 3 w)).1 : ℝ), ((P (Fin.castAdd 3 w)).2 : ℝ)) +
          s • (((P (Fin.castAdd 3 z)).1 : ℝ), ((P (Fin.castAdd 3 z)).2 : ℝ)) :=
      ⟨_, _, crossParam_spec hcr.1 hcr.2⟩
    have sc (p : ℤ × ℤ) : (((p.1 : ℝ) / M, (p.2 : ℝ) / M) : ℝ × ℝ) =
        M⁻¹ • ((p.1 : ℝ), (p.2 : ℝ)) := by
      ext <;> simp [div_eq_inv_mul]
    have e' := congrArg l e
    simp only [map_add, map_smul, smul_eq_mul] at e'
    simp only [sc, map_smul, smul_eq_mul] at b1 b2 b3 b4
    have hM' := inv_pos.mpr hM
    have e2 := congrArg (M⁻¹ * ·) e'
    simp only [mul_add] at e2
    have c1 := mul_lt_mul_of_pos_left b1 (sub_pos.mpr t1)
    have c2 := mul_lt_mul_of_pos_left b2 t0
    have c3 := mul_lt_mul_of_pos_left b3 (sub_pos.mpr s1)
    have c4 := mul_lt_mul_of_pos_left b4 s0
    linarith
  · intro hv
    have := h2 k v hv
    have e : turn (((P (Fin.natAdd m k)).1 : ℝ) / M, ((P (Fin.natAdd m k)).2 : ℝ) / M)
        (((P (Fin.natAdd m (k + 1))).1 : ℝ) / M, ((P (Fin.natAdd m (k + 1))).2 : ℝ) / M)
        (((P v).1 : ℝ) / M, ((P v).2 : ℝ) / M) =
        M⁻¹ ^ 2 * turn (((P (Fin.natAdd m k)).1 : ℝ), ((P (Fin.natAdd m k)).2 : ℝ))
          (((P (Fin.natAdd m (k + 1))).1 : ℝ), ((P (Fin.natAdd m (k + 1))).2 : ℝ))
          (((P v).1 : ℝ), ((P v).2 : ℝ)) := by
      simp only [turn, cross, Prod.mk_sub_mk, div_eq_mul_inv]; ring
    rw [e] at this
    exact pos_of_mul_pos_right this (by positivity)

/-- The point-set instance listing the given integer points. -/
private def pointInstance {N : ℕ} (P : Fin N → ℤ × ℤ) : FlipDistancePointSetTriangulationInstance :=
  (N, List.ofFn fun v => (((P v).1.toNat, (-(P v).1).toNat), ((P v).2.toNat, (-(P v).2).toNat)),
    [], [], 1)

/-- The points of `pointInstance`. -/
private theorem point_pointInstance {N : ℕ} (P : Fin N → ℤ × ℤ) (v : Fin N) :
    point (pointSet (pointInstance P)) v = (((P v).1 : ℝ), ((P v).2 : ℝ)) := by
  have (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  simp only [point, coord, pointSet, pointInstance]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_ofFn, this]

/-- A planar graph is a subgraph of a triangulated drawing with three more vertices. -/
private theorem exists_drawnTriangulation {m : ℕ} (H : SimpleGraph (Fin m)) (hp : H.IsPlanar) :
    ∃ M : DrawnTriangulation (Fin (m + 3)), M.EulerBound ∧ Function.Injective (fun v =>
        (M.point v).1) ∧
      DrawnTriangulation.NoThreeCollinear M.point ∧ ∀ u v, H.Adj u v → M.adj (Fin.castAdd 3 u)
          (Fin.castAdd 3 v) := by
  classical
  obtain ⟨P, hx, hg, hc, hin⟩ := exists_int_drawing H hp
  let i := pointInstance P
  let pts : Fin (m + 3) → ℝ × ℝ := point (pointSet i)
  have hpt : pts = fun v => (((P v).1 : ℝ), ((P v).2 : ℝ)) := funext (point_pointInstance P)
  rw [← hpt] at hg hc
  have hx' : Function.Injective fun v => (pts v).1 := by rw [hpt]; exact hx
  have hi : Function.Injective pts := fun a b h => hx' (congrArg Prod.fst h)
  have hor {a b c : Fin (m + 3)} : turn (pts a) (pts b) (pts c) = Orient pts a b c :=
    turn_eq_orient _ _ _ _
  have hgp : GeneralPosition (point (pointSet i)) := by
    refine ⟨hi, fun u v w h1 h2 h3 => ?_⟩
    rw [collinear_iff_cross_eq_zero]
    exact fun h => hg h1 h2 h3 ((turn_eq_orient pts u v w).trans h)
  let o (k : Fin 3) : Fin (m + 3) := Fin.natAdd m k
  have ho : Function.Injective o := fun a b h => Fin.natAdd_injective _ _ h
  have split (v : Fin (m + 3)) : (∃ u, v = Fin.castAdd 3 u) ∨ ∃ k, v = o k := by
    refine Fin.addCases (fun u => Or.inl ⟨u, rfl⟩) (fun k => Or.inr ⟨k, rfl⟩) v
  have nio (u : Fin m) (k : Fin 3) : Fin.castAdd 3 u ≠ o k := by
    intro h; have := congrArg Fin.val h; simp [o] at this; omega
  have inside (k : Fin 3) {v : Fin (m + 3)} (h1 : v ≠ o k) (h2 : v ≠ o (k + 1)) :
      0 < Orient pts (o k) (o (k + 1)) v := by
    rw [← hor, hpt]
    refine hin k v ((split v).imp_right ?_)
    rintro ⟨j, rfl⟩
    have : j ≠ k ∧ j ≠ k + 1 := ⟨fun h => h1 (h ▸ rfl), fun h => h2 (h ▸ rfl)⟩
    rw [show j = k + 2 by omega]
  -- a triangulation containing the outerTriangle and the drawing
  let T0 : SimpleGraph (Fin i.1) := H.map (Fin.castAddEmb 3)
  have hT0 : SegmentsMeetAtEndpoints (pointSet i) T0 := by
    rw [segmentsMeetAtEndpoints_iff_not_crosses hgp]
    rintro a b c d ⟨-, u, v, h1, rfl, rfl⟩ ⟨-, w, z, h2, rfl, rfl⟩
    exact hc u v w z h1 h2
  obtain ⟨T, hle, hT⟩ : ∃ T, T0 ≤ T ∧ IsTriangulation i T := by
    have : Finite (SimpleGraph (Fin i.1)) := inferInstance
    exact Finite.exists_le_maximal hT0
  have hnc := (isTriangulation_iff hgp T).mp hT
  have frameAdj (k : Fin 3) : T.Adj (o k) (o (k + 1)) := by
    by_contra hn
    have hk : o k ≠ o (k + 1) := ho.ne (by omega)
    obtain ⟨x, y, -, hcr⟩ := hnc.2 _ _ hk hn
    obtain ⟨-, -, d1, d2, d3, d4⟩ := hcr.distinct
    have h1 := inside k d1.symm d3.symm
    have h2 := inside k d2.symm d4.symm
    rcases hcr.2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact lt_asymm h h2
    · exact lt_asymm h h1
  have closed {a b c : Fin (m + 3)} (h : EmptyTri pts T a b c) {v : Fin (m + 3)}
      (hv : pts v ∈ convexHull ℝ {pts a, pts b, pts c}) : v = a ∨ v = b ∨ v = c := by
    by_contra! hn
    exact h.not_mem_closed_of_ne hgp hn.1 hn.2.1 hn.2.2 hv
  have at_vertex (v : Fin (m + 3)) : pts v ∈ convexHull ℝ (Set.range pts) :=
    subset_convexHull ℝ _ ⟨v, rfl⟩
  have full {a b : Fin (m + 3)} (h : T.Adj a b) (hio : (∀ k, a ≠ o k) ∨ ∀ k, b ≠ o k) :
      ∃ p, 0 < Orient pts a b p := by
    have hab := T.ne_of_adj h
    -- weights of an inner end in the outerTriangle
    have key {c : Fin (m + 3)} (hc : ∀ k, c ≠ o k) (hc0 : Orient pts a b c = 0) :
        ∃ k, 0 < Orient pts a b (o k) := by
      by_contra! hn
      have w (k : Fin 3) := inside k (hc k) (hc (k + 1))
      have e : Orient pts (o 1) (o 2) c * Orient pts a b (o 0) +
          Orient pts (o 2) (o 0) c * Orient pts a b (o 1) +
          Orient pts (o 0) (o 1) c * Orient pts a b (o 2) =
          Orient pts (o 0) (o 1) (o 2) * Orient pts a b c := by
        simp only [← hor, turn, cross, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hc0, mul_zero] at e
      have w0 := w 0
      have w1 := w 1
      have w2 := w 2
      change 0 < Orient pts (o 0) (o 1) c at w0
      change 0 < Orient pts (o 1) (o 2) c at w1
      change 0 < Orient pts (o 2) (o 0) c at w2
      have z0 : Orient pts a b (o 0) = 0 := by
        nlinarith [mul_nonneg w1.le (neg_nonneg.mpr (hn 0)),
            mul_nonneg w2.le (neg_nonneg.mpr (hn 1)),
          mul_nonneg w0.le (neg_nonneg.mpr (hn 2)), hn 0]
      have z1 : Orient pts a b (o 1) = 0 := by
        nlinarith [mul_nonneg w1.le (neg_nonneg.mpr (hn 0)),
            mul_nonneg w2.le (neg_nonneg.mpr (hn 1)),
          mul_nonneg w0.le (neg_nonneg.mpr (hn 2)), hn 1]
      have hz (k : Fin 3) (h0 : Orient pts a b (o k) = 0) : o k = a ∨ o k = b := by
        by_contra! hk
        exact orient_ne_zero hgp hab hk.2.symm hk.1.symm h0
      have n01 : o 0 ≠ o 1 := ho.ne (by decide)
      rcases hz 0 z0 with h0 | h0 <;> rcases hz 1 z1 with h1 | h1
      · exact n01 (h0.trans h1.symm)
      · rcases hio with h | h
        · exact h 0 h0.symm
        · exact h 1 h1.symm
      · rcases hio with h | h
        · exact h 1 h1.symm
        · exact h 0 h0.symm
      · exact n01 (h0.trans h1.symm)
    rcases hio with h | h
    · obtain ⟨k, hk⟩ := key h (orient_self_right pts a b)
      exact ⟨_, hk⟩
    · obtain ⟨k, hk⟩ := key h (orient_self_mid pts a b)
      exact ⟨_, hk⟩
  have hn3 : 3 ≤ i.1 := by change 3 ≤ m + 3; omega
  have around (P' : Fin (m + 3) → Fin (m + 3) → Fin (m + 3) → Prop)
      (hrot : ∀ {a b c}, P' a b c → P' b c a) {a b c v} (h : EmptyTri pts T a b c)
      (hv : pts v ∈ convexHull ℝ {pts a, pts b, pts c}) (hP : P' a b c) :
      ∃ u w, EmptyTri pts T v u w ∧ P' v u w := by
    rcases closed h hv with rfl | rfl | rfl
    · exact ⟨_, _, h, hP⟩
    · exact ⟨_, _, h.cyclic, hrot hP⟩
    · exact ⟨_, _, h.cyclic.cyclic, hrot (hrot hP)⟩
  let M : DrawnTriangulation (Fin (m + 3)) :=
    { adj := T.Adj
      symm := fun h => h.symm
      irrefl := fun h => T.ne_of_adj h rfl
      face := EmptyTri pts T
      inner := fun v => ∀ k, v ≠ o k
      point := pts
      face_rotate := fun h => h.cyclic
      face_adj := fun h => h.2.1
      face_pos := fun h => by rw [hor]; exact h.1
      face_unique := fun h1 h2 => h1.unique_left hgp hT.prop h2
      exists_face := fun h1 h2 => exists_emptyTri_left hgp hT h1 (full h1 h2)
      exists_adj := fun {v} _ => by
        obtain ⟨a, b, c, h1, h2⟩ := emptyTri_cover hgp hn3 hT (at_vertex v)
        obtain ⟨u, w, h, -⟩ := around (fun _ _ _ => True) (fun _ => trivial) h1 h2 trivial
        exact ⟨u, h.2.1⟩
      corner := o
      corner_injective := ho
      inner_iff := Iff.rfl
      exists_corner_face := fun k => exists_emptyTri_left hgp hT (frameAdj k)
        ⟨o (k + 2), inside k (ho.ne (by omega)) (ho.ne (by omega))⟩
      not_corner_face := fun k c h => by
        have h1 := h.1
        have h2 := inside k (h.distinct.2.1.symm) (h.distinct.2.2.symm)
        rw [orient_swap_ab] at h1
        change 0 < -Orient pts (o k) (o (k + 1)) c at h1
        linarith
      face_connected := fun P' hrot hstep {a b c} h hP {v} _ => by
        obtain ⟨G, hG⟩ := h.interior_nonempty
        obtain ⟨p, hp, hav⟩ := exists_generic_start (pts := pts) (q := pts v)
          (show 0 < turn (pts a) (pts b) (pts c) by rw [hor]; exact h.1) hG
        obtain ⟨x, y, z, h1, h2, h3⟩ := walk_emptyTri hgp hT (at_vertex v) P'
          (fun _ _ _ h => hrot h) (fun _ _ _ _ h1 h2 _ h3 => hstep h1 h2 h3) hav h hp hP
        exact around P' hrot h1 h2 h3 }
  refine ⟨M, ?_, hx', hg, fun u v h =>
    hle ⟨(Fin.castAdd_injective m 3).ne h.ne, u, v, h, rfl, rfl⟩⟩
  -- count the directed edges
  have hpl : T.IsPlanar := Or.inr ⟨pts, hi, fun _ _ h => hi.ne h.ne, fun a b c d h1 h2 hne =>
    hT.prop h1 h2 fun h => hne (by
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Set.pair_comm _ _)⟩
  have hdeg := (hpl.degree_sum_bounds T (by rw [Fintype.card_fin]; exact hn3)).1
  rw [Fintype.card_fin, ← T.dart_card_eq_sum_degrees] at hdeg
  have hin : Nat.card {v // M.inner v} = m := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun u : Fin m => (⟨Fin.castAdd 3 u, nio u⟩ : {v // M.inner v}))
      ⟨fun u v h => Fin.castAdd_injective m 3 (congrArg Subtype.val h), fun v => ?_⟩)).symm.trans
        (Nat.card_fin m)
    rcases split v.1 with ⟨u, hu⟩ | ⟨k, hk⟩
    · exact ⟨u, Subtype.ext hu.symm⟩
    · exact (v.2 k hk).elim
  let g : M.faceTriples ⊕ Fin 3 → T.Dart := Sum.elim (fun t => ⟨(t.1.1, t.1.2.1), M.face_adj t.2⟩)
    fun k => ⟨(o (k + 1), o k), (frameAdj k).symm⟩
  have hg' : Function.Injective g := by
    rintro (⟨⟨a, b, c⟩, h⟩ | k) (⟨⟨a', b', c'⟩, h'⟩ | j) he
    · have e1 : a = a' := congrArg (fun d : T.Dart => d.fst) he
      have e2 : b = b' := congrArg (fun d : T.Dart => d.snd) he
      subst e1 e2
      have e3 : c = c' := M.face_unique h h'
      subst e3; rfl
    · have e1 : a = o (j + 1) := congrArg (fun d : T.Dart => d.fst) he
      have e2 : b = o j := congrArg (fun d : T.Dart => d.snd) he
      subst e1 e2
      exact (M.not_corner_face _ _ h).elim
    · have e1 : o (k + 1) = a' := congrArg (fun d : T.Dart => d.fst) he
      have e2 : o k = b' := congrArg (fun d : T.Dart => d.snd) he
      subst e1 e2
      exact (M.not_corner_face _ _ h').elim
    · exact congrArg Sum.inr (ho (congrArg (fun d : T.Dart => d.snd) he))
  have hcard := Nat.card_le_card_of_injective g hg'
  rw [Nat.card_sum, Nat.card_fin, Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hcard
  change M.faceTriples.ncard ≤ 3 * (2 * Nat.card {v // M.inner v} + 1)
  rw [hin]
  change _ ≤ 6 * (m + 3) - 12 at hdeg
  omega

/-- **Planar graphs have small integer drawings.** A finite graph with a crossing-free straight-line
drawing in the real plane has an injective one at points with natural-number coordinates at most
`drawingBound (n + 3)`, where `n` is the number of vertices: the segments of two different edges
meet only at common ends.

The bound is derived here. -/
private theorem exists_nat_drawing {V : Type*} [Fintype V] (H : SimpleGraph V) (hp : H.IsPlanar) :
    ∃ f : V → ℕ × ℕ, Function.Injective f ∧
      (∀ ⦃u v w z⦄, H.Adj u v → H.Adj w z → ({u, v} : Set V) ≠ {w, z} →
        SimpleGraph.Segment (((f u).1 : ℝ), ((f u).2 : ℝ)) (((f v).1 : ℝ), ((f v).2 : ℝ)) ∩
          SimpleGraph.Segment (((f w).1 : ℝ), ((f w).2 : ℝ)) (((f z).1 : ℝ), ((f z).2 : ℝ)) ⊆
          ({(((f u).1 : ℝ), ((f u).2 : ℝ)), (((f v).1 : ℝ), ((f v).2 : ℝ))} : Set (ℝ × ℝ)) ∩
            {(((f w).1 : ℝ), ((f w).2 : ℝ)), (((f z).1 : ℝ), ((f z).2 : ℝ))}) ∧
      ∀ v, (f v).1 ≤ DrawnTriangulation.drawingBound (Fintype.card V + 3) ∧ (f v).2 ≤
          DrawnTriangulation.drawingBound (Fintype.card V + 3) := by
  classical
  let e := Fintype.equivFin V
  let K : SimpleGraph (Fin (Fintype.card V)) := H.map e.toEmbedding
  have hK : K.IsPlanar := by
    rcases hp with h | ⟨f, hf, -, hm⟩
    · exact Or.inl fun ⟨v⟩ => h ⟨e.symm v⟩
    · refine Or.inr ⟨f ∘ e.symm, hf.comp e.symm.injective,
        fun _ _ h => (hf.comp e.symm.injective).ne h.ne, ?_⟩
      rintro a b c d ⟨-, u, v, h1, rfl, rfl⟩ ⟨-, w, z, h2, rfl, rfl⟩ hne
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      refine hm h1 h2 fun h => hne ?_
      simpa [Set.image_pair] using congrArg (fun S : Set V => e '' S) h
  obtain ⟨M, hE, hx, hg, ha⟩ := exists_drawnTriangulation K hK
  obtain ⟨G, hb, hG, hh, h0⟩ := M.exists_nat_isBalanced hx hg
  let g (v : Fin (Fintype.card V + 3)) : ℝ × ℝ := (((G v).1 : ℝ), ((G v).2 : ℝ))
  have hgi : Function.Injective g := hG.inj fun a b _ => by
    obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, b} : Finset (Fin (Fintype.card V + 3)))) (t := Finset.univ)
      ((Finset.card_le_two).trans_lt (by rw [Finset.card_univ, Fintype.card_fin]; omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, fun h => hc.2.1 h.symm, fun h => hc.2.2 h.symm⟩
  have hpos {a b c} (h : M.face a b c) : 0 < turn (g a) (g b) (g c) :=
    M.face_pos_of_isBalanced hE hx hh hG hgi h0 h
  let i := pointInstance fun v => (((G v).1 : ℤ), ((G v).2 : ℤ))
  have hpt (v) : point (pointSet i) v = g v := by
    rw [show point (pointSet i) v = _ from point_pointInstance _ v]; simp [g]
  have hgp : GeneralPosition (point (pointSet i)) := by
    rw [show point (pointSet i) = g from funext hpt]
    refine ⟨hgi, fun u v w h1 h2 h3 => ?_⟩
    rw [collinear_iff_cross_eq_zero]
    exact fun h => hG h1 h2 h3 ((turn_eq_orient g u v w).trans h)
  let T : SimpleGraph (Fin i.1) :=
    { Adj := M.adj, symm := ⟨fun _ _ h => M.symm h⟩, loopless := ⟨fun _ h => M.irrefl h⟩ }
  have hseg : SegmentsMeetAtEndpoints (pointSet i) T := by
    rw [segmentsMeetAtEndpoints_iff_not_crosses hgp]
    intro a b c d h1 h2 hcr
    obtain ⟨-, -, d1, d2, d3, d4⟩ := hcr.distinct
    obtain ⟨t, s, t0, t1, s0, s1, e⟩ : ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
        (1 - t) • g a + t • g b = (1 - s) • g c + s • g d := by
      have h := crossParam_spec hcr.1 hcr.2
      simp only [hpt] at h
      exact ⟨_, _, h⟩
    exact M.not_cross hpos h0 hG h1 h2 d1 d2 d3 d4 t0.le t1.le s0.le s1.le
      (by simpa using congrArg Prod.fst e) (by simpa using congrArg Prod.snd e)
  let j (v : V) : Fin (Fintype.card V + 3) := Fin.castAdd 3 (e v)
  have hj : Function.Injective j := (Fin.castAdd_injective _ _).comp e.injective
  have hadj {u v} (h : H.Adj u v) : M.adj (j u) (j v) :=
    ha _ _ ⟨e.injective.ne h.ne, u, v, h, rfl, rfl⟩
  refine ⟨fun v => G (j v), fun u v h => hj (hgi (by
    have h' : G (j u) = G (j v) := h
    simp only [g, h'])), ?_, fun v => ?_⟩
  · intro u v w z h1 h2 hne
    change SimpleGraph.Segment (g (j u)) (g (j v)) ∩ SimpleGraph.Segment (g (j w)) (g (j z)) ⊆
      ({g (j u), g (j v)} : Set (ℝ × ℝ)) ∩ {g (j w), g (j z)}
    have := hseg (hadj h1) (hadj h2) fun h => hne (by
      rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · rw [hj a, hj b]
      · rw [hj a, hj b, Set.pair_comm])
    rwa [hpt (j u), hpt (j v), hpt (j w), hpt (j z)] at this
  · simpa using hb (j v)

end

end PlanarDrawing

/-! ### The certificate and its verifier -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)
open GraphColoring.Verification
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open PlanarDrawing (turn)

private abbrev Bits := List Bool
private abbrev Pt := ℕ × ℕ
private abbrev EndPt := ℕ × Pt
private abbrev Arc := EndPt × EndPt × ℕ

private def leftOf (a b c : Pt) : Prop :=
  a.2 * b.1 + b.2 * c.1 + c.2 * a.1 < a.1 * b.2 + b.1 * c.2 + c.1 * a.2

private def side (a b c d : Pt) : Prop :=
  leftOf a b c ∧ (leftOf a b d ∨ d = a ∨ d = b)

private def along (a b c d : Pt) : Prop := side a b c d ∨ side a b d c

private def ordered {α : Type} [LT α] (a b c d : α) : Prop :=
  a < b ∧ c < d ∧ (¬ c < b ∨ ¬ a < d)

private def disjointRanges {α : Type} [LT α] (a b c d : α) : Prop :=
  (ordered a b c d ∨ ordered a b d c) ∨ (ordered b a c d ∨ ordered b a d c)

private def apart (a b c d : Pt) : Prop :=
  ((along a b c d ∨ along b a c d) ∨ (along c d a b ∨ along d c a b)) ∨
    disjointRanges a.1 b.1 c.1 d.1 ∨ disjointRanges a.2 b.2 c.2 d.2

private def grid {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Pt) : Prop :=
  Set.InjOn f {u | ∃ v, G.Adj u v} ∧ ∀ ⦃u v w z⦄, G.Adj u v → G.Adj w z →
    ({u, v} : Set (Fin n)) ≠ {w, z} → apart (f u) (f v) (f w) (f z)

private def covers (rs : List Arc) (u v : ℕ) : Prop :=
  ∃ r ∈ rs, r.1.1 = u ∧ r.2.1.1 = v

private def compatible (r s : Arc) : Prop :=
  ((r.1.1 = s.1.1 ↔ r.1.2 = s.1.2) ∧ (r.2.1.1 = s.1.1 → r.2.1.2 = s.1.2)) ∧
  (r.1.1 = s.1.1 → r.2.2 = s.2.2 → r.2.1.1 = s.2.1.1) ∧
  ((r.1.1 = s.1.1 ∧ r.2.1.1 = s.2.1.1) ∨ (r.1.1 = s.2.1.1 ∧ r.2.1.1 = s.1.1) ∨
    apart r.1.2 r.2.1.2 s.1.2 s.2.1.2)

private def valid (i : GraphColoringInstance) (rs : List Arc) : Prop :=
  (0 < i.2.2 ∧ ¬ i.1 < i.2.2) ∧
  (∀ e ∈ i.2.1, covers rs e.1 e.2 ∧ covers rs e.2 e.1) ∧
  ∀ r ∈ rs, r.2.2 < 4 ∧ ∀ s ∈ rs, compatible r s

private noncomputable def plane (a : Pt) : ℝ × ℝ := (a.1, a.2)

private theorem plane_inj : Function.Injective plane := by
  intro a b h
  simpa [plane, Prod.ext_iff] using h

private theorem turn_eq (a b c : ℝ × ℝ) : turn a b c =
    a.1 * b.2 + b.1 * c.2 + c.1 * a.2 - (a.2 * b.1 + b.2 * c.1 + c.2 * a.1) := by
  simp only [turn, Cslib.Algorithms.Lean.Geometry.cross, Prod.fst_sub, Prod.snd_sub]; ring

private theorem turn_pos {a b c : Pt} : leftOf a b c ↔ 0 < turn (plane a) (plane b) (plane c) := by
  rw [turn_eq, sub_pos]
  unfold plane leftOf
  push_cast
  exact_mod_cast Iff.rfl

private def meet (a b c d : ℝ × ℝ) : Prop :=
  SimpleGraph.Segment a b ∩ SimpleGraph.Segment c d ⊆
    ({a, b} : Set (ℝ × ℝ)) ∩ {c, d}

private theorem meet.swap {a b c d} (h : meet a b c d) : meet c d a b :=
  fun _ hp => (h ⟨hp.2, hp.1⟩).symm

private theorem meet.rev {a b c d} (h : meet a b c d) : meet b a c d := by
  intro p hp
  obtain ⟨⟨t, ht, ht', hx, hy⟩, hc⟩ := hp
  have h' := h (a := p) ⟨⟨1 - t, by linarith, by linarith, by rw [hx]; ring,
    by rw [hy]; ring⟩, hc⟩
  exact ⟨by rw [Set.pair_comm]; exact h'.1, h'.2⟩

private theorem side_meet {a b c d : Pt} (h : side a b c d) :
    meet (plane a) (plane b) (plane c) (plane d) := by
  rintro p ⟨⟨s, -, -, hx, hy⟩, t, ht, ht', hx', hy'⟩
  have hz : turn (plane a) (plane b) p = 0 := by simp only [turn_eq]; rw [hx, hy]; ring
  have hi : turn (plane a) (plane b) p =
      (1 - t) * turn (plane a) (plane b) (plane c) + t * turn (plane a) (plane b) (plane d) := by
    simp only [turn_eq]
    rw [hx', hy']
    ring
  have hc := turn_pos.mp h.1
  have hd : 0 ≤ turn (plane a) (plane b) (plane d) := by
    rcases h.2 with hd | rfl | rfl
    · exact (turn_pos.mp hd).le
    · exact le_of_eq (by simp only [turn_eq]; ring)
    · exact le_of_eq (by simp only [turn_eq]; ring)
  have ht1 : t = 1 := by
    by_contra hn
    have := mul_pos (sub_pos.mpr (lt_of_le_of_ne ht' hn)) hc
    linarith only [this, mul_nonneg ht hd, hi, hz]
  have hpd : p = plane d := by ext <;> simp [hx', hy', ht1]
  subst p
  refine ⟨?_, by simp⟩
  rcases h.2 with hd | rfl | rfl
  · exact ((turn_pos.mp hd).ne hz.symm).elim
  · simp
  · simp

private theorem along_meet {a b c d : Pt} (h : along a b c d) :
    meet (plane a) (plane b) (plane c) (plane d) :=
  h.elim side_meet fun h' => (side_meet h').swap.rev.swap

private theorem meet.flip {a b c d : ℝ × ℝ} (h : meet a b c d) :
    meet a.swap b.swap c.swap d.swap := by
  rintro p ⟨⟨s, hs, hs', hx, hy⟩, t, ht, ht', hx', hy'⟩
  have hz := h (a := p.swap) ⟨⟨s, hs, hs', hy, hx⟩, t, ht, ht', hy', hx'⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
  have eq {v : ℝ × ℝ} (hv : p.swap = v) : p = v.swap := by rw [← hv]; rfl
  exact ⟨hz.1.imp eq eq, hz.2.imp eq eq⟩

private theorem x_separation {a b c d : ℝ × ℝ}
    (hab : a.1 < b.1) (hcd : c.1 < d.1) (hbc : b.1 ≤ c.1) : meet a b c d := by
  rintro p ⟨⟨s, -, hs, hx, hy⟩, t, ht, -, hx', hy'⟩
  have hs' : s = 1 := by
    by_contra hn
    linarith only [hx, hx', hbc, mul_pos (sub_pos.mpr (lt_of_le_of_ne hs hn)) (sub_pos.mpr hab),
      mul_nonneg ht (sub_nonneg.mpr hcd.le)]
  have ht' : t = 0 := by
    by_contra hn
    linarith only [hx, hx', hbc, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hab.le),
      mul_pos (lt_of_le_of_ne ht (Ne.symm hn)) (sub_pos.mpr hcd)]
  have hb : p = b := by ext <;> simp [hx, hy, hs']
  have hc : p = c := by ext <;> simp [hx', hy', ht']
  exact ⟨by simp [hb], by simp [hc]⟩

private theorem ordered_meet {a b c d : ℝ × ℝ} (h : ordered a.1 b.1 c.1 d.1) : meet a b c d := by
  rcases h with ⟨hab, hcd, h | h⟩
  · exact x_separation hab hcd (le_of_not_gt h)
  · exact (x_separation hcd hab (le_of_not_gt h)).swap

private theorem ranges_meet {a b c d : ℝ × ℝ} (h : disjointRanges a.1 b.1 c.1 d.1) :
    meet a b c d := by
  rcases h with (h | h) | (h | h)
  · exact ordered_meet h
  · exact (ordered_meet (a := a) (b := b) (c := d) (d := c) h).swap.rev.swap
  · exact (ordered_meet (a := b) (b := a) (c := c) (d := d) h).rev
  · exact (ordered_meet (a := b) (b := a) (c := d) (d := c) h).rev.swap.rev.swap

private theorem ranges_cast {a b c d : ℕ} : disjointRanges (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) ↔
    disjointRanges a b c d := by simp [disjointRanges, ordered]

private theorem apart_meet {a b c d : Pt} (h : apart a b c d) :
    meet (plane a) (plane b) (plane c) (plane d) := by
  rcases h with ((h | h) | (h | h)) | h | h
  · exact along_meet h
  · exact (along_meet h).rev
  · exact (along_meet h).swap
  · exact (along_meet h).rev.swap
  · exact ranges_meet (ranges_cast.mpr h)
  · exact (ranges_meet (a := (plane a).swap) (b := (plane b).swap)
      (c := (plane c).swap) (d := (plane d).swap) (ranges_cast.mpr h)).flip

private theorem turn_rev (a b c : ℝ × ℝ) : turn b a c = -turn a b c := by simp only [turn_eq]; ring

private theorem on_line {a b p : ℝ × ℝ} (hab : a.1 < b.1) (hp : turn a b p = 0)
    (hap : a.1 ≤ p.1) (hpb : p.1 ≤ b.1) : p ∈ SimpleGraph.Segment a b := by
  have hb := sub_pos.mpr hab
  refine ⟨(p.1 - a.1) / (b.1 - a.1), div_nonneg (sub_nonneg.mpr hap) hb.le,
    (div_le_one hb).mpr (by linarith), ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hb.ne']; ring
  · apply mul_right_cancel₀ hb.ne'
    simp only [turn_eq] at hp
    linear_combination hp - (b.2 - a.2) * div_mul_cancel₀ (p.1 - a.1) hb.ne'

private theorem collinear_order {a b c d : ℝ × ℝ} (hab : a.1 < b.1) (hcd : c.1 < d.1)
    (h : meet a b c d) (hc : turn a b c = 0) (hd : turn a b d = 0) :
    ordered a.1 b.1 c.1 d.1 := by
  refine ⟨hab, hcd, ?_⟩
  by_contra! hh
  let x := (max a.1 c.1 + min b.1 d.1) / 2
  have hlt : max a.1 c.1 < min b.1 d.1 := max_lt (lt_min hab hh.2) (lt_min hh.1 hcd)
  have hl : max a.1 c.1 < x := by unfold x; linarith
  have hr : x < min b.1 d.1 := by unfold x; linarith
  obtain ⟨ha', hc'⟩ := max_lt_iff.mp hl
  obtain ⟨hb', hd'⟩ := lt_min_iff.mp hr
  let t := (x - c.1) / (d.1 - c.1)
  let p := (x, c.2 + t * (d.2 - c.2))
  have hden := sub_pos.mpr hcd
  have hx : x = c.1 + t * (d.1 - c.1) := by unfold t; rw [div_mul_cancel₀ _ hden.ne']; ring
  have hs : p ∈ SimpleGraph.Segment c d :=
    ⟨t, div_nonneg (sub_nonneg.mpr hc'.le) hden.le, (div_le_one hden).mpr (by linarith), hx, rfl⟩
  have hp : turn a b p = 0 := by
    simp only [turn_eq] at hc hd ⊢
    change a.1 * b.2 + b.1 * (c.2 + t * (d.2 - c.2)) + x * a.2 -
      (a.2 * b.1 + b.2 * x + (c.2 + t * (d.2 - c.2)) * a.1) = 0
    linear_combination (1-t) * hc + t * hd + (a.2 - b.2) * hx
  have hm := (h ⟨on_line hab hp ha'.le hb'.le, hs⟩).1
  rcases (show p = a ∨ p = b from hm) with ha | hb
  · exact ha'.ne (congrArg Prod.fst ha.symm)
  · exact hb'.ne (congrArg Prod.fst hb)

private theorem collinear_ranges {a b c d : ℝ × ℝ} (hab : a.1 ≠ b.1) (hcd : c ≠ d)
    (h : meet a b c d) (hc : turn a b c = 0) (hd : turn a b d = 0) :
    disjointRanges a.1 b.1 c.1 d.1 := by
  have hcd' : c.1 ≠ d.1 := by
    intro hx
    apply hcd
    refine Prod.ext hx (sub_eq_zero.mp
      ((mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hab.symm)))
    simp only [turn_eq] at hc hd
    linear_combination hc - hd + (b.2 - a.2) * hx
  rcases lt_or_gt_of_ne hab with h₁ | h₁
  · rcases lt_or_gt_of_ne hcd' with h₂ | h₂
    · exact Or.inl (Or.inl (collinear_order h₁ h₂ h hc hd))
    · exact Or.inl (Or.inr (collinear_order h₁ h₂ h.swap.rev.swap hd hc))
  · have hc' : turn b a c = 0 := by rw [turn_rev a b, hc, neg_zero]
    have hd' : turn b a d = 0 := by rw [turn_rev a b, hd, neg_zero]
    rcases lt_or_gt_of_ne hcd' with h₂ | h₂
    · exact Or.inr (Or.inl (collinear_order h₁ h₂ h.rev hc' hd'))
    · exact Or.inr (Or.inr (collinear_order h₁ h₂ h.rev.swap.rev.swap hd' hc'))

private theorem straddles {a b c d : Pt} (hn : ¬ (along a b c d ∨ along b a c d)) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ turn (plane a) (plane b) (plane c) +
      s * (turn (plane a) (plane b) (plane d) - turn (plane a) (plane b) (plane c)) = 0 := by
  let C := turn (plane a) (plane b) (plane c)
  let D := turn (plane a) (plane b) (plane d)
  have hpos : ¬ (0 < C ∧ 0 < D) := fun h => hn (Or.inl (Or.inl
    ⟨turn_pos.mpr h.1, Or.inl (turn_pos.mpr h.2)⟩))
  have hneg : ¬ (C < 0 ∧ D < 0) := by
    rintro ⟨hc, hd⟩
    apply hn
    exact Or.inr (Or.inl ⟨turn_pos.mpr (by rw [turn_rev (plane a) (plane b)]; exact neg_pos.mpr hc),
      Or.inl (turn_pos.mpr (by rw [turn_rev (plane a) (plane b)]; exact neg_pos.mpr hd))⟩)
  change ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ C + s * (D - C) = 0
  rcases lt_trichotomy C 0 with hc | hc | hc
  · have hd := le_of_not_gt fun h => hneg ⟨hc, h⟩
    have h := sub_pos.mpr (hc.trans_le hd)
    exact ⟨-C / (D - C), div_nonneg (by linarith) h.le, (div_le_one h).mpr (by linarith),
      by rw [div_mul_cancel₀ _ h.ne', add_neg_cancel]⟩
  · exact ⟨0, le_rfl, zero_le_one, by simp [hc]⟩
  · have hd := le_of_not_gt fun h => hpos ⟨hc, h⟩
    have h := sub_pos.mpr (hd.trans_lt hc)
    exact ⟨C / (C - D), div_nonneg hc.le h.le, (div_le_one h).mpr (by linarith),
      by rw [← neg_sub C D, mul_neg, div_mul_cancel₀ _ h.ne', add_neg_cancel]⟩

private theorem transverse {a b c d : ℝ × ℝ} (hm : meet a b c d)
    (hn : turn a b d - turn a b c ≠ 0)
    (hs : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ turn a b c + s * (turn a b d - turn a b c) = 0)
    (ht : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ turn c d a + t * (turn c d b - turn c d a) = 0) :
    (c = a ∨ c = b) ∨ (d = a ∨ d = b) := by
  obtain ⟨s, hs₀, hs₁, hs⟩ := hs
  obtain ⟨t, ht₀, ht₁, ht⟩ := ht
  let p := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
  have hcd : p ∈ SimpleGraph.Segment c d := by
    refine ⟨s, hs₀, hs₁, ?_, ?_⟩ <;> apply mul_right_cancel₀ hn <;>
      simp only [turn_eq] at * <;> dsimp [p] at *
    · linear_combination -(b.1 - a.1) * ht - (d.1 - c.1) * hs
    · linear_combination -(b.2 - a.2) * ht - (d.2 - c.2) * hs
  have h := hm (a := p) ⟨⟨t, ht₀, ht₁, rfl, rfl⟩, hcd⟩
  rcases (show p = c ∨ p = d from h.2) with he | he
  · exact Or.inl (he ▸ (show p = a ∨ p = b from h.1))
  · exact Or.inr (he ▸ (show p = a ∨ p = b from h.1))

private theorem shared_flat {a b c d : Pt} (hn : ¬ (along a b c d ∨ along b a c d))
    (he : plane d = plane a ∨ plane d = plane b) :
    turn (plane a) (plane b) (plane c) = 0 ∧ turn (plane a) (plane b) (plane d) = 0 := by
  have he' := he.imp (@plane_inj _ _) (@plane_inj _ _)
  constructor
  · rcases lt_trichotomy (turn (plane a) (plane b) (plane c)) 0 with h | h | h
    · have hc : leftOf b a c := turn_pos.mpr (by
        rw [turn_rev (plane a) (plane b)]; exact neg_pos.mpr h)
      exact (hn (Or.inr (Or.inl ⟨hc, Or.inr he'.symm⟩))).elim
    · exact h
    · exact (hn (Or.inl (Or.inl ⟨turn_pos.mpr h, Or.inr he'⟩))).elim
  · rcases he' with rfl | rfl <;> simp only [turn_eq] <;> ring

private theorem meet_apart {a b c d : Pt} (hab : a ≠ b) (hcd : c ≠ d)
    (hm : meet (plane a) (plane b) (plane c) (plane d)) : apart a b c d := by
  unfold apart
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨h₁, h₂⟩ := not_or.mp hn
  have hs := straddles h₁
  have ht := straddles h₂
  have he : turn (plane a) (plane b) (plane d) - turn (plane a) (plane b) (plane c) = 0 := by
    by_contra hh
    rcases transverse hm hh hs ht with h | h
    · have h₁' : ¬ (along a b d c ∨ along b a d c) := fun ho =>
        h₁ (ho.imp (fun h => Or.symm h) (fun h => Or.symm h))
      obtain ⟨hd, hc⟩ := shared_flat h₁' h
      exact hh (sub_eq_zero.mpr (hd.trans hc.symm))
    · obtain ⟨hc, hd⟩ := shared_flat h₁ h
      exact hh (sub_eq_zero.mpr (hd.trans hc.symm))
  obtain ⟨s, -, -, hc⟩ := hs
  rw [he, mul_zero, add_zero] at hc
  have hd := (sub_eq_zero.mp he).trans hc
  by_cases hx : (plane a).1 = (plane b).1
  · have hy : (plane a).swap.1 ≠ (plane b).swap.1 := fun h => hab (plane_inj (Prod.ext hx h))
    have hv : (plane c).swap ≠ (plane d).swap := fun h => hcd (plane_inj (congrArg Prod.swap h))
    refine Or.inr (ranges_cast.mp (collinear_ranges hy hv hm.flip ?_ ?_))
    · simp only [turn_eq] at hc ⊢; dsimp at hc ⊢; linear_combination -hc
    · simp only [turn_eq] at hd ⊢; dsimp at hd ⊢; linear_combination -hd
  · exact Or.inl (ranges_cast.mp (collinear_ranges hx (plane_inj.ne hcd) hm hc hd))

private theorem size_drawingBound_le {n : ℕ} :
    (PlanarDrawing.DrawnTriangulation.drawingBound n).size ≤ 7 * n ^ 2 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  refine Nat.size_le.mpr (lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  have h1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h2 : n.factorial ≤ 2 ^ n ^ 2 := by
    refine (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left h1 n).trans ?_)
    rw [← pow_mul, sq]
  have h3 : n * (2 * n ^ 3 + 1) ≤ 2 ^ (6 * n) := by
    have h4 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    calc
      _ ≤ n * (4 * n ^ 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * n ^ 4 := by ring
      _ ≤ 2 ^ (2 * n) * (2 ^ n) ^ 4 :=
        Nat.mul_le_mul (by rw [pow_mul]; exact Nat.le_self_pow hn.ne' 4) (Nat.pow_le_pow_left h1 4)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  calc
    _ ≤ 2 ^ n ^ 2 * (2 ^ (6 * n)) ^ n := Nat.mul_le_mul h2 (Nat.pow_le_pow_left h3 n)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

private theorem smallGrid {n k : ℕ} (G : SimpleGraph (Fin n)) (hp : G.IsPlanar)
    (hk : Nat.card {u // ∃ v, G.Adj u v} ≤ k) : ∃ f : Fin n → Pt, grid G f ∧ ∀ v,
      (f v).1.size ≤ 7 * (k + 3) ^ 2 + 1 ∧ (f v).2.size ≤ 7 * (k + 3) ^ 2 + 1 := by
  classical
  let A := {u // ∃ v, G.Adj u v}
  let H : SimpleGraph A := G.comap Subtype.val
  have hH : H.IsPlanar := by
    rcases hp with h | ⟨f, hf, -, hm⟩
    · exact Or.inl fun ⟨v⟩ => h ⟨v.1⟩
    · refine Or.inr ⟨f ∘ Subtype.val, hf.comp Subtype.val_injective,
        fun _ _ h => (hf.comp Subtype.val_injective).ne h.ne, fun a b c d h1 h2 hne => ?_⟩
      refine hm h1 h2 fun h => hne ?_
      apply Subtype.val_injective.image_injective
      simpa [Set.image_pair] using h
  obtain ⟨f, hf, hm, hb⟩ := PlanarDrawing.exists_nat_drawing H hH
  rw [← Nat.card_eq_fintype_card] at hb
  have size {m : ℕ} (h : m ≤ PlanarDrawing.DrawnTriangulation.drawingBound (Nat.card A + 3)) :
      m.size ≤ 7 * (k + 3) ^ 2 + 1 := by
    refine (Nat.size_le_size h).trans (size_drawingBound_le.trans ?_)
    have : Nat.card A + 3 ≤ k + 3 := Nat.add_le_add_right hk 3
    have := Nat.pow_le_pow_left this 2
    omega
  let g (u : Fin n) : Pt := if h : ∃ v, G.Adj u v then f ⟨u, h⟩ else (0, 0)
  have hg {u} (h : ∃ v, G.Adj u v) : g u = f ⟨u, h⟩ := dite_eq_left h
  refine ⟨g, ⟨fun u hu v hv h => ?_, fun u v w z h1 h2 hne => ?_⟩, fun v => ?_⟩
  · rw [hg hu, hg hv] at h
    exact congrArg Subtype.val (hf h)
  · rw [hg ⟨v, h1⟩, hg ⟨u, h1.symm⟩, hg ⟨z, h2⟩, hg ⟨w, h2.symm⟩]
    refine meet_apart (hf.ne fun h => h1.ne (congrArg Subtype.val h))
      (hf.ne fun h => h2.ne (congrArg Subtype.val h)) (hm (u := ⟨u, v, h1⟩) (v := ⟨v, u, h1.symm⟩)
        (w := ⟨w, z, h2⟩) (z := ⟨z, w, h2.symm⟩) h1 h2 fun h => hne ?_)
    simpa [Set.image_pair] using congrArg (fun S : Set A => Subtype.val '' S) h
  · by_cases h : ∃ w, G.Adj v w
    · rw [hg h]; exact ⟨size (hb _).1, size (hb _).2⟩
    · rw [show g v = (0, 0) from dite_eq_right h]; simp

private theorem active_card (i : GraphColoringInstance) :
    Nat.card {u // ∃ v, (Graph i).Adj u v} ≤ 2 * i.2.1.length := by
  classical
  let l := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hl : l.length = 2 * i.2.1.length := by simp [l, two_mul]
  let g (u : {u // ∃ v, (Graph i).Adj u v}) : l.toFinset := ⟨u.1.val, by
    obtain ⟨v, h⟩ := u.2
    simp only [l, List.mem_toFinset, List.mem_append, List.mem_map]
    rcases h.2 with h | h
    exacts [Or.inl ⟨_, h, rfl⟩, Or.inr ⟨_, h, rfl⟩]⟩
  have := Nat.card_le_card_of_injective g fun u v h =>
    Subtype.ext (Fin.ext (congrArg Subtype.val h))
  rw [Nat.card_eq_fintype_card (α := l.toFinset), Fintype.card_coe] at this
  exact this.trans ((List.toFinset_card_le l).trans hl.le)

private theorem covered {i : GraphColoringInstance} {rs : List Arc} (hr : valid i rs)
    {u v} (h : (Graph i).Adj u v) : covers rs u.val v.val := by
  rcases h.2 with h | h
  · exact (hr.2.1 _ h).1
  · exact (hr.2.1 _ h).2

open Classical in
private theorem degree_le {i : GraphColoringInstance} {rs : List Arc} (hr : valid i rs)
    (u : Fin i.1) : (Graph i).degree u ≤ 4 := by
  have hc (v : (Graph i).neighborSet u) := covered hr (show (Graph i).Adj u v.val from v.property)
  unfold covers at hc
  choose r hm he using hc
  let port (v : (Graph i).neighborSet u) : Fin 4 := ⟨(r v).2.2, (hr.2.2 _ (hm v)).1⟩
  have hinj : Function.Injective port := by
    intro v w h
    have hz := ((hr.2.2 _ (hm v)).2 _ (hm w)).2.1 ((he v).1.trans (he w).1.symm)
      (congrArg Fin.val h)
    exact Subtype.ext (Fin.ext ((he v).2.symm.trans (hz.trans (he w).2)))
  simpa only [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_fin] using
    Fintype.card_le_of_injective port hinj

private theorem valid_sound {i : GraphColoringInstance} {rs : List Arc}
    (hw : GraphColoring.WellFormed i) (hr : valid i rs) : WellFormed i := by
  classical
  refine ⟨hw, hr.1.1, le_of_not_gt hr.1.2, Or.inr ?_, degree_le hr⟩
  let active (u : Fin i.1) := ∃ r ∈ rs, r.1.1 = u.val
  let f (u : Fin i.1) := if h : active u then plane h.choose.1.2 else (-(u.val : ℝ) - 1, 0)
  have src {r : Arc} (hm : r ∈ rs) {u : Fin i.1} (he : r.1.1 = u.val) : f u = plane r.1.2 := by
    have ha : active u := ⟨r, hm, he⟩
    rw [show f u = _ from dite_eq_left ha]
    exact congrArg plane (((hr.2.2 _ ha.choose_spec.1).2 _ hm).1.1.mp
      (ha.choose_spec.2.trans he.symm))
  have hinj : Function.Injective f := by
    intro u v h
    unfold f at h
    split at h <;> rename_i hu <;> split at h <;> rename_i hv
    · have hvu := ((hr.2.2 _ hu.choose_spec.1).2 _ hv.choose_spec.1).1.1.mpr (plane_inj h)
      exact Fin.ext (hu.choose_spec.2.symm.trans (hvu.trans hv.choose_spec.2))
    · have hx := congrArg Prod.fst h
      simp only [plane] at hx
      linarith [Nat.cast_nonneg (α := ℝ) hu.choose.1.2.1, Nat.cast_nonneg (α := ℝ) v.val]
    · have hx := congrArg Prod.fst h
      simp only [plane] at hx
      linarith [Nat.cast_nonneg (α := ℝ) hv.choose.1.2.1, Nat.cast_nonneg (α := ℝ) u.val]
    · apply Fin.ext
      simpa using h
  have arc {u v} (h : (Graph i).Adj u v) : ∃ r ∈ rs, r.1.1 = u.val ∧ r.2.1.1 = v.val ∧
      f u = plane r.1.2 ∧ f v = plane r.2.1.2 := by
    obtain ⟨r, hm, hu, hv⟩ := covered hr h
    obtain ⟨s, hn, hv', -⟩ := covered hr h.symm
    refine ⟨r, hm, hu, hv, src hm hu, ?_⟩
    rw [src hn hv', ((hr.2.2 _ hm).2 _ hn).1.2 (hv.trans hv'.symm)]
  refine ⟨f, hinj, fun _ _ h => hinj.ne h.ne, ?_⟩
  intro u v w z huv hwz hne
  obtain ⟨r, hm, hu, hv, fu, fv⟩ := arc huv
  obtain ⟨s, hn, hw, hz, fw, fz⟩ := arc hwz
  change meet (f u) (f v) (f w) (f z)
  rw [fu, fv, fw, fz]
  have hp := ((hr.2.2 _ hm).2 _ hn).2.2
  rw [hu, hv, hw, hz] at hp
  simp only [Set.pair_eq_pair_iff, ne_eq] at hne
  simp only [Fin.val_inj] at hp
  exact apart_meet (hp.resolve_left (fun h => hne (.inl h)) |>.resolve_left (fun h => hne (.inr h)))

private abbrev Dart {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {p : Fin n × Fin n // G.Adj p.1 p.2}

private theorem list_arcs {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i) :
    ∃ ds : List (Dart (Graph i)), ds.length = 2 * i.2.1.length ∧
      ∀ e ∈ i.2.1, (∃ d ∈ ds, d.val.1.val = e.1 ∧ d.val.2.val = e.2) ∧
        ∃ d ∈ ds, d.val.1.val = e.2 ∧ d.val.2.val = e.1 := by
  let l := i.2.1 ++ i.2.1.map Prod.swap
  have lift (e : {e // e ∈ l}) : ∃ d : Dart (Graph i),
      d.val.1.val = e.val.1 ∧ d.val.2.val = e.val.2 := by
    obtain ⟨⟨u, v⟩, hm⟩ := e
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨hu, hv, hn, -⟩ := hw.2 _ h
      exact ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), fun he => hn (congrArg Fin.val he), Or.inl h⟩, rfl, rfl⟩
    · obtain ⟨⟨a, b⟩, he, h⟩ := List.mem_map.mp h
      change (b, a) = (u, v) at h
      cases h
      obtain ⟨ha, hb, hn, -⟩ := hw.2 _ he
      exact ⟨⟨(⟨u, hb⟩, ⟨v, ha⟩), fun e => hn (congrArg Fin.val e.symm), Or.inr he⟩, rfl, rfl⟩
  choose g hg using lift
  have occurs (e) (he : e ∈ l) : ∃ d ∈ l.attach.map g,
      d.val.1.val = e.1 ∧ d.val.2.val = e.2 :=
    ⟨g ⟨e, he⟩, List.mem_map.mpr ⟨_, List.mem_attach _ _, rfl⟩, hg _⟩
  refine ⟨l.attach.map g, by simp [l, two_mul], fun e he => ?_⟩
  exact ⟨occurs e (List.mem_append_left _ he),
    occurs e.swap (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))⟩

private theorem arc_bound {n L B : ℕ} {f : Fin n → Pt} (hn : n.size ≤ L + 1)
    (hb : ∀ v, (f v).1.size ≤ B ∧ (f v).2.size ≤ B) (u v : Fin n) (j : Fin 4) :
    (delimit (bitEncode (((u.val, f u), (v.val, f v), j.val) : Arc))).length ≤
      100 * (L + 1) + 100 * B := by
  have hu := Nat.size_le_size u.isLt.le
  have hv := Nat.size_le_size v.isLt.le
  have hj : j.val.size ≤ 2 := Nat.size_le.mpr j.isLt
  obtain ⟨hu₁, hu₂⟩ := hb u
  obtain ⟨hv₁, hv₂⟩ := hb v
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem valid_complete {i : GraphColoringInstance} (hw : WellFormed i) {x : Bits}
    (hd : bitDecode x = some i) :
    ∃ rs, valid i rs ∧ (bitEncode rs).length ≤ 14000 * (x.length + 1) ^ 3 := by
  classical
  have hel : i.2.1.length ≤ x.length := decoded_middle_list_length_le hd
  obtain ⟨f, hg, hb⟩ := smallGrid (k := 2 * x.length) (Graph i) hw.2.2.2.1
    ((active_card i).trans (Nat.mul_le_mul_left 2 hel))
  obtain ⟨ds, hlen, hc⟩ := list_arcs hw.1
  have hp (u : Fin i.1) : Nonempty ((Graph i).neighborSet u ↪ Fin 4) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree]
      exact hw.2.2.2.2 u)
  let port (u : Fin i.1) := (hp u).some
  let toArc (d : Dart (Graph i)) : Arc :=
    ((d.val.1.val, f d.val.1), (d.val.2.val, f d.val.2), (port d.val.1 ⟨d.val.2, d.property⟩).val)
  have hcompat (r s : Dart (Graph i)) : compatible (toArc r) (toArc s) := by
    obtain ⟨⟨u, v⟩, huv⟩ := r
    obtain ⟨⟨w, z⟩, hwz⟩ := s
    simp only [compatible, toArc, Fin.val_inj]
    refine ⟨⟨(hg.1.eq_iff ⟨v, huv⟩ ⟨z, hwz⟩).symm, congrArg f⟩, ?_, ?_⟩
    · rintro rfl h
      exact congrArg Subtype.val ((port u).injective h)
    · by_cases he : ({u, v} : Set (Fin i.1)) = {w, z}
      · exact (Set.pair_eq_pair_iff.mp he).imp_right Or.inl
      · exact Or.inr (Or.inr (hg.2 huv hwz he))
  refine ⟨ds.map toArc, ⟨⟨hw.2.1, not_lt.mpr hw.2.2.1⟩, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨⟨r, hr, hu, hv⟩, ⟨s, hs, hw, hz⟩⟩ := hc _ he
    exact ⟨⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, hu, hv⟩, ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, hw, hz⟩⟩
  · intro r hr
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨(port _ ⟨_, d.property⟩).isLt, fun s hs => ?_⟩
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
    exact hcompat d e
  · have hn : i.1.size ≤ x.length + 1 := by
      have he : Computability.decodeNat (firstFrame x) = i.1 :=
        Option.some.inj (decode_pair_fields hd).1
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
        BinaryNatEncoding.length_encodeNat] at h
      have := length_frames x
      omega
    have hsize (l : List (Dart (Graph i))) :
        (bitEncode (l.map toArc)).length ≤
          l.length * (100 * (x.length + 1) + 100 * (7 * (2 * x.length + 3) ^ 2 + 1)) := by
      induction l with
      | nil => simp [PolyRaw.encode_nil]
      | cons d l ih =>
        rw [List.map_cons, PolyRaw.encode_cons, List.length_append, List.length_cons, Nat.succ_mul,
          Nat.add_comm (l.length * _)]
        exact Nat.add_le_add (arc_bound hn hb d.val.1 d.val.2 (port _ ⟨_, d.property⟩)) ih
    apply (hsize ds).trans
    rw [hlen]
    have h9 : (2 * x.length + 3) ^ 2 ≤ 9 * (x.length + 1) ^ 2 := by
      calc
        _ ≤ (3 * (x.length + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = _ := by ring
    have h1 : x.length + 1 ≤ (x.length + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    calc
      _ ≤ 2 * (x.length + 1) * (7000 * (x.length + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring

private instance instSide (a b c d : Pt) : Decidable (side a b c d) := by
  unfold side leftOf; infer_instance

private instance instRanges (a b c d : ℕ) : Decidable (disjointRanges a b c d) := by
  unfold disjointRanges ordered; infer_instance

private instance instApart (a b c d : Pt) : Decidable (apart a b c d) := by
  unfold apart along; infer_instance

private instance instCompatible (r s : Arc) : Decidable (compatible r s) := by
  unfold compatible; infer_instance

private instance instCovers (rs : List Arc) (u v : ℕ) : Decidable (covers rs u v) := by
  unfold covers; infer_instance

private instance instValid (i : GraphColoringInstance) (rs : List Arc) :
    Decidable (valid i rs) := by
  unfold valid; infer_instance

private def test (p : GraphColoringInstance × List Arc) : Bool := decide (valid p.1 p.2)

section Tests

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

open Classical in
private def Check (P : A → Prop) := PolyRaw (fun a => decide (P a))

variable {P Q : A → Prop}

private theorem Check.congr (hp : Check P) (h : ∀ x, P x ↔ Q x) : Check Q :=
  (funext fun x => propext (h x)) ▸ hp

private theorem Check.both (hp : Check P) (hq : Check Q) : Check fun a => P a ∧ Q a :=
  (PolyRaw.boolOp Bool.and hp hq).congr fun _ => by apply Bool.eq_iff_iff.mpr; simp

private theorem Check.either (hp : Check P) (hq : Check Q) : Check fun a => P a ∨ Q a :=
  (PolyRaw.boolOp Bool.or hp hq).congr fun _ => by apply Bool.eq_iff_iff.mpr; simp

private theorem Check.neg (hp : Check P) : Check fun a => ¬ P a :=
  (PolyRaw.ite hp (PolyRaw.const false) (PolyRaw.const true)).congr fun _ => by
    apply Bool.eq_iff_iff.mpr; simp

private theorem Check.imp (hp : Check P) (hq : Check Q) : Check fun a => P a → Q a :=
  (hp.neg.either hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem Check.equiv (hp : Check P) (hq : Check Q) : Check fun a => P a ↔ Q a :=
  ((hp.imp hq).both (hq.imp hp)).congr fun _ => iff_iff_implies_and_implies.symm

private theorem checkEq {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a = g a :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => by apply Bool.eq_iff_iff.mpr; simp

private theorem checkLt {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a < g a :=
  ((hf.pair hg).comp PolyRaw.natLt).congr fun _ => by apply Bool.eq_iff_iff.mpr; simp

private theorem checkAll {l : A → List B} {R : A → B → Prop} (hl : PolyRaw l)
    (hr : Check fun p : A × B => R p.1 p.2) : Check fun a => ∀ b ∈ l a, R a b := by
  classical
  have h := PolyRaw.listFlatMap (f := fun a b => if decide (R a b) then [] else [false]) hl
    (PolyRaw.ite hr (PolyRaw.const []) (PolyRaw.const [false]))
  refine (checkEq (h.comp PolyRaw.length) (PolyRaw.const 0)).congr fun a => ?_
  rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  simp

private theorem checkExists {l : A → List B} {R : A → B → Prop} (hl : PolyRaw l)
    (hr : Check fun p : A × B => R p.1 p.2) : Check fun a => ∃ b ∈ l a, R a b := by
  refine (checkAll (R := fun a b => ¬ R a b) hl hr.neg).neg.congr fun a => ?_
  simp

private theorem checkPoint {a b : A → Pt} (ha : PolyRaw a) (hb : PolyRaw b) :
    Check fun x => a x = b x :=
  ((checkEq (ha.comp PolyRaw.fst) (hb.comp PolyRaw.fst)).both
    (checkEq (ha.comp PolyRaw.snd) (hb.comp PolyRaw.snd))).congr fun _ => Prod.ext_iff.symm

variable {a b c d : A → Pt}

private theorem checkLeft (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) :
    Check fun x => leftOf (a x) (b x) (c x) := by
  have ax := ha.comp PolyRaw.fst
  have ay := ha.comp PolyRaw.snd
  have bx := hb.comp PolyRaw.fst
  have by' := hb.comp PolyRaw.snd
  have cx := hc.comp PolyRaw.fst
  have cy := hc.comp PolyRaw.snd
  exact checkLt (((ay.natMul bx).natAdd (by'.natMul cx)).natAdd (cy.natMul ax))
    (((ax.natMul by').natAdd (bx.natMul cy)).natAdd (cx.natMul ay))

private theorem checkSide (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d) :
    Check fun x => side (a x) (b x) (c x) (d x) :=
  (checkLeft ha hb hc).both ((checkLeft ha hb hd).either
    ((checkPoint hd ha).either (checkPoint hd hb)))

private theorem checkAlong (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d) :
    Check fun x => along (a x) (b x) (c x) (d x) :=
  (checkSide ha hb hc hd).either (checkSide ha hb hd hc)

private theorem checkOrdered {i j k l : A → ℕ} (hi : PolyRaw i) (hj : PolyRaw j)
    (hk : PolyRaw k) (hl : PolyRaw l) : Check fun x => ordered (i x) (j x) (k x) (l x) :=
  (checkLt hi hj).both ((checkLt hk hl).both ((checkLt hk hj).neg.either (checkLt hi hl).neg))

private theorem checkRanges {i j k l : A → ℕ} (hi : PolyRaw i) (hj : PolyRaw j)
    (hk : PolyRaw k) (hl : PolyRaw l) : Check fun x => disjointRanges (i x) (j x) (k x) (l x) :=
  ((checkOrdered hi hj hk hl).either (checkOrdered hi hj hl hk)).either
    ((checkOrdered hj hi hk hl).either (checkOrdered hj hi hl hk))

private theorem checkApart (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d) :
    Check fun x => apart (a x) (b x) (c x) (d x) :=
  (((checkAlong ha hb hc hd).either (checkAlong hb ha hc hd)).either
    ((checkAlong hc hd ha hb).either (checkAlong hd hc ha hb))).either
    ((checkRanges (ha.comp PolyRaw.fst) (hb.comp PolyRaw.fst) (hc.comp PolyRaw.fst)
      (hd.comp PolyRaw.fst)).either (checkRanges (ha.comp PolyRaw.snd) (hb.comp PolyRaw.snd)
        (hc.comp PolyRaw.snd) (hd.comp PolyRaw.snd)))

private theorem checkCompatible {r s : A → Arc} (hr : PolyRaw r) (hs : PolyRaw s) :
    Check fun x => compatible (r x) (s x) := by
  have u := (hr.comp PolyRaw.fst).comp PolyRaw.fst
  have v := (hr.comp PolyRaw.snd_fst).comp PolyRaw.fst
  have w := (hs.comp PolyRaw.fst).comp PolyRaw.fst
  have z := (hs.comp PolyRaw.snd_fst).comp PolyRaw.fst
  have pu := (hr.comp PolyRaw.fst).comp PolyRaw.snd
  have pv := (hr.comp PolyRaw.snd_fst).comp PolyRaw.snd
  have pw := (hs.comp PolyRaw.fst).comp PolyRaw.snd
  have pz := (hs.comp PolyRaw.snd_fst).comp PolyRaw.snd
  have port := checkEq (hr.comp PolyRaw.snd_snd) (hs.comp PolyRaw.snd_snd)
  exact (((checkEq u w).equiv (checkPoint pu pw)).both
    ((checkEq v w).imp (checkPoint pv pw))).both
    (((checkEq u w).imp (port.imp (checkEq v z))).both
      (((checkEq u w).both (checkEq v z)).either
        (((checkEq u z).both (checkEq v w)).either (checkApart pu pv pw pz))))

private theorem checkCovers {rs : A → List Arc} {u v : A → ℕ} (hr : PolyRaw rs)
    (hu : PolyRaw u) (hv : PolyRaw v) : Check fun a => covers (rs a) (u a) (v a) := by
  have h := PolyRaw.snd (α := A) (β := Arc)
  exact checkExists (R := fun a r => r.1.1 = u a ∧ r.2.1.1 = v a) hr
    ((checkEq ((h.comp PolyRaw.fst).comp PolyRaw.fst) (PolyRaw.fst.comp hu)).both
      (checkEq ((h.comp PolyRaw.snd_fst).comp PolyRaw.fst) (PolyRaw.fst.comp hv)))

end Tests

private theorem rawTest : PolyRaw test := by
  let Input := GraphColoringInstance × List Arc
  have i := PolyRaw.fst (α := GraphColoringInstance) (β := List Arc)
  have rs := PolyRaw.snd (α := GraphColoringInstance) (β := List Arc)
  have k := i.comp PolyRaw.snd_snd
  have e := PolyRaw.snd (α := Input) (β := ℕ × ℕ)
  have r := PolyRaw.snd (α := Input) (β := Arc)
  suffices h : Check fun p : Input => valid p.1 p.2 from
    PolyRaw.congr h fun _ => by apply Bool.eq_iff_iff.mpr; simp [test]
  refine ((checkLt (PolyRaw.const 0) k).both (checkLt (i.comp PolyRaw.fst) k).neg).both ?_
  refine Check.both ?_ ?_
  · refine checkAll (i.comp PolyRaw.snd_fst) ?_
    have a := e.comp PolyRaw.fst
    have b := e.comp PolyRaw.snd
    exact (checkCovers (PolyRaw.fst.comp rs) a b).both (checkCovers (PolyRaw.fst.comp rs) b a)
  · refine checkAll rs ?_
    refine (checkLt (r.comp PolyRaw.snd_snd) (PolyRaw.const 4)).both ?_
    exact checkAll (R := fun p s => compatible p.2 s) (PolyRaw.fst.comp rs)
      (checkCompatible (PolyRaw.fst.comp r) PolyRaw.snd)

private def verify (p : Bits × Bits) : Bool :=
  gcCheck p.1 (firstFrame p.2) &&
    (bitDecode (delimit p.1 ++ afterFrame p.2)).elim false test

private theorem polyVerify : IsPolyTime verify := by
  have hp : PolyCanonical Pt := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have he : PolyCanonical EndPt := polyCanonical_prod polyCanonical_nat hp
  have hi : PolyCanonical GraphColoringInstance :=
    polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hp) polyCanonical_nat)
  have ha : PolyCanonical Arc := polyCanonical_prod he (polyCanonical_prod he polyCanonical_nat)
  have dp : PolyDecodable Pt := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have de : PolyDecodable EndPt := polyDecodable_prod polyDecodable_nat dp
  have di : PolyDecodable GraphColoringInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list dp) polyDecodable_nat)
  have da : PolyDecodable Arc := polyDecodable_prod de (polyDecodable_prod de polyDecodable_nat)
  have ht := PolyRaw.decodeElim (polyCanonical_prod hi (polyCanonical_list ha))
    (polyDecodable_prod di (polyDecodable_list da)) rawTest false
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hpack : IsPolyTime (fun p : Bits × Bits => delimit p.1 ++ afterFrame p.2) := by
    have h := (polyEncode (α := Bits × Bits)).comp (polyPack (polyFirstFrame.comp hu)
      ((polyAfterFrame.comp hu).comp polyAfterFrame))
    convert h using 1
    funext p
    simp only [Function.comp_apply, PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  exact polyCombinePair (((isPolyTime_swap.comp polyFirstFrame.map_fst).comp
    isPolyTime_swap).comp isPolyTime_gcCheck) (hpack.comp ht)

private noncomputable def bound : Polynomial ℕ := Polynomial.C 14100 * (Polynomial.X + 1) ^ 3

private theorem verify_iff (x : Bits) : chromaticNumberPlanarMaxDegreeFourDec x = true ↔
    ∃ w : Bits, w.length ≤ bound.eval x.length ∧ verify (x, w) = true := by
  classical
  unfold chromaticNumberPlanarMaxDegreeFourDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => simp [verify, gcCheck, hd]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨hw, hf⟩
      have hc : GraphColoring.graphColoringDec x = true := by
        simpa only [GraphColoring.graphColoringDec, hd, decide_eq_true_eq] using And.intro hw.1 hf
      obtain ⟨c, hlen, hok⟩ := (graphColoringDec_iff x).mp hc
      obtain ⟨rs, hr, hb⟩ := valid_complete hw hd
      refine ⟨delimit c ++ bitEncode rs, ?_, ?_⟩
      · rw [List.length_append, length_delimit]
        rw [eval_witnessBound] at hlen
        simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have hpos : 0 < (x.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
        have hle : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        omega
      · simp [verify, firstFrame_delimit, afterFrame_delimit, hok, Top.decode_delimit_append,
          hd, bitDecode_bitEncode, test, hr]
    · rintro ⟨w, -, h⟩
      rw [verify, Bool.and_eq_true] at h
      obtain ⟨hc, ht⟩ := h
      cases hw : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [gcCheck, hd, hw] at hc
      | some cs =>
        simp only [gcCheck, hd, hw] at hc
        obtain ⟨hg, hf⟩ := sound hc
        cases hr : bitDecode (α := List Arc) (afterFrame w) with
        | none => simp [Top.decode_delimit_append, hd, hr] at ht
        | some rs =>
          have hv : valid (n, es, k) rs := by
            simpa [Top.decode_delimit_append, hd, hr, test] using ht
          exact ⟨valid_sound hg hv, hf⟩

/-- **CHROMATIC NUMBER for planar graphs of maximum degree 4 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chromaticNumberPlanarMaxDegreeFour_mem_NP :
    chromaticNumberPlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP :=
  ⟨bound, verify, polyVerify, verify_iff⟩

/-! ### The drawing-certificate check as a public interface -/

-- The drawing-certificate check accepts an instance `(n, E, K)` and a list of directed edges,
-- each given as its source and its target (a vertex index with a point of natural-number
-- coordinates) and its port number at the source, exactly when `0 < K ≤ n`, both directions of
-- every pair of `E` are listed, every port number is below 4, and every two listed edges are
-- compatible: two edges with the same source have the same source point and two with different
-- sources have different source points, the target point of an edge is the source point of every
-- edge leaving its target, two edges with the same source and the same port have the same target,
-- and two edges with different ends pass an exact integer separation test (orientations and
-- disjoint coordinate ranges), under which their segments meet only at common ends.
public def drawingCheck (p : GraphColoringInstance × List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ)) :
    Bool :=
  test p

attribute [nolint docBlame] drawingCheck

-- Soundness: a well-formed GRAPH COLORING instance passing `drawingCheck` with some list of edges
-- satisfies `WellFormed`: `0 < K ≤ n`, and its graph is planar with every vertex degree at most 4.
public theorem drawingCheck_sound {i : GraphColoringInstance}
    {rs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ)} (hw : GraphColoring.WellFormed i)
    (h : drawingCheck (i, rs) = true) : WellFormed i :=
  valid_sound hw (by simpa [drawingCheck, test] using h)

-- Completeness: an instance satisfying `WellFormed` and decoded from a bitstring `x` passes
-- `drawingCheck` with some list of edges whose encoding has length at most `14000 (|x| + 1)^3`.
public theorem drawingCheck_complete {i : GraphColoringInstance} (hw : WellFormed i)
    {x : List Bool} (hd : bitDecode x = some i) :
    ∃ rs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ), drawingCheck (i, rs) = true ∧
      (bitEncode rs).length ≤ 14000 * (x.length + 1) ^ 3 := by
  obtain ⟨rs, hr, hb⟩ := valid_complete hw hd
  exact ⟨rs, by simpa [drawingCheck, test] using hr, hb⟩

-- The drawing-certificate check runs in polynomial time.
public theorem drawingCheck_polyRaw : PolyRaw drawingCheck :=
  rawTest.congr fun _ => rfl

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour
