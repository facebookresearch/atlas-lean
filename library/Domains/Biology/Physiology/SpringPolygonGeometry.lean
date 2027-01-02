/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Connected.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hexagonal spring network for airway–parenchyma interdependence

A finite initial planar mesh and its equilibrated contraction history. Hexagonal
cells describe alveolar cross-sections; the central polygonal cavity is the airway.
-/

@[expose] public section

namespace WantedExt.Biology.HexagonalSpringNetworkWanted

open MeasureTheory
open scoped BigOperators

/-- The physical plane, with its Euclidean metric and area measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The next index of a cyclic polygon. -/
def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The union of the straight sides of a polygon. -/
def polygonTrace {n : ℕ} (p : Fin n → Plane) : Set Plane :=
  ⋃ i, segment ℝ (p i) (p (next i))

/-- A bounded, open, connected polygon interior with the specified boundary. -/
def IsPolygonInterior {n : ℕ} (p : Fin n → Plane) (U : Set Plane) : Prop :=
  IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ frontier U = polygonTrace p

/-- The centred square of side length `L`. -/
def square (L : ℝ) : Set Plane := {p | ∀ j, |p j| ≤ L / 2}

/-- Area enclosed by a polygonal airway wall. -/
noncomputable def area (U : Set Plane) : ℝ := volume.real U

/-- The area centroid of the airway cavity. -/
noncomputable def centroid (U : Set Plane) : Plane :=
  (area U)⁻¹ • ∫ p in U, p

/-- Mesh, spring, and history data, including the mesh before excision and equilibrium.
Only retained nodes and springs participate in the mechanical history. -/
structure NetworkData where
  nodeCount : ℕ
  springCount : ℕ
  cellCount : ℕ
  wallCount : ℕ
  steps : ℕ
  L : ℝ
  D : ℝ
  targetReduction : ℝ
  endpoint : Fin springCount → Fin nodeCount × Fin nodeCount
  cell : Fin cellCount → Fin 6 → Fin nodeCount
  cellInterior : Fin cellCount → Set Plane
  wall : Fin wallCount → Fin nodeCount
  retainedNodes : Finset (Fin nodeCount)
  retainedSprings : Finset (Fin springCount)
  initialPosition : Fin nodeCount → Plane
  initialCavity : Set Plane
  position : ℕ → Fin nodeCount → Plane
  cavity : ℕ → Set Plane
  restLength : ℕ → Fin springCount → ℝ
  wallK : ℝ
  parenchymaK : ℝ
  wallB : ℝ
  parenchymaB : ℝ
  force : Fin springCount → ℝ → ℝ
  normalizedDisplacement : Fin nodeCount → ℝ
  normalizedDistance : Fin nodeCount → ℝ

/-- A spring joins two nodes, independently of its endpoint ordering. -/
def Joins (m : NetworkData) (e : Fin m.springCount) (u v : Fin m.nodeCount) : Prop :=
  m.endpoint e = (u, v) ∨ m.endpoint e = (v, u)

/-- Springs in the cyclic airway wall. -/
def IsWallSpring (m : NetworkData) (e : Fin m.springCount) : Prop :=
  ∃ i, Joins m e (m.wall i) (m.wall (next i))

/-- The linear stiffness constant of the spring's material class. -/
noncomputable def k (m : NetworkData) (e : Fin m.springCount) : ℝ := by
  classical
  exact if IsWallSpring m e then m.wallK else m.parenchymaK

/-- The nonlinear stiffness coefficient of the spring's material class. -/
noncomputable def b (m : NetworkData) (e : Fin m.springCount) : ℝ := by
  classical
  exact if IsWallSpring m e then m.wallB else m.parenchymaB

/-- The geometric segment occupied by a spring in a specified configuration. -/
def springSegment (m : NetworkData) (p : Fin m.nodeCount → Plane)
    (e : Fin m.springCount) : Set Plane :=
  segment ℝ (p (m.endpoint e).1) (p (m.endpoint e).2)

/-- The force exerted on the first endpoint by an axial spring at a pin joint. -/
noncomputable def springForce (m : NetworkData) (s : ℕ) (e : Fin m.springCount) : Plane :=
  let d := m.position s (m.endpoint e).2 - m.position s (m.endpoint e).1
  (m.force e (‖d‖ - m.restLength s e) / ‖d‖) • d

/-- Sum of spring forces on a retained node; no bending moments are transmitted. -/
noncomputable def netForce (m : NetworkData) (s : ℕ) (v : Fin m.nodeCount) : Plane :=
  ∑ e ∈ m.retainedSprings,
    if (m.endpoint e).1 = v then springForce m s e
    else if (m.endpoint e).2 = v then -springForce m s e else 0

/-- A node on the outer square boundary in the initial mesh. -/
def IsOuterNode (m : NetworkData) (v : Fin m.nodeCount) : Prop :=
  ∃ j : Fin 2, |m.initialPosition v j| = m.L / 2

/-- Displacement magnitude of a material node from baseline to final contraction. -/
noncomputable def displacement (m : NetworkData) (v : Fin m.nodeCount) : ℝ :=
  dist (m.position m.steps v) (m.position 0 v)

/-- Average displacement magnitude of the airway-wall nodes, denoted `Δr_max`. -/
noncomputable def meanWallDisplacement (m : NetworkData) : ℝ :=
  (∑ i : Fin m.wallCount, displacement m (m.wall i)) / m.wallCount

namespace Mesh

noncomputable section

/-- `Cslib.Algorithms.Lean.Geometry.planarTurn` on the two Euclidean coordinates. -/
def turn (a b c : Plane) : ℝ :=
  Cslib.Algorithms.Lean.Geometry.planarTurn (a 0, a 1) (b 0, b 1) (c 0, c 1)

/-- The `Matrix.det_fin_two` expansion of the signed area test. -/
lemma turn_apply (a b c : Plane) : turn a b c =
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  simp [turn, Cslib.Algorithms.Lean.Geometry.planarTurn, Matrix.det_fin_two]

/-- All six sides support the cell. Straight subdivisions of a side are allowed. -/
def Supported (p : Fin 6 → Plane) : Prop :=
  ∀ i, (∀ j, 0 ≤ turn (p i) (p (next i)) (p j)) ∧
    ∃ j, 0 < turn (p i) (p (next i)) (p j)

/-- The open intersection of the left half-planes. -/
def inside (p : Fin 6 → Plane) : Set Plane :=
  {x | ∀ i, 0 < turn (p i) (p (next i)) x}

/-- The corresponding closed tile. -/
def tile (p : Fin 6 → Plane) : Set Plane :=
  {x | ∀ i, 0 ≤ turn (p i) (p (next i)) x}

variable {p : Fin 6 → Plane}

/-- For fixed `a` and `b`, `turn a b` preserves linear combinations of two points whose
coefficients sum to one. -/
lemma turn_combo (a b x y : Plane) {s t : ℝ} (hst : s + t = 1) :
    turn a b (s • x + t • y) = s * turn a b x + t * turn a b y := by
  rw [show s = 1 - t by linarith]
  simp only [turn_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma turn_continuous (a b : Plane) : Continuous (turn a b) := by
  rw [show turn a b = _ from funext (turn_apply a b)]
  fun_prop

/-- The intersection of the six strict left half-planes is open. -/
lemma inside_open (p : Fin 6 → Plane) : IsOpen (inside p) := by
  rw [show inside p = ⋂ i, {x | 0 < turn (p i) (p (next i)) x} by ext; simp [inside]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (turn_continuous _ _)

private lemma tile_closed (p : Fin 6 → Plane) : IsClosed (tile p) := by
  rw [show tile p = ⋂ i, {x | 0 ≤ turn (p i) (p (next i)) x} by ext; simp [tile]]
  exact isClosed_iInter fun i => isClosed_le continuous_const (turn_continuous _ _)

/-- The intersection of the strict left half-planes lies in the corresponding closed tile. -/
lemma inside_sub (p : Fin 6 → Plane) : inside p ⊆ tile p := fun _ hx i => (hx i).le

private lemma tile_convex (p : Fin 6 → Plane) : Convex ℝ (tile p) := by
  intro x hx y hy s t hs ht hst i
  rw [turn_combo _ _ _ _ hst]
  exact add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i))

private lemma mix_inside {x y : Plane} (hx : x ∈ inside p) (hy : y ∈ tile p)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s + t = 1) : s • x + t • y ∈ inside p := by
  intro i
  rw [turn_combo _ _ _ _ hst]
  exact add_pos_of_pos_of_nonneg (mul_pos hs (hx i)) (mul_nonneg ht (hy i))

private def centre (p : Fin 6 → Plane) := ∑ i, (1 / 6 : ℝ) • p i

private lemma turn_centre (a b : Plane) : turn a b (centre p) =
    (∑ i, turn a b (p i)) / 6 := by
  simp only [centre, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, turn_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma centre_mem (hp : Supported p) : centre p ∈ inside p := by
  intro i
  rw [turn_centre]
  obtain ⟨hn, j, hj⟩ := hp i
  exact div_pos (Finset.sum_pos' (fun k _ => hn k) ⟨j, Finset.mem_univ _, hj⟩) (by norm_num)

/-- If the six sides support the cell, the closure of `inside p` equals the closed tile. -/
theorem Supported.closure_inside (hp : Supported p) : closure (inside p) = tile p := by
  refine Set.Subset.antisymm (closure_minimal (inside_sub p) (tile_closed p)) ?_
  intro x hx
  have hseg : openSegment ℝ (centre p) x ⊆ inside p := by
    rintro y ⟨s, t, hs, ht, hst, rfl⟩
    exact mix_inside (centre_mem hp) hx hs ht.le hst
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))

private lemma descent (H : Fin 6 → ℝ) (hs : ∑ i, H i = 0) (hn : ¬ ∀ i, H i = 0) :
    ∃ i, 0 < H i ∧ H (next i) ≤ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < H i := by
    by_contra! h
    exact hn fun j => (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => h k)).mp hs j
      (Finset.mem_univ _)
  by_contra! h
  have hpos (n : ℕ) : 0 < H (next^[n] i) := by
    induction n with
    | zero => exact hi
    | succ n ih => rw [Function.iterate_succ_apply']; exact h _ ih
  have cycle : ∀ a b : Fin 6, ∃ k : Fin 6, next^[k.val] a = b := by decide +kernel
  have hall (j : Fin 6) : 0 < H j := by
    obtain ⟨k, rfl⟩ := cycle i j
    exact hpos _
  exact (Finset.sum_pos (fun j _ => hall j) Finset.univ_nonempty).ne' hs

-- Oriented areas give barycentric coordinates in a triangle of the fan from `z`.
private lemma fan_identity (x z a b : Plane) :
    turn a b z • x = turn a b x • z + (-turn x z b • a + turn x z a • b) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [turn_apply] <;> ring

private lemma fan (hp : Supported p) {x : Plane} (hx : x ∈ tile p) (hn : x ≠ centre p) :
    ∃ y ∈ polygonTrace p, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      s • centre p + t • y = x := by
  let z := centre p
  have hsum : (∑ i, turn x z (p i)) = 0 := by
    have he := turn_centre (p := p) x z
    rw [show centre p = z from rfl, show turn x z z = 0 by simp only [turn_apply]; ring] at he
    linarith
  have hnz : ¬ ∀ i, turn x z (p i) = 0 := by
    intro h
    have id := fan_identity x z (p 0) (p (next 0))
    have hs : turn (p 0) (p (next 0)) z = turn (p 0) (p (next 0)) x := by
      simp only [turn_apply] at h ⊢
      linear_combination h 0 - h (next 0)
    rw [h 0, h (next 0), ← hs] at id
    simp only [neg_zero, zero_smul, add_zero] at id
    exact hn (smul_right_injective Plane (centre_mem hp 0).ne' id)
  obtain ⟨i, hi, hj⟩ := descent _ hsum hnz
  let a := p i
  let b := p (next i)
  let u := -turn x z b
  let v := turn x z a
  let d := turn a b z
  have hu : 0 ≤ u := neg_nonneg.mpr hj
  have hv : 0 < v := hi
  have huv := add_pos_of_nonneg_of_pos hu hv
  have hd : 0 < d := centre_mem hp i
  let y := (u / (u + v)) • a + (v / (u + v)) • b
  have hy : y ∈ polygonTrace p := Set.mem_iUnion.mpr ⟨i, _, _, div_nonneg hu huv.le,
    div_nonneg hv.le huv.le, by rw [← add_div, div_self huv.ne'], rfl⟩
  refine ⟨y, hy, turn a b x / d, (u + v) / d, div_nonneg (hx i) hd.le,
    div_nonneg huv.le hd.le, ?_, ?_⟩
  · rw [← add_div, div_eq_iff hd.ne']
    simp only [d, u, v, turn_apply]
    ring
  · apply smul_right_injective Plane hd.ne'
    change d • (_ • z + _ • y) = d • x
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
    dsimp only [y]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ huv.ne', mul_div_cancel₀ _ huv.ne']
    exact (fan_identity x z a b).symm

/-- If the six sides support the cell, its polygonal trace lies in the closed tile. -/
lemma trace_sub (hp : Supported p) : polygonTrace p ⊆ tile p := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact (tile_convex p).segment_subset (fun j => (hp j).1 i) (fun j => (hp j).1 (next i)) hi

/-- If the six sides support the cell, every convex set containing all six vertices contains the
closed tile. -/
theorem Supported.tile_subset (hp : Supported p) {s : Set Plane} (hs : Convex ℝ s)
    (hv : ∀ i, p i ∈ s) : tile p ⊆ s := by
  have hc : centre p ∈ s := hs.sum_mem (fun _ _ => by norm_num)
    (by simp) (fun i _ => hv i)
  intro x hx
  by_cases hn : x = centre p
  · exact hn ▸ hc
  obtain ⟨y, hy, a, b, ha, hb, hab, rfl⟩ := fan hp hx hn
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  exact hs hc (hs.segment_subset (hv i) (hv (next i)) hi) ha hb hab

/-- If the six sides support the cell, `inside p` is open, connected, and bounded, and its
boundary is the polygonal trace. -/
theorem Supported.polygon (hp : Supported p) : IsPolygonInterior p (inside p) := by
  have cv : Convex ℝ (inside p) := by
    intro x hx y hy s t hs ht hst
    rcases hs.eq_or_lt with rfl | h
    · simpa [show t = 1 by linarith] using hy
    exact mix_inside hx (inside_sub p hy) h ht hst
  refine ⟨inside_open p, cv.isConnected ⟨_, centre_mem hp⟩, ?_, ?_⟩
  · refine ((Set.finite_range p).isCompact_convexHull ℝ).isBounded.subset ?_
    exact (inside_sub p).trans (hp.tile_subset (convex_convexHull ℝ _) fun i =>
      subset_convexHull ℝ _ (Set.mem_range_self i))
  rw [(inside_open p).frontier_eq, hp.closure_inside]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hnot⟩
    have hn : x ≠ centre p := fun he => hnot (he.symm ▸ centre_mem hp)
    obtain ⟨y, hy, s, t, hs, ht, hst, rfl⟩ := fan hp hx hn
    rcases hs.eq_or_lt with rfl | h
    · simpa [show t = 1 by linarith] using hy
    exact (hnot (mix_inside (centre_mem hp) (trace_sub hp hy) h ht hst)).elim
  · intro x hx
    refine ⟨trace_sub hp hx, ?_⟩
    obtain ⟨i, s, t, _, _, hst, rfl⟩ := Set.mem_iUnion.mp hx
    intro h
    have hn := h i
    rw [turn_combo _ _ _ _ hst] at hn
    simp only [turn_apply] at hn
    linarith

/-- Signed crossing of the horizontal ray from `x`, assigning ties to the lower end. -/
def crossing (x a b : Plane) : ℤ :=
  if 0 < turn a b x * (b 1 - a 1) then
    (if x 1 < b 1 then 1 else 0) - (if x 1 < a 1 then 1 else 0)
  else 0

/-- Reversing the endpoints of a segment negates its signed crossing count for the ray from
`x`. -/
theorem crossing_swap (x a b : Plane) : crossing x b a = -crossing x a b := by
  have h : turn b a x * (a 1 - b 1) = turn a b x * (b 1 - a 1) := by simp only [turn_apply]; ring
  unfold crossing
  rw [h]
  split <;> simp

-- Viewed from outside a supporting line, the rightward ray either misses that
-- half-plane altogether or counts every change of height with its sign.
private lemma crossing_up {c d x a b : Plane} (hx : turn c d x < 0)
    (ha : 0 ≤ turn c d a) (hb : 0 ≤ turn c d b) (hy : a 1 ≤ x 1) (hy' : x 1 < b 1) :
    crossing x a b = if d 1 < c 1 then 1 else 0 := by
  have h : 0 < (c 1 - d 1) * turn a b x := by
    have id : (c 1 - d 1) * turn a b x =
        (turn c d a - turn c d x) * (b 1 - x 1) + (turn c d b - turn c d x) * (x 1 - a 1) := by
      simp only [turn_apply]
      ring
    rw [id]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  have ht : 0 < turn a b x ↔ d 1 < c 1 := by
    rcases mul_pos_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> intro <;> linarith
  simp [crossing, hy.not_gt, hy', mul_pos_iff_of_pos_right (sub_pos.mpr (hy.trans_lt hy')), ht]

private lemma crossing_sep {c d x a b : Plane} (hx : turn c d x < 0)
    (ha : 0 ≤ turn c d a) (hb : 0 ≤ turn c d b) :
    crossing x a b = (if d 1 < c 1 ∧ x 1 < b 1 then 1 else 0) -
      (if d 1 < c 1 ∧ x 1 < a 1 then 1 else 0) := by
  by_cases h : x 1 < a 1 <;> by_cases h' : x 1 < b 1
  · simp [crossing, h, h']
  · rw [crossing_swap, crossing_up hx hb ha (not_lt.mp h') h]
    simp [h, h']
  · rw [crossing_up hx ha hb (not_lt.mp h) h']
    simp [h, h']
  · simp [crossing, h, h']

/-- `Equiv.sum_comp` for rotation by one vertex of the six-sided cell. -/
lemma sum_next {M : Type} [AddCommMonoid M] (f : Fin 6 → M) : ∑ i, f (next i) = ∑ i, f i := by
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective next ⟨by unfold Function.Injective; decide,
    by unfold Function.Surjective; decide⟩
  exact Equiv.sum_comp e f

/-- If the six sides support the cell and `x` lies outside the closed tile, the signed crossings
of the ray from `x` sum to zero over the six sides. -/
theorem Supported.crossing_sum (hp : Supported p) {x : Plane} (hx : x ∉ tile p) :
    ∑ i, crossing x (p i) (p (next i)) = 0 := by
  change ¬ ∀ i, 0 ≤ turn (p i) (p (next i)) x at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  let f := fun j => if p (next i) 1 < p i 1 ∧ x 1 < p j 1 then (1 : ℤ) else 0
  calc
    _ = ∑ j, (f (next j) - f j) := Finset.sum_congr rfl fun j _ =>
      crossing_sep hi ((hp i).1 j) ((hp i).1 (next j))
    _ = 0 := by rw [Finset.sum_sub_distrib, sum_next, sub_self]

/-- The two ordered segments can meet only at an endpoint of both. -/
def Compatible (a b c d : Plane) : Prop :=
  segment ℝ a b ∩ segment ℝ c d ⊆ ({a, b} : Set Plane) ∩ {c, d}

/-- If the positive and nonpositive regions of `f` are convex, `a` and `b` lie in the positive
region, and `c` and `d` in the nonpositive region, the two segments can meet only at common
endpoints. -/
theorem compatible_of_separation {a b c d : Plane} {f : Plane → ℝ}
    (hf : Convex ℝ {x | 0 < f x}) (ha : 0 < f a) (hb : 0 < f b)
    (hg : Convex ℝ {x | f x ≤ 0}) (hc : f c ≤ 0) (hd : f d ≤ 0) :
    Compatible a b c d := by
  rintro x ⟨hx, hy⟩
  have h₁ : 0 < f x := hf.segment_subset ha hb hx
  have h₂ : f x ≤ 0 := hg.segment_subset hc hd hy
  exact (h₁.not_ge h₂).elim

/-- The segments from `a` to `b` and `d` meet only at common endpoints if the three points are
noncollinear or the two displacements have opposite signs in some coordinate. -/
theorem compatible_at_vertex {a b d : Plane}
    (h : turn a b d ≠ 0 ∨ ∃ i, (b i - a i) * (d i - a i) < 0) :
    Compatible a b a d := by
  rintro x ⟨hx, hy⟩
  rw [segment_eq_image'] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, he⟩ := hy
  rcases hs.1.eq_or_lt with h₀ | hs'
  · simp [← h₀]
  have ec (i : Fin 2) : t * (d i - a i) = s * (b i - a i) := by
    simpa using congrArg (fun v : Plane => v i) (add_left_cancel he)
  exfalso
  rcases h with hn | ⟨i, hi⟩
  · apply hn
    apply mul_left_cancel₀ hs'.ne'
    simp only [turn_apply]
    linear_combination (d 0 - a 0) * ec 1 - (d 1 - a 1) * ec 0
  · have hh := mul_nonneg ht.1 (sq_nonneg (d i - a i))
    rw [sq, ← mul_assoc, ec, mul_assoc] at hh
    exact (mul_neg_of_pos_of_neg hs' hi).not_ge hh

end

end Mesh

end WantedExt.Biology.HexagonalSpringNetworkWanted
