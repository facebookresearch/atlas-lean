/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Euler
public import Mathlib.Data.Fintype.BigOperators

/-!
# Switch surplus on a circuit

Assign two units per vertex, one to each mixed angle or both to the unique large angle.
A bounded triangular face receives one unit, the unbounded one five. Counting on one
side of a circuit gives a lower bound on its surplus of small over large switches.
The other side gives the matching upper bound.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

open Finset Region

variable {V : Type*} [Fintype V] {F : V → V → V → Prop} {q : V → V → Prop}
  {d : V → V → ℤ} {o p r x y z : V}

open Classical in
/-- The total corner weight at `x` assigned to the region `q`. -/
noncomputable def weight (F : V → V → V → Prop) (d : V → V → ℤ) (q : V → V → Prop) (x : V) :=
  ∑ y : V, if Edge F x y ∧ q x y then d x y else 0

open Classical in
/-- Each active vertex has total weight two, each bounded triangular face has weight one
and the distinguished outer face has weight five. -/
structure Weights (F : V → V → V → Prop) (d : V → V → ℤ) (o p r : V) : Prop where
  outer : F o p r
  vertex : ∀ ⦃x⦄, x ∈ support F → weight F d (fun _ _ => True) x = 2
  face : ∀ ⦃x y z⦄, F x y z → d x y + d y z + d z x = if Cyc o p r x y z then 5 else 1

/-- A region with connected nonempty boundary having at most one outgoing boundary dart
at every vertex. -/
structure SimpleSide (F : V → V → V → Prop) (q : V → V → Prop) : Prop
    extends Region F q where
  connected : OneBoundary F q
  next : ∀ ⦃i j k⦄, Border F q i j → Border F q i k → j = k

/-- At a vertex used by an angle system, complementary regions share the two units. -/
theorem Weights.split (W : Weights F d o p r) (q : V → V → Prop) (e : x ∈ support F) :
    weight F d q x + weight F d (fun i j => ¬q i j) x = 2 := by
  classical
  rw [← W.vertex e]
  unfold weight
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> grind

namespace SimpleSide

variable (S : SimpleSide F q)
include S

open Classical in
/-- A sum over the boundary is unchanged if indexed by its starting vertices. -/
theorem sum_start (g : V → ℤ) :
    (∑ t ∈ border F q, g t.1) = ∑ i ∈ univ.filter (fun i => ∃ j, Border F q i j), g i := by
  refine sum_bij (fun t _ => t.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun t h => mem_filter.mpr ⟨mem_univ _, t.2, (mem_filter.mp h).2⟩
  · rintro ⟨i, j⟩ ht ⟨x, y⟩ hu eq
    change i = x at eq
    subst x
    exact Prod.ext rfl (S.next (mem_filter.mp ht).2 (mem_filter.mp hu).2)
  · intro i hi
    obtain ⟨j, e⟩ := (mem_filter.mp hi).2
    exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, e⟩, rfl⟩

private theorem account (W : Weights F d o p r) :
    (∑ t ∈ border F q, weight F d q t.1) + 2 * (inside F q).card = ∑ i, weight F d q i := by
  classical
  have val : 2 * ((inside F q).card : ℤ) = ∑ _i ∈ inside F q, (2 : ℤ) := by simp [mul_comm]
  rw [S.sum_start, val]
  unfold inside
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : ∃ j, Border F q i j
  · obtain ⟨j, g, h, n⟩ := e
    have miss : ¬(i ∈ support F ∧ ∀ y, Edge F i y → q i y) := by
      intro a
      obtain ⟨u, f⟩ := S.rev g
      exact n ((S.turn f).mpr (a.2 u ⟨j, S.rot f⟩))
    rw [ite_eq_left (show ∃ j, Border F q i j from ⟨j, g, h, n⟩), ite_eq_right miss, add_zero]
  · rw [ite_eq_right e, zero_add]
    split
    · rename_i hi
      rw [← W.vertex hi.1]
      unfold weight
      exact sum_congr rfl fun j _ => by have := hi.2 j; grind
    · rename_i hn
      symm
      refine sum_eq_zero fun j _ => ite_eq_right ?_
      rintro ⟨g, m⟩
      exact e (S.toRegion.boundary_or_inside g m (by simpa [inside] using hn))

variable [LinearOrder V]

open Classical in
private theorem total (W : Weights F d o p r) :
    ∑ i, weight F d q i = (faces F q).card + (if q o p then 4 else 0) := by
  let adj (i j : V) := d i j - if (o, p) = (i, j) then 4 else 0
  have one {i j k : V} (e : F i j k) : adj i j + adj j k + adj k i = 1 := by
    have h := W.face e
    have ij := S.ne e
    have jk := S.ne (S.rot e)
    have ki := S.ne (S.rot (S.rot e))
    have eq {x y z : V} (f : F x y z) (h : (o, p) = (x, y)) : z = r := by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact S.unique f W.outer
    have := eq e
    have := eq (S.rot e)
    have := eq (S.rot (S.rot e))
    unfold adj
    grind only [Cyc]
  have eq : ∑ t ∈ darts F q, adj t.1 t.2 = ∑ _t ∈ faces F q, (1 : ℤ) := by
    rw [← S.toRegion.sum_darts]
    refine (S.toRegion.sum_faces (fun i j _ => adj i j)).trans (sum_congr rfl ?_)
    exact fun t ht => one (mem_filter.mp (mem_filter.mp ht).1).2.1
  have base : (∑ i, weight F d q i) = ∑ t ∈ darts F q, d t.1 t.2 := by
    unfold darts
    rw [sum_filter, Fintype.sum_prod_type]
    rfl
  have out : (o, p) ∈ darts F q ↔ q o p := by
    simp [darts, show Edge F o p from ⟨r, W.outer⟩]
  rw [base]
  unfold adj at eq
  rw [sum_sub_distrib, sum_ite_eq] at eq
  simpa [out, sub_eq_iff_eq_add] using eq

open Classical in
/-- In a finite triangular map with vertex weights two and face weights one and five,
the sum of one minus the sector weight is at least two on a simple boundary, or at
least minus two if the selected side includes the exterior. -/
theorem surplus (W : Weights F d o p r) :
    (if q o p then -2 else 2) ≤ ∑ t ∈ border F q, (1 - weight F d q t.1) := by
  have eq := (S.account W).trans (S.total W)
  have e := S.toRegion.euler S.connected
  rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  by_cases h : q o p <;> simp only [h, ite_true, ite_false] at eq ⊢ <;> omega

end SimpleSide

end SimpleGraph.UpwardFaces
