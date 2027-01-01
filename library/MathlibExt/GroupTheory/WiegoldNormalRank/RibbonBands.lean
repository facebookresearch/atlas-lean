/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount

/-!
# Sewing bands between marked points on oriented perimeters

A permutation records the current perimeter circuits. Sewing a band swaps two incoming successors.
It joins two different circuits or splits a single one. Components are tracked separately: a join
inside one component differs from a join between components by two in the capped Euler count.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A perimeter permutation together with the connected-component relation. Positions on one
perimeter circuit are necessarily in the same component. -/
public structure Perimeters (D : Type*) where
  /-- Successor along oriented boundary circuits. -/
  next : Perm D
  /-- Connected components of the bands and disks already assembled. -/
  cc : Setoid D
  /-- The component partition is coarser than the boundary partition. -/
  within : SameCycle.setoid next ≤ cc

/-- Start with one disk for each cycle of a permutation. -/
@[expose] public def disks (p : Perm D) : Perimeters D := ⟨p, SameCycle.setoid p, le_rfl⟩

/-- An oriented band with two distinct attaching marks. -/
public abbrev Band (D : Type*) := {e : D × D // e.1 ≠ e.2}

/-- Attach a band. The change of perimeter and the merge of components are independent updates. -/
@[expose] public def attachBand (S : Perimeters D) (e : Band D) : Perimeters D where
  next := swap e.val.1 e.val.2 * S.next
  cc := S.cc ⊔ SameCycle.setoid (swap e.val.1 e.val.2)
  within := calc
    _ ≤ SameCycle.setoid (swap e.val.1 e.val.2 * S.next) ⊔
        SameCycle.setoid (swap e.val.1 e.val.2) := le_sup_left
    _ = _ := sameCycle_setoid_swap_mul_sup _ _ _
    _ ≤ _ := sup_le_sup_right S.within _

/-- This band joins distinct boundary circuits of the same component. -/
@[expose] public noncomputable def handle (S : Perimeters D) (e : Band D) : ℕ := by
  classical
  exact if S.cc e.val.1 e.val.2 ∧ ¬ S.next.SameCycle e.val.1 e.val.2 then 1 else 0

private noncomputable def potential (S : Perimeters D) : ℤ :=
  2 * (Nat.card (Quotient S.cc) : ℤ) - cycleQuotientCount S.next

private theorem potential_attach (S : Perimeters D) (e : Band D) :
    potential (attachBand S e) + 1 = potential S + 2 * handle S e := by
  classical
  obtain ⟨⟨x, y⟩, hxy⟩ := e
  by_cases hc : S.cc x y
  · have same : S.cc ⊔ SameCycle.setoid (swap x y) = S.cc :=
      le_antisymm (sup_sameCycle_setoid_swap_le_iff.2 ⟨le_rfl, hc⟩) le_sup_left
    by_cases hp : S.next.SameCycle x y
    · have h := cycleQuotientCount_swap_mul_of_sameCycle hxy hp
      simp only [potential, attachBand, same, handle, hp, not_true_eq_false, and_false, ite_false,
        Nat.cast_zero, mul_zero, add_zero]
      rw [h, Nat.cast_add, Nat.cast_one]
      omega
    · have h := cycleQuotientCount_swap_mul_of_not_sameCycle hp
      simp only [potential, attachBand, same, handle, hc, hp, not_false_eq_true, and_self,
        ite_true, Nat.cast_one, mul_one]
      omega
  · have hp : ¬ S.next.SameCycle x y := fun h ↦ hc (S.within h)
    have h₁ := cycleQuotientCount_swap_mul_of_not_sameCycle hp
    have h₂ := natCard_quotient_sup_sameCycle_setoid_swap hc
    simp only [potential, attachBand, handle, hc, false_and, ite_false, Nat.cast_zero,
      mul_zero, add_zero]
    omega

/-- Sew a sequence of bands in the indicated order. -/
@[expose] public def sew (S : Perimeters D) (es : List (Band D)) : Perimeters D :=
  es.foldl attachBand S

/-- Count the joins between distinct perimeters in components that are already connected. -/
@[expose] public noncomputable def handleCount (S : Perimeters D) : List (Band D) → ℕ
  | [] => 0
  | e :: es => handle S e + handleCount (attachBand S e) es

private theorem potential_sew (S : Perimeters D) (es : List (Band D)) :
    potential (sew S es) + es.length = potential S + 2 * handleCount S es := by
  induction es generalizing S with
  | nil => simp [sew, handleCount]
  | cons e es ih =>
    have h := ih (attachBand S e)
    have he := potential_attach S e
    simp only [sew, List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one, handleCount] at *
    omega

/-- Exact capped Euler formula. The final cycles are counted as disks capping the unsewn
perimeters. Uncapping them subtracts their number. -/
public theorem euler_of_bands (p : Perm D) (es : List (Band D)) :
    (cycleQuotientCount p : ℤ) - es.length + cycleQuotientCount (sew (disks p) es).next =
      2 * (Nat.card (Quotient (sew (disks p) es).cc) : ℤ) - 2 * handleCount (disks p) es := by
  have h := potential_sew (disks p) es
  change (2 * (Nat.card (Quotient (sew (disks p) es).cc) : ℤ) -
    cycleQuotientCount (sew (disks p) es).next) + es.length =
    (2 * (cycleQuotientCount p : ℤ) - cycleQuotientCount p) + 2 * handleCount (disks p) es at h
  omega

private theorem handleCount_append (S : Perimeters D) (a b : List (Band D)) :
    handleCount S (a ++ b) = handleCount S a + handleCount (sew S a) b := by
  induction a generalizing S with
  | nil => simp [handleCount, sew]
  | cons e a ih => simp [handleCount, sew, ih, Nat.add_assoc]

/-- In a spherical sewing every initial segment of the construction, and the sewing remaining
after it, incurs zero handle joins. -/
public theorem zero_handles_of_euler (p : Perm D) (a b : List (Band D))
    (h : (cycleQuotientCount p : ℤ) - (a ++ b).length +
        cycleQuotientCount (sew (disks p) (a ++ b)).next =
      2 * Nat.card (Quotient (sew (disks p) (a ++ b)).cc)) :
    handleCount (disks p) a = 0 ∧ handleCount (sew (disks p) a) b = 0 := by
  have he := euler_of_bands p (a ++ b)
  rw [h, handleCount_append, Nat.cast_add] at he
  omega

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
