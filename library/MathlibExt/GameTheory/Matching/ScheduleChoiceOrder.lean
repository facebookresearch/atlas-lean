/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.SupClosed
public import Mathlib.Order.Bounds.Basic

/-! # The revealed-preference lattice of acceptable schedules

The order argument uses only a distributive domain and greatest elements
of the choice fibers. The separate application to schedule boxes proves
that those greatest elements exist under the source's stated hypotheses.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1.
-/

@[expose] public section

open Set

namespace MathlibExt.GameTheory.Matching.ScheduleChoice

/-- A contractive choice map on the offer lattice that is consistent and
persistent. The lattice operations on offers are not revealed preferences.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2 and §2.1. -/
structure Choice (α : Type*) [Lattice α] where
  choose : α → α
  contractive : ∀ x, choose x ≤ x
  consistent : ∀ {x y}, choose x ≤ y → y ≤ x → choose y = choose x
  persistent : ∀ {x y}, y ≤ x → choose x ⊓ y ≤ choose y

namespace Choice

variable {α : Type*} [DistribLattice α] (C : Choice α)

/-- Persistence gives the paper's subadditivity inequality.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, Lemma 1. -/
theorem subadditive (x y : α) : C.choose (x ⊔ y) ≤ C.choose x ⊔ y := by
  calc
    C.choose (x ⊔ y) = C.choose (x ⊔ y) ⊓ (x ⊔ y) :=
      (inf_eq_left.mpr (C.contractive _)).symm
    _ = (C.choose (x ⊔ y) ⊓ x) ⊔ (C.choose (x ⊔ y) ⊓ y) := inf_sup_left ..
    _ ≤ C.choose x ⊔ y := sup_le_sup (C.persistent le_sup_left) inf_le_right

/-- Choosing from a join is unchanged if the first offer is replaced by
what was chosen from it. This is the stationarity identity.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, Lemma 2. -/
theorem stationary (x y : α) : C.choose (x ⊔ y) = C.choose (C.choose x ⊔ y) :=
  (C.consistent (C.subadditive x y) (sup_le_sup_right (C.contractive x) y)).symm

/-- Every chosen offer is a fixed point. Conversely, a fixed point is in the range.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, consistency. -/
theorem choose_choose (x : α) : C.choose (C.choose x) = C.choose x :=
  C.consistent le_rfl (C.contractive x)

end Choice

/-- An acceptable schedule, represented as a fixed point of the choice map.
The wrapper keeps the ambient order on offers separate from revealed preference.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2 and §2.1. -/
structure Acceptable {α : Type*} [Lattice α] (C : Choice α) where
  schedule : α
  fixed : C.choose schedule = schedule

namespace Choice

variable {α : Type*} [DistribLattice α] {C : Choice α}

private theorem acceptable_ext {x y : Acceptable C} (h : x.schedule = y.schedule) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The range and fixed-point descriptions of acceptable schedules agree.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, consistency. -/
theorem mem_range_iff_fixed (x : α) : x ∈ range C.choose ↔ C.choose x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact C.choose_choose y
  · exact fun h => ⟨x, h⟩

/-- Lean writes `x ≤ y` for the paper's `y ≽ x`: choosing from their joined
offers produces `y`. Thus better schedules are higher in the order.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1. -/
instance : LE (Acceptable C) where
  le x y := C.choose (y.schedule ⊔ x.schedule) = y.schedule

/-- Revealed preference on acceptable schedules is a partial order.

Derived here using stationarity for transitivity, and commutativity and
fixedness for antisymmetry and reflexivity.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, Corollary 1. -/
instance : PartialOrder (Acceptable C) where
  le_refl x := by change C.choose (x.schedule ⊔ x.schedule) = x.schedule; rw [sup_idem, x.fixed]
  le_trans x y z hxy hyz := by
    change C.choose (y.schedule ⊔ x.schedule) = y.schedule at hxy
    change C.choose (z.schedule ⊔ y.schedule) = z.schedule at hyz
    change C.choose (z.schedule ⊔ x.schedule) = z.schedule
    calc
      _ = C.choose (C.choose (z.schedule ⊔ y.schedule) ⊔ x.schedule) := by rw [hyz]
      _ = C.choose ((y.schedule ⊔ x.schedule) ⊔ z.schedule) := by
        rw [← C.stationary]
        congr 1
        ac_rfl
      _ = z.schedule := by rw [C.stationary, hxy, sup_comm, hyz]
  le_antisymm x y hxy hyx := by
    apply acceptable_ext
    change C.choose (y.schedule ⊔ x.schedule) = y.schedule at hxy
    change C.choose (x.schedule ⊔ y.schedule) = x.schedule at hyx
    rw [sup_comm] at hyx
    exact hyx.symm.trans hxy

/-- The source order is determined by choice from the two joined offers.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1. -/
theorem revealed_le_iff_choose (x y : Acceptable C) :
    x ≤ y ↔ C.choose (y.schedule ⊔ x.schedule) = y.schedule := Iff.rfl

/-- The join in revealed preference is choice from the ambient join.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, Corollary 1. -/
instance : SemilatticeSup (Acceptable C) where
  sup x y := ⟨C.choose (x.schedule ⊔ y.schedule), C.choose_choose _⟩
  le_sup_left x y := by
    change C.choose (C.choose (x.schedule ⊔ y.schedule) ⊔ x.schedule) = _
    rw [← C.stationary, sup_eq_left.mpr le_sup_left]
  le_sup_right x y := by
    change C.choose (C.choose (x.schedule ⊔ y.schedule) ⊔ y.schedule) = _
    rw [← C.stationary, sup_eq_left.mpr le_sup_right]
  sup_le x y z hx hy := by
    change C.choose (z.schedule ⊔ x.schedule) = z.schedule at hx
    change C.choose (z.schedule ⊔ y.schedule) = z.schedule at hy
    change C.choose (z.schedule ⊔ C.choose (x.schedule ⊔ y.schedule)) = z.schedule
    rw [sup_comm z.schedule, ← C.stationary, sup_comm (x.schedule ⊔ y.schedule),
      ← sup_assoc, C.stationary, hx, hy]

/-- The coordinate formula for the revealed-preference join.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, Corollary 1. -/
theorem schedule_sup (x y : Acceptable C) :
    (x ⊔ y).schedule = C.choose (x.schedule ⊔ y.schedule) := rfl

/-- The offer fiber of an acceptable schedule: all offers choosing that schedule.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, closure. -/
def fiber (x : Acceptable C) : Set α := {y | C.choose y = x.schedule}

/-- The fiber of a fixed schedule is closed under ambient joins.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, before Lemma 3. -/
theorem supClosed_fiber (x : Acceptable C) : SupClosed (fiber x) := by
  intro y hy z hz
  change C.choose y = x.schedule at hy
  change C.choose z = x.schedule at hz
  change C.choose (y ⊔ z) = x.schedule
  rw [C.stationary, hy, sup_comm, C.stationary, hz, sup_idem, x.fixed]

/-- The property that every acceptable schedule's offer fiber has a
largest element. The schedule-box results discharge this condition.

Derived here to isolate the order argument from the existence of the closure.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, closure. -/
def HasClosures (C : Choice α) : Prop := ∀ x : Acceptable C, ∃ y, IsGreatest (fiber x) y

/-- The closure is the greatest offer choosing `x`; this is its attained supremum.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, closure. -/
noncomputable def closure (h : C.HasClosures) (x : Acceptable C) : α := (h x).choose

/-- The closure lies in the fiber and dominates every offer in the fiber.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2.1, closure. -/
theorem closure_isGreatest (h : C.HasClosures) (x : Acceptable C) :
    IsGreatest (fiber x) (closure h x) := (h x).choose_spec

/-- Revealed preference is equivalent to fitting inside the closure of the
better schedule. In the reverse direction, consistency applies between
that schedule and its closure.

Derived here from the two directions of the greatest-fiber characterization.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, proof of Lemma 3. -/
theorem revealed_le_iff_schedule_le_closure (h : C.HasClosures) (x y : Acceptable C) :
    x ≤ y ↔ x.schedule ≤ closure h y := by
  rw [revealed_le_iff_choose]
  refine ⟨fun he => le_sup_right.trans ((closure_isGreatest h y).2 he), ?_⟩
  intro hx
  have hy : y.schedule ≤ closure h y := (closure_isGreatest h y).2 y.fixed
  have hc : C.choose (closure h y) = y.schedule := (closure_isGreatest h y).1
  exact (C.consistent (hc.symm ▸ le_sup_left) (sup_le hy hx)).trans hc

/-- Choose from the ambient meet of the two closures, not from the meet of
the two original schedules. The result is acceptable by idempotence.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, Lemma 3. -/
noncomputable def meet (h : C.HasClosures) (x y : Acceptable C) : Acceptable C :=
  ⟨C.choose (closure h x ⊓ closure h y), C.choose_choose _⟩

/-- The closure formula gives the greatest lower bound for revealed preference.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, Lemma 3. -/
theorem meet_isGLB (h : C.HasClosures) (x y : Acceptable C) :
    IsGLB ({x, y} : Set (Acceptable C)) (meet h x y) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact (revealed_le_iff_schedule_le_closure h _ _).mpr
        ((C.contractive _).trans inf_le_left)
    · exact (revealed_le_iff_schedule_le_closure h _ _).mpr
        ((C.contractive _).trans inf_le_right)
  · intro z hz
    have hx := (revealed_le_iff_schedule_le_closure h z x).mp (hz (mem_insert _ _))
    have hy := (revealed_le_iff_schedule_le_closure h z y).mp
      (hz (mem_insert_of_mem _ (mem_singleton _)))
    change C.choose (C.choose (closure h x ⊓ closure h y) ⊔ z.schedule) = _
    rw [← C.stationary, sup_eq_left.mpr (le_inf hx hy)]
    rfl

/-- Acceptable schedules form a lattice when their closures exist. This
uses the revealed-preference order, not the pointwise offer order.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, Corollary 1 and Lemma 3. -/
@[instance_reducible]
noncomputable def revealedLattice (h : C.HasClosures) : Lattice (Acceptable C) where
  inf := meet h
  inf_le_left x y := (meet_isGLB h x y).1 (mem_insert _ _)
  inf_le_right x y := (meet_isGLB h x y).1 (mem_insert_of_mem _ (mem_singleton _))
  le_inf x y z hxy hxz := (meet_isGLB h y z).2 (by
    intro a ha
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact hxy
    · exact hxz)

end Choice

end MathlibExt.GameTheory.Matching.ScheduleChoice
