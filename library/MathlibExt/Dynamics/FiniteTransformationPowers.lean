/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Stable powers of a finite transformation

The powers are functions, with the zeroth power the identity. Their eventual period need not
be the period of any point: disjoint cycles of lengths three and five give period fifteen on
eight states. It is the first repeating index, not the common period, that is bounded here by
the state count.

The common-period statement below distinguishes a multiple of all cycle lengths from the length
of a longest cycle.
-/

public section

namespace Function

open Set

variable {α : Type*} (f : α → α)

/-- The least common multiple of the least periods of the periodic points (fixed points and
cycle states) of a map on a finite type. Transient points, whose minimal period is zero,
contribute no factor. -/
@[expose] noncomputable def recurrentPeriod [Finite α] : ℕ :=
  (periodicPts f).toFinite.toFinset.lcm (minimalPeriod f)

/-- The common period divides `q` exactly when every periodic point has period `q`. -/
theorem recurrentPeriod_dvd_iff [Finite α] {q : ℕ} :
    recurrentPeriod f ∣ q ↔ ∀ x ∈ periodicPts f, IsPeriodicPt f q x := by
  simp [recurrentPeriod, Finset.lcm_dvd_iff, isPeriodicPt_iff_minimalPeriod_dvd]

/-- The common period of a map on a finite type is positive, even when the type is empty. -/
theorem recurrentPeriod_pos [Finite α] : 0 < recurrentPeriod f :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x hx ↦
    (minimalPeriod_pos_of_mem_periodicPts (by simpa only [Set.Finite.mem_toFinset] using hx)).ne')

/-- The least period of each periodic point divides the common period. -/
theorem minimalPeriod_dvd_recurrentPeriod [Finite α] {x : α} (hx : x ∈ periodicPts f) :
    minimalPeriod f x ∣ recurrentPeriod f :=
  ((recurrentPeriod_dvd_iff f).mp dvd_rfl x hx).minimalPeriod_dvd

/-- After as many steps as there are states, every orbit has reached a periodic point. -/
theorem iterate_card_mem_periodicPts [Fintype α] (x : α) :
    f^[Fintype.card α] x ∈ periodicPts f := by
  let N := Fintype.card α
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (N + 1) ↦ f^[i.val] x) (by simp [N])
  have enter (a b : Fin (N + 1)) (hlt : a < b) (h : f^[a.val] x = f^[b.val] x) :
      f^[N] x ∈ periodicPts f := by
    have hba : a.val < b.val := hlt
    have ha : a.val ≤ N := Nat.le_of_lt_succ a.isLt
    have hp : IsPeriodicPt f (b.val - a.val) (f^[a.val] x) := by
      change f^[b.val - a.val] (f^[a.val] x) = f^[a.val] x
      rw [← iterate_add_apply, Nat.sub_add_cancel hba.le, h]
    have hx := hp.apply_iterate (N - a.val)
    rw [← iterate_add_apply, Nat.sub_add_cancel ha] at hx
    exact mk_mem_periodicPts (Nat.sub_pos_of_lt hba) hx
  rcases lt_or_gt_of_ne hij with h | h
  · exact enter i j h he
  · exact enter j i h he.symm

/-- The `k`-th and `(k + q)`-th powers agree exactly when every point in the image of the
`k`-th power has period `q`. -/
theorem iterate_eq_iterate_add_iff (k q : ℕ) :
    f^[k] = f^[k + q] ↔ ∀ y ∈ range f^[k], IsPeriodicPt f q y := by
  rw [Nat.add_comm k q, iterate_add, funext_iff]
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact (h x).symm
  · intro h x
    exact (h _ ⟨x, rfl⟩).symm

/-- The first repetition of the powers of a finite map begins by the cardinality of its domain.
At each later phase the image is precisely the periodic points, and the repeating offsets are
exactly the multiples of their common period. -/
theorem exists_stable_powers [Fintype α] :
    ∃ p ≤ Fintype.card α,
      IsLeast {k | ∃ q > 0, f^[k] = f^[k + q]} p ∧
      0 < recurrentPeriod f ∧
      (∀ r, f^[p + r] = f^[p + r + recurrentPeriod f] ∧ range f^[p + r] = periodicPts f) ∧
      (∀ k ≥ p, ∀ q, f^[k] = f^[k + q] ↔ recurrentPeriod f ∣ q) ∧
      (∀ k ≥ p, IsLeast {q | 0 < q ∧ f^[k] = f^[k + q]} (recurrentPeriod f)) ∧
      (∀ x ∈ periodicPts f,
        minimalPeriod f x ∣ recurrentPeriod f ∧ minimalPeriod f x ≤ recurrentPeriod f) ∧
      (recurrentPeriod f = 1 ↔ f^[p] = f^[p + 1]) := by
  classical
  have someEntry : ∃ k, ∀ x, f^[k] x ∈ periodicPts f := ⟨_, iterate_card_mem_periodicPts f⟩
  let p := Nat.find someEntry
  let L := recurrentPeriod f
  have pos : 0 < L := recurrentPeriod_pos f
  have image (k : ℕ) (hk : p ≤ k) : range f^[k] = periodicPts f := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm, iterate_add_apply]
      exact ((bijOn_periodicPts f).mapsTo.iterate r) (Nat.find_spec someEntry x)
    · intro y hy
      obtain ⟨x, _, h⟩ := (bijOn_periodicPts f).surjOn.iterate k hy
      exact ⟨x, h⟩
  have offsets (k : ℕ) (hk : p ≤ k) (q : ℕ) : f^[k] = f^[k + q] ↔ L ∣ q := by
    rw [iterate_eq_iterate_add_iff, image k hk, recurrentPeriod_dvd_iff]
  refine ⟨p, Nat.find_min' someEntry (iterate_card_mem_periodicPts f),
    ⟨⟨L, pos, (offsets p le_rfl L).2 dvd_rfl⟩, ?_⟩, pos, ?_, offsets, ?_, ?_, ?_⟩
  · rintro k ⟨q, hq, h⟩
    exact Nat.find_min' someEntry fun x ↦ mk_mem_periodicPts hq
      ((iterate_eq_iterate_add_iff f k q).mp h _ ⟨x, rfl⟩)
  · intro r
    exact ⟨(offsets _ (Nat.le_add_right p r) L).2 dvd_rfl, image _ (Nat.le_add_right p r)⟩
  · intro k hk
    exact ⟨⟨pos, (offsets k hk L).2 dvd_rfl⟩, fun q hq ↦ Nat.le_of_dvd hq.1
      ((offsets k hk q).1 hq.2)⟩
  · intro x hx
    have h := minimalPeriod_dvd_recurrentPeriod f hx
    exact ⟨h, Nat.le_of_dvd pos h⟩
  · rw [offsets p le_rfl, Nat.dvd_one]

end Function
