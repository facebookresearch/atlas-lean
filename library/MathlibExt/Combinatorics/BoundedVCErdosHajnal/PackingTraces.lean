/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.PackingCut
public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.WeightedUnitDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One-step changes of a sampled set family

Deleting a sampled coordinate merges pairs of trace classes. The smaller sizes of the merged
classes are bounded above by the weighted unit-distance inequality. Adding a coordinate to a
sample splits trace classes, with a lower bound from pairwise separation in the original family.
-/

namespace MathlibExt.Combinatorics.VCPacking

open Finset UnitDistance

variable {V : Type*} [DecidableEq V]

/-- The distinct traces of a family on a sample, regarded as subsets of the original ground set. -/
@[expose] public def traces (F : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  F.image (S ∩ ·)

/-- The members of a family having a given trace on the sample. -/
@[expose] public def fiber (F : Finset (Finset V)) (S p : Finset V) : Finset (Finset V) :=
  F.filter fun r => S ∩ r = p

private theorem mem_traces {F : Finset (Finset V)} {S p : Finset V} :
    p ∈ traces F S ↔ (fiber F S p).Nonempty := by simp [traces, fiber, Finset.Nonempty]

private theorem fiber_sum (F : Finset (Finset V)) (S : Finset V) :
    ∑ p ∈ traces F S, (fiber F S p).card = F.card :=
  (card_eq_sum_card_fiberwise fun _ => mem_image_of_mem _).symm

/-- Shattering by traces on a sample implies shattering by the original family. -/
public theorem shatters_of_traces {F : Finset (Finset V)} {S p : Finset V}
    (h : (traces F S).Shatters p) : F.Shatters p := by
  obtain ⟨q, hq, hp⟩ := h.exists_superset
  obtain ⟨r, _, rfl⟩ := mem_image.mp hq
  have hS := hp.trans inter_subset_left
  intro u hu
  obtain ⟨v, hv, he⟩ := h hu
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
  exact ⟨r, hr, by simpa [← inter_assoc, inter_eq_left.mpr hS] using he⟩

/-- The total sizes of the smaller sides of the cut inside each class of equal traces on `S`. -/
@[expose] public def gain (F : Finset (Finset V)) (S : Finset V) (a : V) : ℕ :=
  ∑ p ∈ traces F S, cut (fiber F S p) a

/-- Separation by at least `D` points implies a lower bound on the sum of the gains of all
possible single-coordinate refinements of a sample. -/
public theorem sum_gain_lower [Fintype V] (F : Finset (Finset V)) (S : Finset V) (D : ℕ)
    (hD : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → D ≤ (s \ t).card + (t \ s).card) :
    D * (F.card - (traces F S).card) ≤ 2 * ∑ a, gain F S a := by
  have split (p) : D * ((fiber F S p).card - 1) ≤ 2 * ∑ a, cut (fiber F S p) a :=
    le_two_mul_sum_cut _ _ fun s hs t ht => hD s (mem_filter.mp hs).1 t (mem_filter.mp ht).1
  have counts : ∑ p ∈ traces F S, ((fiber F S p).card - 1) + (traces F S).card = F.card := by
    calc
      _ = ∑ p ∈ traces F S, ((fiber F S p).card - 1 + 1) := by simp [sum_add_distrib]
      _ = ∑ p ∈ traces F S, (fiber F S p).card := sum_congr rfl fun p hp => by
        have hn := (mem_traces.mp hp).card_pos
        omega
      _ = F.card := fiber_sum ..
  rw [show F.card - (traces F S).card = ∑ p ∈ traces F S, ((fiber F S p).card - 1) by omega,
    mul_sum]
  unfold gain
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun p _ => split p

private theorem cut_erase_eq (F : Finset (Finset V)) {S : Finset V} {a : V} (ha : a ∈ S)
    {p : Finset V} (hp : a ∉ p) : cut (fiber F (S.erase a) p) a =
      min (fiber F S p).card (fiber F S (insert a p)).card := by
  have top : (fiber F (S.erase a) p).filter (a ∈ ·) = fiber F S (insert a p) := by
    ext r
    simp only [fiber, mem_filter, erase_inter, and_assoc]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨e, har⟩
      rw [← e, insert_erase (mem_inter.mpr ⟨ha, har⟩)]
    · intro e
      exact ⟨by rw [e, erase_insert hp], inter_subset_right (e ▸ mem_insert_self _ _)⟩
  have bot : (fiber F (S.erase a) p).filter (a ∉ ·) = fiber F S p := by
    ext r
    simp only [fiber, mem_filter, erase_inter, and_assoc]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨e, har⟩
      rwa [erase_eq_of_notMem (fun h => har (mem_inter.mp h).2)] at e
    · intro e
      exact ⟨by rw [e, erase_eq_of_notMem hp], fun h => hp (e ▸ mem_inter.mpr ⟨ha, h⟩)⟩
  simp only [cut, top, bot, min_comm]

private theorem gain_erase_eq (F : Finset (Finset V)) {S : Finset V} {a : V} (ha : a ∈ S) :
    gain F (S.erase a) a = ∑ p ∈ bases a (traces F S),
      min (fiber F S p).card (fiber F S (insert a p)).card := by
  have sub : bases a (traces F S) ⊆ traces F (S.erase a) := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_nonMemberSubfamily.mp (mem_inter.mp hp).1
    obtain ⟨r, hr, e⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨r, hr, by rw [erase_inter, e, erase_eq_of_notMem hn]⟩
  have no (p) (hp : p ∈ traces F (S.erase a)) : a ∉ p := by
    obtain ⟨r, _, rfl⟩ := mem_image.mp hp
    exact fun h => notMem_erase a S (mem_inter.mp h).1
  unfold gain
  calc
    _ = ∑ p ∈ traces F (S.erase a), min (fiber F S p).card (fiber F S (insert a p)).card :=
      sum_congr rfl fun p hp => cut_erase_eq F ha (no p hp)
    _ = _ := by
      symm
      apply sum_subset sub
      intro p hp hb
      by_cases h₁ : (fiber F S p).Nonempty
      · have h₂ : ¬ (fiber F S (insert a p)).Nonempty := fun h => hb (by
          simp [bases, mem_traces.mpr h₁, mem_traces.mpr h, no p hp])
        simp [not_nonempty_iff_eq_empty.mp h₂]
      · simp [not_nonempty_iff_eq_empty.mp h₁]

/-- For a finite ground type, summing the gains recovered by deleting one coordinate of a sample
costs at most the VC-dimension times the cardinality of the original family. -/
public theorem sum_gain_erase_le [Finite V] (F : Finset (Finset V)) (S : Finset V) :
    ∑ a ∈ S, gain F (S.erase a) a ≤ F.vcDim * F.card := by
  let instFintype : Fintype V := Fintype.ofFinite V
  let w (p : Finset V) := (fiber F S p).card
  have vd : (traces F S).vcDim ≤ F.vcDim := Finset.sup_le fun _ hp =>
    (shatters_of_traces (mem_shatterer.mp hp)).card_le_vcDim
  calc
    _ = ∑ a ∈ S, ∑ p ∈ bases a (traces F S), min (w p) (w (insert a p)) :=
      sum_congr rfl fun _ ha => gain_erase_eq _ ha
    _ ≤ ∑ a, ∑ p ∈ bases a (traces F S), min (w p) (w (insert a p)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ ≤ _ := (sum_min_weight_le (traces F S) w).trans (by
      unfold w
      rw [fiber_sum]
      exact Nat.mul_le_mul_right F.card vd)

end MathlibExt.Combinatorics.VCPacking
