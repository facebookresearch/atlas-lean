/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Smallest-last orders of set systems

Rank the vertices of a finite type `β` and look at finitely many edges `S i ⊆ β`: the top count
at a rank `v` is the number of nonempty edges whose largest rank is `v` (`topCount`). Some
ranking of the vertices by `0, …, |β| - 1` has `(v + 1) * topCount v ≤ ∑ i, #(S i)` at every
rank `v`. The proof uses the smallest-last order of Szekeres and Wilf and of Matula and Beck,
which ranks last a vertex lying in the fewest edges, then removes it with the edges containing it
and ranks the other vertices in the same way; this bound for edges of any size is formalized here.

## Main definitions

* `DegeneracyOrder.topCount`: the number of nonempty edges whose largest rank is a given rank.

## Main results

* `DegeneracyOrder.sum_topCount_le_card`: the top counts over any set of ranks add up to at most
  the number of edges.
* `DegeneracyOrder.exists_equiv_mul_topCount_le`: some ranking of the vertices by
  `0, …, |β| - 1` has `(v + 1) * topCount v ≤ ∑ i, #(S i)` at every rank `v`.
-/

@[expose] public section

namespace DegeneracyOrder

open Finset

variable {ι β : Type*} [Fintype ι]

/-- The number of nonempty edges whose largest rank under `r` is `v`. -/
def topCount (S : ι → Finset β) (r : β → ℕ) (v : ℕ) : ℕ :=
  (univ.filter fun i => (∀ y ∈ S i, r y ≤ v) ∧ ∃ y ∈ S i, r y = v).card

/-- The top counts over any set of ranks add up to at most the number of edges. -/
theorem sum_topCount_le_card (S : ι → Finset β) (r : β → ℕ) (V : Finset ℕ) :
    ∑ v ∈ V, topCount S r v ≤ Fintype.card ι := by
  classical
  have hone : ∀ i, (V.filter fun v => (∀ y ∈ S i, r y ≤ v) ∧ ∃ y ∈ S i, r y = v).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.2 fun v hv w hw => ?_
    obtain ⟨-, hv1, y, hy, rfl⟩ := Finset.mem_filter.1 hv
    obtain ⟨-, hw1, z, hz, rfl⟩ := Finset.mem_filter.1 hw
    exact le_antisymm (hw1 y hy) (hv1 z hz)
  calc ∑ v ∈ V, topCount S r v
      = ∑ v ∈ V, ∑ i, if (∀ y ∈ S i, r y ≤ v) ∧ ∃ y ∈ S i, r y = v then 1 else 0 := by
        simp only [topCount, Finset.card_filter]
    _ = ∑ i, ∑ v ∈ V, if (∀ y ∈ S i, r y ≤ v) ∧ ∃ y ∈ S i, r y = v then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ i, (V.filter fun v => (∀ y ∈ S i, r y ≤ v) ∧ ∃ y ∈ S i, r y = v).card := by
        simp only [Finset.card_filter]
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => hone i
    _ = Fintype.card ι := by simp

namespace Internal

/-- If every rank is below `v`, no edge has its top at rank `v`. -/
private theorem topCount_eq_zero (S : ι → Finset β) {r : β → ℕ} {v : ℕ} (hr : ∀ y, r y < v) :
    topCount S r v = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ h => by
    obtain ⟨y, -, hy⟩ := h.2
    have := hr y
    omega)

variable [DecidableEq β]

/-- The degree of `y` in the edges contained in `U`. -/
private def deg (S : ι → Finset β) (U : Finset β) (y : β) : ℕ :=
  (univ.filter fun i => S i ⊆ U ∧ y ∈ S i).card

/-- Double counting: the degrees inside `U` add up to the total size of the edges inside `U`. -/
private theorem sum_deg (S : ι → Finset β) (U : Finset β) :
    ∑ y ∈ U, deg S U y = ∑ i ∈ univ.filter (fun i => S i ⊆ U), (S i).card := by
  classical
  simp only [deg, Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : S i ⊆ U
  · simp only [hi, true_and]
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hy => hi hy
  · simp [hi]

/-- Greedy smallest-last ranking of a vertex set `U` of size `n`, by induction on `n`. -/
private theorem exists_rank (S : ι → Finset β) :
    ∀ (n : ℕ) (U : Finset β), U.card = n →
      ∃ r : β → ℕ, Set.InjOn r U ∧ (∀ x ∈ U, r x < n) ∧
        ∀ v < n, (v + 1) *
            (univ.filter fun i => S i ⊆ U ∧ (∀ y ∈ S i, r y ≤ v) ∧ ∃ y ∈ S i, r y = v).card ≤
          ∑ i ∈ univ.filter (fun i => S i ⊆ U), (S i).card := by
  intro n
  induction n with
  | zero =>
    intro U hU
    refine ⟨fun _ => 0, ?_, ?_, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
    · rw [Finset.card_eq_zero.1 hU]
      simp
    · intro x hx
      simp [Finset.card_eq_zero.1 hU] at hx
  | succ n ih =>
    intro U hU
    have hne : U.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hxU, hxmin⟩ := Finset.exists_min_image U (deg S U) hne
    have hU' : (U.erase x).card = n := by rw [Finset.card_erase_of_mem hxU, hU]; rfl
    obtain ⟨r', hinj', hlt', hcount'⟩ := ih (U.erase x) hU'
    refine ⟨fun y => if y = x then n else r' y, ?_, ?_, ?_⟩
    · intro y hy z hz hyz
      dsimp only at hyz
      by_cases hyx : y = x <;> by_cases hzx : z = x
      · rw [hyx, hzx]
      · have := hlt' z (Finset.mem_erase.2 ⟨hzx, hz⟩)
        rw [ite_eq_left hyx, ite_eq_right hzx] at hyz
        omega
      · have := hlt' y (Finset.mem_erase.2 ⟨hyx, hy⟩)
        rw [ite_eq_right hyx, ite_eq_left hzx] at hyz
        omega
      · rw [ite_eq_right hyx, ite_eq_right hzx] at hyz
        exact hinj' (Finset.mem_erase.2 ⟨hyx, hy⟩) (Finset.mem_erase.2 ⟨hzx, hz⟩) hyz
    · intro y hy
      dsimp only
      by_cases hyx : y = x
      · rw [ite_eq_left hyx]
        omega
      · have := hlt' y (Finset.mem_erase.2 ⟨hyx, hy⟩)
        rw [ite_eq_right hyx]
        omega
    · intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hvn | hvn
      · -- an edge whose top rank is below `n` avoids `x`, so it lies in `U.erase x`
        have hsub : (univ.filter fun i => S i ⊆ U ∧
              (∀ y ∈ S i, (if y = x then n else r' y) ≤ v) ∧
                ∃ y ∈ S i, (if y = x then n else r' y) = v) ⊆
            univ.filter fun i => S i ⊆ U.erase x ∧ (∀ y ∈ S i, r' y ≤ v) ∧
              ∃ y ∈ S i, r' y = v := by
          intro i hi
          obtain ⟨-, hSU, hall, y, hy, hyv⟩ := Finset.mem_filter.1 hi
          have hne : ∀ z ∈ S i, z ≠ x := fun z hz hzx => by
            have := hall z hz
            rw [ite_eq_left hzx] at this
            omega
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z hz =>
            Finset.mem_erase.2 ⟨hne z hz, hSU hz⟩, fun z hz => ?_, y, hy, ?_⟩
          · have := hall z hz
            rwa [ite_eq_right (hne z hz)] at this
          · rwa [ite_eq_right (hne y hy)] at hyv
        have hsum : ∑ i ∈ univ.filter (fun i => S i ⊆ U.erase x), (S i).card ≤
            ∑ i ∈ univ.filter (fun i => S i ⊆ U), (S i).card := by
          refine Finset.sum_le_sum_of_subset fun i hi => ?_
          obtain ⟨-, hi⟩ := Finset.mem_filter.1 hi
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.trans (Finset.erase_subset _ _)⟩
        calc (v + 1) * _ ≤ (v + 1) * (univ.filter fun i => S i ⊆ U.erase x ∧
              (∀ y ∈ S i, r' y ≤ v) ∧ ∃ y ∈ S i, r' y = v).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
          _ ≤ _ := hcount' v hvn
          _ ≤ _ := hsum
      · -- an edge whose top rank is `n` contains `x`
        rw [hvn]
        have hsub : (univ.filter fun i => S i ⊆ U ∧
              (∀ y ∈ S i, (if y = x then n else r' y) ≤ n) ∧
                ∃ y ∈ S i, (if y = x then n else r' y) = n) ⊆
            univ.filter fun i => S i ⊆ U ∧ x ∈ S i := by
          intro i hi
          obtain ⟨-, hSU, -, y, hy, hyv⟩ := Finset.mem_filter.1 hi
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hSU, ?_⟩
          by_cases hyx : y = x
          · exact hyx ▸ hy
          · have := hlt' y (Finset.mem_erase.2 ⟨hyx, hSU hy⟩)
            rw [ite_eq_right hyx] at hyv
            omega
        have hmin : U.card • deg S U x ≤ ∑ y ∈ U, deg S U y :=
          Finset.card_nsmul_le_sum _ _ _ hxmin
        rw [smul_eq_mul, hU, sum_deg] at hmin
        exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans hmin

/-- When every edge lies inside `U`, the top count is at most the matching count inside `U`. -/
private theorem topCount_le_card (S : ι → Finset β) {U : Finset β} (hU : ∀ i, S i ⊆ U)
    (r : β → ℕ) (v : ℕ) :
    topCount S r v ≤
      (univ.filter fun i => S i ⊆ U ∧ (∀ y ∈ S i, r y ≤ v) ∧ ∃ y ∈ S i, r y = v).card :=
  Finset.card_le_card fun i hi => by
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_filter]
    exact ⟨hi.1, hU i, hi.2⟩

end Internal

/-- Some ranking `e` of the vertices has `(v + 1) * topCount v ≤ ∑ i, #(S i)` at every rank `v`. -/
theorem exists_equiv_mul_topCount_le [Fintype β] (S : ι → Finset β) :
    ∃ e : β ≃ Fin (Fintype.card β),
      ∀ v : ℕ, (v + 1) * topCount S (fun y => (e y : ℕ)) v ≤ ∑ i, (S i).card := by
  classical
  obtain ⟨r, hinj, hlt, hcount⟩ :=
    Internal.exists_rank S (Fintype.card β) Finset.univ Finset.card_univ
  let f : β → Fin (Fintype.card β) := fun y => ⟨r y, hlt y (Finset.mem_univ _)⟩
  have hf : Function.Injective f := fun y z hyz =>
    hinj (Finset.mem_coe.2 (Finset.mem_univ y)) (Finset.mem_coe.2 (Finset.mem_univ z))
      (Fin.ext_iff.1 hyz)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, (Fintype.card_fin _).symm⟩), fun v => ?_⟩
  change (v + 1) * topCount S (fun y => r y) v ≤ ∑ i, (S i).card
  rcases lt_or_ge v (Fintype.card β) with hv | hv
  · have hsum : ∑ i ∈ univ.filter (fun i => S i ⊆ univ), (S i).card = ∑ i, (S i).card := by
      rw [Finset.filter_true_of_mem fun i _ => Finset.subset_univ (S i)]
    refine le_trans ?_ ((hcount v hv).trans hsum.le)
    exact Nat.mul_le_mul_left _ (Internal.topCount_le_card S (fun i => Finset.subset_univ _) _ _)
  · rw [Internal.topCount_eq_zero S fun y => (hlt y (Finset.mem_univ _)).trans_le hv, Nat.mul_zero]
    exact Nat.zero_le _

end DegeneracyOrder
