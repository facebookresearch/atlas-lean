/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.HistoryBound
public import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.ReservoirMoment
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Injective choices from a batch of ready vertices

When the obstruction charge is less than one, process the vertices in increasing order
of candidate count. Fewer than half the candidates for the next vertex can have been
used. The order is chosen anew at every batch, using its actual parent images.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

variable {V X : Type*} [DecidableEq V] [DecidableEq X]

/-- Terminal weight for each vertex with position pool `pool v`. A nonempty pool
of size `M` gives weight `2 / M`. -/
def charge (pool : V → Finset X) (v : V) : ℝ := 2 / (pool v).card

variable {pool C : V → Finset X} {A S T : Finset V}

omit [DecidableEq X] [DecidableEq V] in
private lemma count_bound (hp : ∀ v, (pool v).Nonempty)
    (small : (∑ v ∈ A, charge pool v * deficit (pool v) (C v)) < 1)
    {j : V} (hj : j ∈ A) (hs : S ⊆ A) (hj' : j ∉ S)
    (order : ∀ v ∈ S, (C v).card ≤ (C j).card) :
    2 * (S.card + 1) ≤ (C j).card := by
  classical
  let m := max 1 (C j).card
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  have h : (∑ _v ∈ insert j S, (2 : ℝ) / m) < 1 := by
    apply lt_of_le_of_lt _ small
    refine (sum_le_sum (g := fun v => charge pool v * deficit (pool v) (C v)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (insert_subset hj hs) (fun v _ _ =>
        mul_nonneg (by unfold charge; positivity) (deficit_nonneg _ _)))
    intro v hv
    have hvj : (C v).card ≤ (C j).card := by
      rcases mem_insert.mp hv with rfl | h
      · exact le_rfl
      · exact order v h
    have hb : 0 < ((pool v).card : ℝ) := by exact_mod_cast card_pos.mpr (hp v)
    unfold charge deficit
    rw [← mul_div_assoc, div_mul_cancel₀ _ hb.ne']
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
      exact_mod_cast max_le_max le_rfl hvj)
  rw [sum_const, nsmul_eq_mul, card_insert_of_notMem hj', ← mul_div_assoc,
    div_lt_iff₀ hm, one_mul] at h
  have : (S.card + 1) * 2 < m := by exact_mod_cast h
  unfold m at this
  omega

omit [DecidableEq V] in
/-- Removing the already used positions leaves at least half the candidates
by `Finset.card_le_card_sdiff_add_card` and `Finset.card_image_le`. -/
private lemma choices_left {j : V} (g : V → X) (pool : Finset X)
    (h : 2 * (S.card + 1) ≤ (C j).card) :
    (C j \ S.image g).Nonempty ∧
      (pool.card : ℝ) ≤ 2 * deficit pool (C j) * (C j \ S.image g).card := by
  have he := card_le_card_sdiff_add_card (s := C j) (t := S.image g)
  have hl : (S.image g).card ≤ S.card := card_image_le
  have hp : 1 ≤ (C j).card := by omega
  refine ⟨card_pos.mp (by omega), ?_⟩
  have hd : 0 < ((C j).card : ℝ) := by exact_mod_cast hp
  have hb : ((C j).card : ℝ) ≤ 2 * ((C j \ S.image g).card : ℝ) :=
    by exact_mod_cast (show (C j).card ≤ 2 * (C j \ S.image g).card by omega)
  unfold deficit
  rw [max_eq_right hp]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) pool.card)]

variable {P : V → Finset V} {F : V → (V → X) → ℝ} {f : V → X}

omit [DecidableEq X] in
/-- Suppose every vertex in `A ⊆ T` has all its parents outside the remaining set
`T`. Pools are nonempty, candidate sets lie in their pools, and costs on `A` equal
the corresponding deficits throughout assignments to `A`. If every injective
assignment of these candidates leads to a blocked subtree on `T ∖ A`, the node
before the batch is blocked too. Empty candidate sets are allowed. -/
theorem blocked_batch (hp : ∀ v, (pool v).Nonempty) (ha : A ⊆ T)
    (ready : ∀ v ∈ A, Disjoint (P v) T) (sub : ∀ v ∈ A, C v ⊆ pool v)
    (fixed : ∀ g : V → X, (∀ v ∉ A, g v = f v) → ∀ v ∈ A, F v g = deficit (pool v) (C v))
    (next : ∀ g : V → X, (∀ v ∉ A, g v = f v) → (∀ v ∈ A, g v ∈ C v) →
      Set.InjOn g A → Blocked pool P (charge pool) F (T \ A) g) :
    Blocked pool P (charge pool) F T f := by
  classical
  by_cases h : 1 ≤ ∑ v ∈ A, charge pool v * deficit (pool v) (C v)
  · refine Blocked.stop ha ready (h.trans_eq (sum_congr rfl fun v hv => ?_))
    rw [fixed f (fun _ _ => rfl) v hv]
  suffices ∀ S : Finset V, S.card ≤ A.card → S ⊆ A → ∀ g : V → X,
      (∀ v ∉ S, g v = f v) → (∀ v ∈ S, g v ∈ C v) →
      Set.InjOn g S → (∀ v ∈ S, ∀ u ∈ A \ S, (C v).card ≤ (C u).card) →
      Blocked pool P (charge pool) F (T \ S) g by
    simpa using this ∅ (by simp) (empty_subset _) f (by simp) (by simp) (by simp) (by simp)
  intro S hS
  refine Finset.strongDownwardInductionOn S ?_ hS
  · intro S ih _ hs g agree valid inj sort
    by_cases he : S = A
    · subst S
      exact next g agree valid inj
    have hn : (A \ S).Nonempty := sdiff_nonempty.mpr (fun h' => he (Subset.antisymm hs h'))
    obtain ⟨j, hj, hmin⟩ := exists_min_image _ (fun v => (C v).card) hn
    obtain ⟨hjA, hjS⟩ := mem_sdiff.mp hj
    have hb := count_bound hp (lt_of_not_ge h) hjA hs hjS (fun v hv => sort v hv j hj)
    obtain ⟨ne, size⟩ := choices_left g (pool j) hb
    have hjT : j ∈ T \ S := mem_sdiff.mpr ⟨ha hjA, hjS⟩
    have c := fixed g (fun v hv => agree v (mt (@hs v) hv)) j hjA
    rw [← c] at size
    refine Blocked.step hjT ((ready j hjA).mono_right sdiff_subset)
      (sdiff_subset.trans (sub j hjA)) ne size ?_
    intro x hx
    rw [← sdiff_insert]
    have hin := insert_subset hjA hs
    have eq (v) (hv : v ∈ S) : update g j x v = g v :=
      update_of_ne (show v ≠ j by rintro rfl; contradiction) _ _
    refine ih (card_le_card hin) (ssubset_insert hjS) hin (update g j x) ?_ ?_ ?_ ?_
    · intro v hv
      have hne : v ≠ j := by rintro rfl; exact hv (mem_insert_self _ _)
      rw [update_of_ne hne, agree v (fun h' => hv (mem_insert_of_mem h'))]
    · intro v hv
      rcases mem_insert.mp hv with rfl | h'
      · rw [update_self]
        exact (mem_sdiff.mp hx).1
      rw [eq v h']
      exact valid v h'
    · rw [coe_insert, Set.injOn_insert (show j ∉ (S : Set V) from hjS)]
      constructor
      · intro u hu v hv h'
        rw [eq u hu, eq v hv] at h'
        exact inj hu hv h'
      · rintro ⟨v, hv, e⟩
        rw [eq v hv, update_self] at e
        exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨v, hv, e⟩)
    · intro v hv u hu
      rw [sdiff_insert] at hu
      rcases mem_insert.mp hv with rfl | h'
      · exact hmin _ (mem_erase.mp hu).2
      · exact sort v h' u (mem_erase.mp hu).2

end MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
