/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Bounded reuse when choosing supports with arbitrary prescribed roots
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Selecting bounded supports with bounded reuse.** On an alphabet of $n$ letters, take at
most $bn$ indices with $b>0$. For each index and every forbidden $F$ with $a|F|\le n$, assume
some support of size at most $h$ avoids $F$ and satisfies the index's specified predicate. Then
one can select such an acceptable support of size at most $h$ per index, with every letter in at
most $ab(h+1)$ selected supports. The predicate is arbitrary; no positivity of $a$ or $h$ is
required.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: bounded-degree allocation; finite support selection)][glockKuhnLoOsthus2023]. -/
public theorem select_thin_supports {I : Type*} [Fintype I] (n a b h : ℕ) (hb : 0 < b)
    (count : Fintype.card I ≤ b * n) (Good : I → Finset (Fin n) → Prop)
    (available : ∀ i (F : Finset (Fin n)), a * F.card ≤ n →
      ∃ T : Finset (Fin n), T.card ≤ h ∧ Disjoint T F ∧ Good i T) :
    ∃ T : I → Finset (Fin n), (∀ i, (T i).card ≤ h ∧ Good i (T i)) ∧
      ∀ v, (Finset.univ.filter fun i ↦ v ∈ T i).card ≤ a * b * (h + 1) := by
  classical
  let c := a * b * (h+1)
  have fill (S : Finset I) : ∃ T : I → Finset (Fin n), (∀ i ∈ S, (T i).card ≤ h ∧ Good i (T i)) ∧
      ∀ v, (S.filter fun i ↦ v ∈ T i).card ≤ c := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ ∅,by simp,by simp⟩
    | insert i S fresh ih =>
      obtain ⟨T,ok,cap⟩ := ih
      let load (v) := (S.filter fun i ↦ v ∈ T i).card
      let F := Finset.univ.filter fun v : Fin n ↦ c ≤ load v
      have sum : F.card * c ≤ S.card * h := calc
        _ ≤ ∑ v ∈ F, load v := by
          simpa using Finset.sum_le_sum (s := F) (f := fun _ ↦ c) (g := load)
            (fun v hv ↦ (Finset.mem_filter.mp hv).2)
        _ = ∑ j ∈ S, (F.filter fun v ↦ v ∈ T j).card :=
          (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := F)
            (fun j v ↦ v ∈ T j)).symm
        _ ≤ _ := by
          have cost (j) (hj : j ∈ S) : (F.filter fun v ↦ v ∈ T j).card ≤ h :=
            (Finset.card_le_card (fun _ he ↦ (Finset.mem_filter.mp he).2)).trans (ok j hj).1
          simpa using Finset.sum_le_sum cost
      have price : a * F.card ≤ n := Nat.le_of_mul_le_mul_right (c := b*(h+1)) (by
        calc
          _ = F.card*c := by dsimp only [c]; ring
          _ ≤ _ := sum
          _ ≤ (b*n)*(h+1) := Nat.mul_le_mul ((Finset.card_le_univ _).trans count) (Nat.le_succ _)
          _ = _ := by ring) (Nat.mul_pos hb (Nat.succ_pos _))
      obtain ⟨Y,small,away,good⟩ := available i F price
      let new := Function.update T i Y
      have me : new i = Y := Function.update_self ..
      have old (j) (hj : j ∈ S) : new j = T j :=
        Function.update_of_ne (fun eq : j = i ↦ fresh (eq ▸ hj)) ..
      refine ⟨new,fun j hj ↦ ?_,fun v ↦ ?_⟩
      · rcases Finset.mem_insert.mp hj with eq | hj
        · subst j; rw [me]; exact ⟨small,good⟩
        · rw [old j hj]; exact ok j hj
      · have keep : (S.filter fun j ↦ v ∈ new j) = S.filter fun j ↦ v ∈ T j :=
          Finset.filter_congr fun j hj ↦ by rw [old j hj]
        rw [Finset.filter_insert,me,keep]; by_cases vy : v ∈ Y
        · rw [ite_eq_left vy]; apply (Finset.card_insert_le ..).trans
          have below : ¬c ≤ load v := fun le ↦ Finset.disjoint_left.mp away vy
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩)
          change load v + 1 ≤ c; omega
        · rw [ite_eq_right vy]; exact cap v
  obtain ⟨T,good,cap⟩ := fill Finset.univ
  exact ⟨T,fun i ↦ good i (Finset.mem_univ _),cap⟩

end MathlibExt.Combinatorics.UniversalCycles
