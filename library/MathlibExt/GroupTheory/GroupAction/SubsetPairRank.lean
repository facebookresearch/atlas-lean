/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Setoid.Basic

/-!
# Rank of the symmetric group on subsets of a given size

For a finite set of size $n$ and $0 \le k \le n$, the diagonal orbits on ordered pairs
$(A,B)$ of $k$-subsets are indexed by $|A\setminus B|$, from $0$ to $\min(k,n-k)$ inclusive.
-/

open Equiv MulAction
open scoped Pointwise

namespace Set.powersetCard

variable {X : Type*} [DecidableEq X] {k : ℕ}

-- Match the second coordinate first, then act independently inside it and outside it.
private theorem orbitRel_pair_iff (A B C D : powersetCard X k) :
    orbitRel (Perm X) _ (A, B) (C, D) ↔ (A.val \ B.val).card = (C.val \ D.val).card := by
  have invariant (σ : Perm X) :
      ((σ • C).val \ (σ • D).val).card = (C.val \ D.val).card := by
    rw [coe_smul, coe_smul, ← Finset.smul_finset_sdiff, Finset.card_smul_finset]
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ • C, σ • D) = (A, B) from hσ)
    exact invariant σ
  intro h
  have : IsPretransitive (Perm X) (powersetCard X k) := isPretransitive
  obtain ⟨σ, hσ⟩ := exists_smul_eq (Perm X) D B
  let S := σ • C
  have hd : (S.val \ B.val).card = (A.val \ B.val).card := by
    rw [h, ← hσ]
    exact invariant σ
  have hi : (S.val ∩ B.val).card = (A.val ∩ B.val).card := by
    have hS := Finset.card_sdiff_add_card_inter S.val B.val
    have hA := Finset.card_sdiff_add_card_inter A.val B.val
    rw [hd, card_eq] at hS
    rw [card_eq] at hA
    exact Nat.add_left_cancel (hS.trans hA.symm)
  have moveWithin (p : X → Prop) [DecidablePred p]
      (hp : (S.val.filter p).card = (A.val.filter p).card) :
      ∃ τ : Perm (Subtype p), ∀ x : Subtype p, x.val ∈ S.val → (τ x).val ∈ A.val := by
    obtain ⟨τ, hτ⟩ := Perm.exists_map_finset_eq (S.val.subtype p) (A.val.subtype p)
      (by rw [Finset.card_subtype, Finset.card_subtype, hp])
    refine ⟨τ, fun x hx => ?_⟩
    have hm := Finset.mem_map_of_mem τ.toEmbedding
      (show x ∈ S.val.subtype p from Finset.mem_subtype.mpr hx)
    rw [hτ] at hm
    exact Finset.mem_subtype.mp hm
  obtain ⟨u, hu⟩ := moveWithin (· ∈ B.val) (by simpa only [Finset.filter_mem_eq_inter] using hi)
  obtain ⟨v, hv⟩ := moveWithin (· ∉ B.val) (by simpa only [Finset.filter_notMem_eq_sdiff] using hd)
  refine ⟨u.subtypeCongr v * σ, Prod.ext ?_ ?_⟩
  · change (u.subtypeCongr v * σ) • C = A
    rw [mul_smul, eq_iff_subset, coe_smul]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hx
    rw [Perm.smul_def]
    by_cases hB : y ∈ B.val
    · rw [Perm.subtypeCongr.left_apply _ _ hB]
      exact hu ⟨y, hB⟩ hy
    · rw [Perm.subtypeCongr.right_apply _ _ hB]
      exact hv ⟨y, hB⟩ hy
  · change (u.subtypeCongr v * σ) • D = B
    rw [mul_smul, hσ, eq_iff_subset, coe_smul]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hx
    rw [Perm.smul_def, Perm.subtypeCongr.left_apply _ _ hy]
    exact (u ⟨y, hy⟩).property

variable [Finite X]

private theorem sdiff_range_iff (A : powersetCard X k) (d : ℕ) :
    (∃ B : powersetCard X k, (A.val \ B.val).card = d) ↔ d ≤ min k (Nat.card X - k) := by
  let _ := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨B, rfl⟩
    have h₁ := Finset.card_sdiff_add_card_inter A.val B.val
    have h₂ := Finset.card_sdiff_add_card A.val B.val
    have h₃ := Finset.card_le_univ (A.val ∪ B.val)
    rw [card_eq] at h₁ h₂
    omega
  · intro hd
    obtain ⟨hd₁, hd₂⟩ := le_min_iff.mp hd
    obtain ⟨U, hU, hu⟩ := Finset.exists_subset_card_eq (s := A.val) (n := k - d)
      (by rw [card_eq]; exact Nat.sub_le _ _)
    obtain ⟨V, hV, hv⟩ := Finset.exists_subset_card_eq (s := A.valᶜ) (n := d)
      (by rwa [Finset.card_compl, card_eq])
    have hAV : Disjoint A.val V := Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.mem_compl.mp (hV hy) hx
    have hUV : (U ∪ V).card = k := by
      rw [Finset.card_union_of_disjoint (hAV.mono_left hU), hu, hv, Nat.sub_add_cancel hd₁]
    refine ⟨⟨U ∪ V, hUV⟩, ?_⟩
    change (A.val \ (U ∪ V)).card = d
    rw [Finset.sdiff_union_distrib, Finset.sdiff_eq_self_of_disjoint hAV,
      Finset.inter_eq_left.mpr Finset.sdiff_subset, Finset.card_sdiff_of_subset hU,
      card_eq, hu, Nat.sub_sub_self hd₁]

/-- **Rank of the symmetric group on $k$-subsets.** Let $X$ be a finite set of size $n$ with
decidable equality and let $0 \le k \le n$ be an integer. The symmetric group of $X$ acts
diagonally on ordered pairs $(A,B)$ of $k$-subsets, including pairs with $A=B$.
Two pairs lie in the same orbit exactly when they have the same value of $|A\setminus B|$.
For each fixed $A$, the possible values are all integers from $0$ to $\min(k,n-k)$ inclusive.
The rank, the number of these orbits, is $\min(k,n-k)+1$.

Source: Dixon and Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
Springer, 1996, ISBN 978-0-387-94599-6. -/
public theorem subsetPairRank (hk : k ≤ Nat.card X) :
    (∀ A B C D : powersetCard X k, orbitRel (Perm X) _ (A, B) (C, D) ↔
      (A.val \ B.val).card = (C.val \ D.val).card) ∧
    (∀ (A : powersetCard X k) (d : ℕ), (∃ B : powersetCard X k, (A.val \ B.val).card = d) ↔
      d ≤ min k (Nat.card X - k)) ∧
    Nat.card (Quotient (orbitRel (Perm X) (powersetCard X k × powersetCard X k))) =
      min k (Nat.card X - k) + 1 := by
  refine ⟨orbitRel_pair_iff, sdiff_range_iff, ?_⟩
  let f : powersetCard X k × powersetCard X k → Fin (min k (Nat.card X - k) + 1) :=
    fun p => ⟨(p.1.val \ p.2.val).card,
      Nat.lt_succ_of_le ((sdiff_range_iff p.1 _).mp ⟨p.2, rfl⟩)⟩
  have hker : orbitRel (Perm X) _ = Setoid.ker f := by
    apply Setoid.ext
    intro p q
    rw [Setoid.ker_def, Fin.ext_iff]
    exact orbitRel_pair_iff p.1 p.2 q.1 q.2
  have hsurj : Function.Surjective f := by
    let _ := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card] at hk
    obtain ⟨A⟩ := nonempty_iff.mpr hk
    intro d
    obtain ⟨B, hB⟩ := (sdiff_range_iff A d.val).mpr (Nat.le_of_lt_succ d.isLt)
    exact ⟨(A, B), Fin.ext hB⟩
  rw [hker, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hsurj), Nat.card_fin]

end Set.powersetCard
