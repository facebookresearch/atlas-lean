/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.InfinitarySpecies
import Mathlib.Order.Interval.Finset.Nat

/-!
# Tests for infinitary species in genealogical graphs

* On the line $0 \to 1 \to 2 \to \cdots$, where each individual has exactly one child, the set of
  all individuals is an inspecies.
* On the line in which each individual $a_n$ also has a childless second child $b_n$, the line
  $\{a_0, a_1, \dots\}$ is an inspecies; for the property of lying on the line, only finitely many
  members of the line fail it (the first alternative of the trichotomy), and every member of the
  line has a descendant on the line and a descendant off it.
-/

namespace DomainsTest.Biology.Phylogenetics.InfinitarySpecies

open Domains.Biology.Phylogenetics.InfinitarySpecies Relation

/-- The line: the parent of $n + 1$ is $n$. -/
def lineParent (u v : ℕ) : Prop := v = u + 1

/-- An ancestrally closed set of individuals of the line that contains $m$ contains every
$k \le m$. -/
theorem mem_of_mem_line {D : Set ℕ} (hD : AncestrallyClosed lineParent D) {m : ℕ} (hm : m ∈ D) :
    ∀ k ≤ m, k ∈ D := by
  induction m with
  | zero =>
    intro k hk
    rwa [Nat.le_zero.mp hk]
  | succ m ih =>
    intro k hk
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · exact ih (ancestrallyClosed_iff.mp hD (show lineParent m (m + 1) from rfl) hm) k (by omega)
    · rwa [show k = m + 1 by omega]

/-- The set of all individuals of the line is an inspecies. -/
theorem isInspecies_univ_line : IsInspecies lineParent Set.univ := by
  refine isInspecies_iff.mpr ⟨isInfinitaryGenus_iff.mpr ⟨Set.infinite_univ,
    ancestrallyClosed_iff.mpr fun _ _ _ _ => Set.mem_univ _⟩, fun D hD _ => ?_⟩
  obtain ⟨hDinf, hDcl⟩ := isInfinitaryGenus_iff.mp hD
  refine Set.eq_univ_of_forall fun k => ?_
  obtain ⟨m, hmD, hkm⟩ := hDinf.exists_gt k
  exact mem_of_mem_line hDcl hmD k hkm.le

/-- The line with a childless second child: $a_n$ is a parent of $a_{n+1}$ and of $b_n$. -/
def leafParent : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop
  | .inl n, .inl m => m = n + 1
  | .inl n, .inr m => m = n
  | .inr _, _ => False

/-- The line $\{a_0, a_1, \dots\}$. -/
def line : Set (ℕ ⊕ ℕ) := Set.range Sum.inl

/-- An ancestrally closed set that contains $a_m$ contains every $a_k$ with $k \le m$. -/
theorem inl_mem_of_mem {D : Set (ℕ ⊕ ℕ)} (hD : AncestrallyClosed leafParent D) {m : ℕ}
    (hm : Sum.inl m ∈ D) : ∀ k ≤ m, Sum.inl k ∈ D := by
  induction m with
  | zero =>
    intro k hk
    rwa [Nat.le_zero.mp hk]
  | succ m ih =>
    intro k hk
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · exact ih (ancestrallyClosed_iff.mp hD (u := Sum.inl m) (v := Sum.inl (m + 1)) rfl hm) k
        (by omega)
    · rwa [show k = m + 1 by omega]

/-- The line is an inspecies. -/
theorem isInspecies_line : IsInspecies leafParent line := by
  refine isInspecies_iff.mpr ⟨isInfinitaryGenus_iff.mpr
    ⟨Set.infinite_range_of_injective Sum.inl_injective, ancestrallyClosed_iff.mpr ?_⟩,
    fun D hD hDl => ?_⟩
  · rintro (u | u) v huv ⟨n, rfl⟩
    · exact ⟨u, rfl⟩
    · exact huv.elim
  · obtain ⟨hDinf, hDcl⟩ := isInfinitaryGenus_iff.mp hD
    refine Set.Subset.antisymm hDl ?_
    rintro _ ⟨k, rfl⟩
    have hinf : (Sum.inl ⁻¹' D : Set ℕ).Infinite := by
      intro hfin
      refine hDinf ((hfin.image Sum.inl).subset fun x hx => ?_)
      obtain ⟨n, rfl⟩ := hDl hx
      exact ⟨n, hx, rfl⟩
    obtain ⟨m, hmD, hkm⟩ := hinf.exists_gt k
    exact inl_mem_of_mem hDcl hmD k hkm.le

/-- Only finitely many members of the line lie off it: the first alternative of the trichotomy
holds for the property of lying on the line. -/
example : {w ∈ line | w ∉ line}.Finite := by
  simp

/-- Every member of the line has a descendant on the line and a descendant off it. -/
example : ∀ v ∈ line, (∃ w, TransGen leafParent v w ∧ w ∈ line) ∧
    ∃ w, TransGen leafParent v w ∧ w ∉ line := by
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨Sum.inl (n + 1), TransGen.single rfl, n + 1, rfl⟩,
    ⟨Sum.inr n, TransGen.single rfl, ?_⟩⟩
  rintro ⟨m, hm⟩
  exact Sum.inl_ne_inr hm

end DomainsTest.Biology.Phylogenetics.InfinitarySpecies
