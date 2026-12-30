/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace

/-!
# Covering a Noetherian space of finite Krull dimension by few open sets

Let `Y` be a Noetherian space of Krull dimension at most `n`, and consider a family of open sets
such that every finite set of points lies in a member of the family. Then `n + 1` members of the
family cover `Y`. If `Y` is irreducible and `U` is a nonempty open set, then `n` members cover the
complement of `U`; here only finite subsets of the complement need to lie in members of the family.
For an irreducible variety of dimension `n` whose finite subsets lie in affine open sets, this gives
a cover by `n + 1` affine open sets, one of which may be any prescribed nonempty affine open set.

## Main results

* `exists_fin_iSup_eq_top_of_topologicalKrullDim_le`: `n + 1` members cover `Y`.
* `exists_fin_sup_iSup_eq_top_of_topologicalKrullDim_le`: `n` members cover the complement of a
  nonempty open set of an irreducible `Y`.
-/

public section

open TopologicalSpace
open scoped ENat

variable {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y] {A : Type*} {n : ℕ}

-- Induction on `m`. The closed set `Z` is a finite union of irreducible closed sets. After removing
-- a member of the family that meets each of them, every irreducible closed set that is left is
-- strictly contained in one of them, so its coheight is larger than that of an irreducible closed
-- subset of `Z`.
private theorem exists_fin_cover_of_isClosed (hd : topologicalKrullDim Y ≤ n) (D : A → Opens Y)
    {Z : Set Y} (hZ : IsClosed Z) (h : ∀ S : Set Y, S.Finite → S ⊆ Z → ∃ a, S ⊆ D a) (m : ℕ)
    (hm : ∀ C : IrreducibleCloseds Y, (C : Set Y) ⊆ Z → (n : ℕ∞) + 1 ≤ Order.coheight C + m) :
    ∃ a : Fin m → A, ∀ x ∈ Z, ∃ i, x ∈ D (a i) := by
  induction m generalizing Z with
  | zero =>
    refine ⟨Fin.elim0, fun x hx ↦ ?_⟩
    let C : IrreducibleCloseds Y := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hC : Order.coheight C ≤ n := by exact_mod_cast (Order.coheight_le_krullDim C).trans hd
    have h1 : (n : ℕ∞) + 1 ≤ n := by
      simpa using (hm C (closure_minimal (Set.singleton_subset_iff.mpr hx) hZ)).trans
        (add_le_add_left hC _)
    exact (not_le.mpr (show (n : ℕ∞) < n + 1 by exact_mod_cast Nat.lt_succ_self n) h1).elim
  | succ m ih =>
    obtain ⟨S, hS, hSc, hSi, hSZ⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
    have := hS.to_subtype
    choose p hp using fun T : S ↦ (hSi T T.property).nonempty
    obtain ⟨a, ha⟩ := h (Set.range p) (Set.finite_range p) (by
      rintro _ ⟨T, rfl⟩
      exact hSZ ▸ Set.mem_sUnion_of_mem (hp T) T.property)
    have h' (C : IrreducibleCloseds Y) (hC : (C : Set Y) ⊆ Z \ D a) :
        (n : ℕ∞) + 1 ≤ Order.coheight C + m := by
      obtain ⟨T, hT, hCT⟩ := isIrreducible_iff_sUnion_isClosed.mp C.isIrreducible hS.toFinset
        (fun T hT ↦ hSc T (hS.mem_toFinset.mp hT))
        (by rw [hS.coe_toFinset, ← hSZ]; exact hC.trans Set.sdiff_subset)
      rw [hS.mem_toFinset] at hT
      let K : IrreducibleCloseds Y := ⟨T, hSi T hT, hSc T hT⟩
      have hlt : C < K := lt_of_le_of_ne hCT fun he ↦
        (hC (show p ⟨T, hT⟩ ∈ (C : Set Y) from he ▸ hp ⟨T, hT⟩)).2 (ha ⟨⟨T, hT⟩, rfl⟩)
      refine (hm K (hSZ ▸ Set.subset_sUnion_of_mem hT)).trans ?_
      rw [Nat.cast_succ, add_comm (m : ℕ∞), ← add_assoc]
      exact add_le_add_left (Order.coheight_add_one_le hlt) _
    obtain ⟨b, hb⟩ := ih (hZ.sdiff (D a).isOpen)
      (fun S hs hs' ↦ h S hs (hs'.trans Set.sdiff_subset)) h'
    refine ⟨Fin.cons a b, fun x hx ↦ ?_⟩
    by_cases hxa : x ∈ D a
    · exact ⟨0, hxa⟩
    obtain ⟨i, hi⟩ := hb x ⟨hx, hxa⟩
    exact ⟨i.succ, hi⟩

/-- **Covering by `dim Y + 1` open sets.** Let `Y` be a Noetherian space of Krull dimension at most
`n`, and let `D` be a family of open sets such that every finite subset of `Y` lies in a member of
the family. Then `n + 1` members of the family cover `Y`. -/
theorem exists_fin_iSup_eq_top_of_topologicalKrullDim_le (hd : topologicalKrullDim Y ≤ n)
    (D : A → Opens Y) (h : ∀ S : Set Y, S.Finite → ∃ a, S ⊆ D a) :
    ∃ a : Fin (n + 1) → A, ⨆ i, D (a i) = ⊤ := by
  obtain ⟨a, ha⟩ := exists_fin_cover_of_isClosed hd D isClosed_univ (fun S hs _ ↦ h S hs) (n + 1)
    (fun C _ ↦ by push_cast; exact le_add_self)
  exact ⟨a, eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr (ha x (Set.mem_univ x))⟩

/-- **Covering the complement of an open set by `dim Y` open sets.** Let `Y` be an irreducible
Noetherian space of Krull dimension at most `n`, let `U` be a nonempty open subset, and let `D` be a
family of open sets such that every finite subset of the complement of `U` lies in a member of the
family. Then `U` together with `n` members of the family covers `Y`. -/
theorem exists_fin_sup_iSup_eq_top_of_topologicalKrullDim_le [IrreducibleSpace Y]
    (hd : topologicalKrullDim Y ≤ n) (U : Opens Y) (hU : (U : Set Y).Nonempty) (D : A → Opens Y)
    (h : ∀ S : Set Y, S.Finite → S ⊆ (U : Set Y)ᶜ → ∃ a, S ⊆ D a) :
    ∃ a : Fin n → A, U ⊔ ⨆ i, D (a i) = ⊤ := by
  let K : IrreducibleCloseds Y := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
  obtain ⟨a, ha⟩ := exists_fin_cover_of_isClosed hd D U.isOpen.isClosed_compl h n fun C hC ↦ by
    have hlt : C < K := lt_of_le_of_ne (Set.subset_univ _) fun he ↦
      hC (show hU.choose ∈ (C : Set Y) from he ▸ Set.mem_univ _) hU.choose_spec
    rw [add_comm (Order.coheight C)]
    exact add_le_add_right (le_add_self.trans (Order.coheight_add_one_le hlt)) _
  refine ⟨a, eq_top_iff.mpr fun x _ ↦ ?_⟩
  by_cases hx : x ∈ U
  · exact Opens.mem_sup.mpr (.inl hx)
  · exact Opens.mem_sup.mpr (.inr (Opens.mem_iSup.mpr (ha x hx)))
