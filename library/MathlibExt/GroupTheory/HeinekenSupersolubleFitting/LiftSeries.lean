/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SupersolubleCyclicSeries
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lifting a cyclic normal series across a cyclic normal kernel
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup
/-- A normal subgroup series with cyclic factors in the ambient group. -/
abbrev Series :=
  MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted.IsSupersoluble

/-- A normal cyclic series in a quotient lifts across a cyclic normal kernel. -/
theorem lift_series {G : Type} [Group G] (K : Subgroup G) [K.Normal] [IsCyclic K]
    (hs : Series (G ⧸ K)) : Series G := by
  obtain ⟨n, s, h₀, hₙ, step⟩ := hs
  let f := QuotientGroup.mk' K
  have hf := QuotientGroup.mk'_surjective K
  let t : ℕ → Subgroup G := fun i => match i with
    | 0 => ⊥
    | j + 1 => (s j).comap f
  refine ⟨n + 1, t, rfl, by change (s n).comap f = ⊤; rw [hₙ, comap_top], ?_⟩
  intro i hi
  cases i with
  | zero =>
    change ⊥ ≤ (s 0).comap f ∧ (⊥ : Subgroup G).Normal ∧
      ∃ x ∈ (s 0).comap f, (s 0).comap f = closure {x} ⊔ ⊥
    rw [h₀, MonoidHom.comap_bot, QuotientGroup.ker_mk']
    obtain ⟨g, hg⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := K)).mp inferInstance
    refine ⟨bot_le, inferInstance, g, g.property, ?_⟩
    have hm := congrArg (Subgroup.map K.subtype) hg
    rw [sup_bot_eq]
    rwa [MonoidHom.map_zpowers, Subgroup.map_top, range_subtype, zpowers_eq_closure, eq_comm] at hm
  | succ j =>
    obtain ⟨hle, hn, x, hx, he⟩ := step j (by omega)
    obtain ⟨y, hy⟩ := hf x
    refine ⟨comap_mono hle, hn.comap f, y, ?_, ?_⟩
    · change f y ∈ s (j + 1); rwa [show f y = x from hy]
    · change (s (j + 1)).comap f = closure {y} ⊔ (s j).comap f
      apply map_injective_of_ker_le f ((s _).ker_le_comap f)
        (((s _).ker_le_comap f).trans le_sup_right)
      rw [map_comap_eq_self_of_surjective hf, Subgroup.map_sup, f.map_closure, Set.image_singleton,
        map_comap_eq_self_of_surjective hf, show f y = x from hy, he]

end HeinekenWitness.Key
