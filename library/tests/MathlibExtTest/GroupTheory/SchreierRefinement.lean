/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SchreierRefinement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-! # Schreier refinement tests -/

namespace MathlibExtTest.GroupTheory.SchreierRefinement

open WantedExt.GroupTheory.SchreierRefinementWanted

-- Series of `G` in the encoding of `schreier_refinement`: subnormal series, which are normal
-- series when `normal = true`.
private abbrev Series (G : Type*) [Group G] (normal : Bool) :=
  {S : RelSeries ({p | p.2 ≤ p.1 ∧ (p.2.subgroupOf p.1).Normal} : SetRel (Subgroup G) (Subgroup G))
    // S.head = ⊤ ∧ S.last = ⊥ ∧ (normal = true → ∀ i : Fin (S.length + 1), (S i).Normal)}

-- Factor `i` of a series.
private abbrev factor {G : Type*} [Group G] {normal : Bool} (S : Series G normal)
    (i : Fin S.val.length) : Type _ :=
  S.val i.castSucc ⧸ (S.val i.succ).subgroupOf (S.val i.castSucc)

-- The positions of the nontrivial factors of a series.
private abbrev NontrivialFactors {G : Type*} [Group G] {normal : Bool} (S : Series G normal) :
    Type _ :=
  {i : Fin S.val.length // Nontrivial (factor S i)}

-- Through the factor bijection, the refinements have equally many nontrivial factors, and
-- matched factors have the same order.
private theorem card_eq {G : Type*} [Group G] {normal : Bool} (S T : Series G normal) :
    ∃ S' T' : Series G normal, (∀ i, ∃ j, S'.val j = S.val i) ∧ (∀ i, ∃ j, T'.val j = T.val i) ∧
      Nat.card (NontrivialFactors S') = Nat.card (NontrivialFactors T') ∧
      ∃ e : NontrivialFactors S' ≃ NontrivialFactors T',
        ∀ i, Nat.card (factor S' i.val) = Nat.card (factor T' (e i).val) := by
  obtain ⟨S', T', hS, hT, e, he⟩ := schreier_refinement G normal S T
  refine ⟨S', T', hS, hT, Nat.card_congr e, e, fun i ↦ ?_⟩
  have : ((S'.val i.val.succ).subgroupOf (S'.val i.val.castSucc)).Normal := (S'.val.step i.val).2
  have : ((T'.val (e i).val.succ).subgroupOf (T'.val (e i).val.castSucc)).Normal :=
    (T'.val.step (e i).val).2
  exact (he i).elim fun f ↦ Nat.card_congr f.toEquiv

-- The series `G ⊇ H ⊇ 1` of a commutative group; it is a normal series.
private def chain {G : Type*} [CommGroup G] (normal : Bool) (H : Subgroup G) : Series G normal :=
  ⟨⟨2, ![⊤, H, ⊥], fun i ↦ by
    fin_cases i
    · change H ≤ ⊤ ∧ (H.subgroupOf ⊤).Normal
      exact ⟨le_top, inferInstance⟩
    · change ⊥ ≤ H ∧ ((⊥ : Subgroup G).subgroupOf H).Normal
      exact ⟨bot_le, inferInstance⟩⟩, rfl, rfl, fun _ _ ↦ inferInstance⟩

-- The subgroups of orders `3` and `2` of the cyclic group of order `6`.
private abbrev C₃ : Subgroup (Multiplicative (ZMod 6)) := Subgroup.zpowers (Multiplicative.ofAdd 2)
private abbrev C₂ : Subgroup (Multiplicative (ZMod 6)) := Subgroup.zpowers (Multiplicative.ofAdd 3)

-- In the cyclic group of order `6`, the two different series `G ⊇ C₃ ⊇ 1` and `G ⊇ C₂ ⊇ 1`
-- have refinements through `C₃` and `C₂` with equally many nontrivial factors, matched
-- factors having equal orders.
example : ∃ S' T' : Series (Multiplicative (ZMod 6)) false,
    (∃ j, S'.val j = C₃) ∧ (∃ j, T'.val j = C₂) ∧
      Nat.card (NontrivialFactors S') = Nat.card (NontrivialFactors T') ∧
      ∃ e : NontrivialFactors S' ≃ NontrivialFactors T',
        ∀ i, Nat.card (factor S' i.val) = Nat.card (factor T' (e i).val) := by
  obtain ⟨S', T', hS, hT, hcard, e, he⟩ := card_eq (chain false C₃) (chain false C₂)
  exact ⟨S', T', hS 1, hT 1, hcard, e, he⟩

-- The normal-series version on the same two series: the refinements are normal series.
example : ∃ S' T' : Series (Multiplicative (ZMod 6)) true,
    (∀ j, (S'.val j).Normal) ∧ (∀ j, (T'.val j).Normal) ∧
      (∃ j, S'.val j = C₃) ∧ (∃ j, T'.val j = C₂) ∧
      Nat.card (NontrivialFactors S') = Nat.card (NontrivialFactors T') := by
  obtain ⟨S', T', hS, hT, hcard, -⟩ := card_eq (chain true C₃) (chain true C₂)
  exact ⟨S', T', S'.2.2.2 rfl, T'.2.2.2 rfl, hS 1, hT 1, hcard⟩

end MathlibExtTest.GroupTheory.SchreierRefinement
