/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FixingTaxonTraceability
import Mathlib.Data.Fin.VecNotation

/-! # Tests for fixing taxon traceability

* Five taxa, the four quadruples through the taxon `4` (`through4`): `{0, 1, 2, 3}` is a cross
  quadruple and `4` is a fixing taxon of it; every quadruple containing `4` is covered; the
  collection is fixing taxon traceable (`isFixingTaxonTraceable_of_forall_mem`) and
  phylogenetically decisive, once through `isDecisive_of_isFixingTaxonTraceable` and once through
  `TaxonCoverageDecisiveness.isDecisive_of_forall_subset`; it covers exactly four quadruples; it
  meets the hypothesis of `isFixingTaxonTraceable_and_isDecisive_of_choose_le`; and
  `choose_le_of_isFixingTaxonTraceable` gives $\binom{4}{3} \le 4$, where $\binom{4}{3} = 4$.
* Five taxa, three of those quadruples (`three`): not fixing taxon traceable, through
  `choose_le_of_isFixingTaxonTraceable`.
* Six taxa, ten quadruples (`ten`): `{1, 3, 4, 5}` is a cross quadruple; neither `{1, 3, 4, 5}`
  nor `{0, 1, 3, 4}` admits a fixing taxon; `{0, 1, 2, 4}`, `{0, 1, 3, 4}` is a fixing taxon chain;
  the collection is fixing taxon traceable; it is phylogenetically decisive.
* Boundary cases: with no sets, the collection on three taxa is fixing taxon traceable and is
  phylogenetically decisive, and the collection on four taxa is not fixing taxon traceable; with
  $c = 0$, the three quadruples above form a fixing taxon $0$-traceable collection.
-/

namespace DomainsTest.Biology.Phylogenetics.FixingTaxonTraceability

open Finset
open Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
open Domains.Biology.Phylogenetics.FixingTaxonTraceability

/-! ### Five taxa -/

-- The quadruples through the taxon `4` on five taxa.
private def through4 : Fin 4 → Finset (Fin 5) :=
  ![{0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}]

example : IsCrossTuple through4 4 {0, 1, 2, 3} := by
  unfold IsCrossTuple through4
  decide

example : IsFixingTaxon through4 {0, 1, 2, 3} 4 := by
  unfold IsFixingTaxon through4
  decide

-- Every quadruple through `4` is one of the four.
private theorem through4_covers :
    ∀ D : Finset (Fin 5), D.card = 4 → 4 ∈ D → ∃ j, D ⊆ through4 j := by
  decide

private theorem through4_traceable : IsFixingTaxonTraceable through4 4 :=
  isFixingTaxonTraceable_of_forall_mem 4 through4_covers

example : IsDecisive through4 :=
  isDecisive_of_isFixingTaxonTraceable through4_traceable

example : IsDecisive through4 :=
  isDecisive_of_forall_subset (by simp) 4 through4_covers

private theorem card_coveredTuples_through4 : (coveredTuples through4 4).card = 4 := by
  unfold coveredTuples through4
  decide

example : IsFixingTaxonTraceable through4 4 ∧ IsDecisive through4 :=
  isFixingTaxonTraceable_and_isDecisive_of_choose_le (by rw [card_coveredTuples_through4]; simp)

example : (Fintype.card (Fin 5) - 1).choose (4 - 1) ≤ 4 :=
  choose_le_of_isFixingTaxonTraceable (by norm_num) (by simp)
    (by unfold through4; decide) through4_traceable

example : (Fintype.card (Fin 5) - 1).choose (4 - 1) = 4 := by simp

-- Three of the quadruples through `4`.
private def three : Fin 3 → Finset (Fin 5) := ![{0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}]

example : ¬ IsFixingTaxonTraceable three 4 := fun h => by
  have := choose_le_of_isFixingTaxonTraceable (by norm_num) (by simp) (by unfold three; decide) h
  simp at this

/-! ### Six taxa: a chain of two -/

-- The definitions are decidable for `decide`.
private instance instDecidableIsCrossTuple {X : Type} [DecidableEq X] {k : ℕ}
    (Y : Fin k → Finset X) (c : ℕ) (C : Finset X) : Decidable (IsCrossTuple Y c C) := by
  unfold IsCrossTuple
  infer_instance

private instance instDecidableIsFixingTaxon {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (Y : Fin k → Finset X) (C : Finset X) (x : X) : Decidable (IsFixingTaxon Y C x) := by
  unfold IsFixingTaxon
  infer_instance

private instance instDecidableIsFixingTaxonChain {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (Y : Fin k → Finset X) (c : ℕ) (L : List (Finset X)) :
    Decidable (IsFixingTaxonChain Y c L) := by
  unfold IsFixingTaxonChain
  infer_instance

-- Ten quadruples on six taxa.
private def ten : Fin 10 → Finset (Fin 6) :=
  ![{0, 1, 2, 3}, {0, 1, 2, 5}, {0, 1, 3, 5}, {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 4, 5},
    {0, 3, 4, 5}, {1, 2, 3, 4}, {1, 2, 4, 5}, {2, 3, 4, 5}]

example : IsCrossTuple ten 4 {1, 3, 4, 5} := by decide

example : ¬ ∃ x, IsFixingTaxon ten {1, 3, 4, 5} x := by decide

example : ¬ ∃ x, IsFixingTaxon ten {0, 1, 3, 4} x := by decide

example : IsFixingTaxonChain ten 4 [{0, 1, 2, 4}, {0, 1, 3, 4}] := by decide

-- Traceability when every traded set is covered, has a fixing taxon, or ends a chain of two.
private theorem isFixingTaxonTraceable_of_chain_two {k : ℕ} {Y : Fin k → Finset (Fin 6)}
    (h : ∀ C : Finset (Fin 6), IsCrossTuple Y 4 C → ∃ x ∉ C, ∀ y ∈ C,
      (∃ j, insert x (C.erase y) ⊆ Y j) ∨ (∃ z, IsFixingTaxon Y (insert x (C.erase y)) z) ∨
        ∃ D ∈ univ.powersetCard 4, IsFixingTaxonChain Y 4 [D, insert x (C.erase y)]) :
    IsFixingTaxonTraceable Y 4 := by
  intro C hC
  obtain ⟨x, hx, hxy⟩ := h C hC
  refine ⟨hC, x, hx, fun y hy => ?_⟩
  rcases hxy y hy with ⟨j, hj⟩ | hz | ⟨D, -, hD⟩
  · exact Or.inl fun hcr => hcr.2 j hj
  · exact Or.inr (Or.inl hz)
  · obtain ⟨hcard, z, hcross, -⟩ := hD 1 (by simp)
    refine Or.inr (Or.inr ⟨⟨hcard, fun j hj => hcross (Fin.castAdd 1 j) ?_⟩,
      [D, insert x (C.erase y)], le_rfl, hD, rfl⟩)
    rw [Fin.append_left]
    exact hj

private theorem ten_traceable : IsFixingTaxonTraceable ten 4 :=
  isFixingTaxonTraceable_of_chain_two (by decide)

example : IsDecisive ten :=
  isDecisive_of_isFixingTaxonTraceable ten_traceable

/-! ### Boundary cases -/

-- No sets on three taxa.
private def none3 : Fin 0 → Finset (Fin 3) := Fin.elim0

example : IsFixingTaxonTraceable none3 4 := fun C hC => by
  have := C.card_le_univ
  simp [hC.1] at this

example : IsDecisive none3 :=
  isDecisive_of_isFixingTaxonTraceable fun C hC => by
    have := C.card_le_univ
    simp [hC.1] at this

-- No sets on four taxa.
private def none4 : Fin 0 → Finset (Fin 4) := Fin.elim0

example : ¬ IsFixingTaxonTraceable none4 4 := fun h => by
  obtain ⟨-, x, hx, -⟩ := h univ ⟨by simp, fun j => j.elim0⟩
  exact hx (mem_univ x)

example : IsFixingTaxonTraceable three 0 :=
  isFixingTaxonTraceable_of_forall_mem 0 fun D hD h0 => by
    rw [card_eq_zero] at hD
    simp [hD] at h0

end DomainsTest.Biology.Phylogenetics.FixingTaxonTraceability
