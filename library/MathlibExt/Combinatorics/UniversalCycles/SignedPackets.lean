/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LinkTerminal
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Disjoint signed packets of edges in two divisible sheets
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem pack {V : Type*} [DecidableEq V] {q p : ℕ} (hq : 0 < q) (hp : p ≤ q)
    (side : V → Bool) (D : Finset V) (div : ∀ z, q ∣ (D.filter (side · = z)).card + p) :
    ∃ P : Finset (Finset V), P.biUnion id = D ∧ (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ R ∈ P, R.Nonempty ∧ R.card ≤ 2 * q ∧ ∃ a ≤ q,
        ∀ z, q ∣ (R.filter (side · = z)).card + a := by
  classical
  by_cases enough : ∃ z, q ≤ (D.filter (side · = z)).card
  · obtain ⟨z,large⟩ := enough
    obtain ⟨T, sub, size⟩ := Finset.exists_subset_card_eq large
    have td := sub.trans (Finset.filter_subset _ _)
    have filterT (w : Bool) : T.filter (side · = w) = if z = w then T else ∅ := by
      split_ifs with eq
      · exact Finset.filter_eq_self.mpr fun e he ↦ (Finset.mem_filter.mp (sub he)).2.trans eq
      · exact Finset.filter_eq_empty_iff.mpr fun e he h ↦
          eq ((Finset.mem_filter.mp (sub he)).2.symm.trans h)
    have remain (w : Bool) : q ∣ ((D \ T).filter (side · = w)).card + p := by
      have eq : (D \ T).filter (side · = w) = D.filter (side · = w) \ T.filter (side · = w) := by
        ext; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      have le := Finset.card_le_card (Finset.filter_subset_filter (side · = w) td)
      rw [eq, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ td)]
      rw [filterT] at le ⊢; split_ifs at le ⊢ with same
      · rw [size] at le ⊢; rw [show (D.filter (side · = w)).card - q + p =
          ((D.filter (side · = w)).card + p) - q by omega]; exact Nat.dvd_sub (div w) (dvd_refl q)
      · simpa using div w
    obtain ⟨P, cov, sep, bounded⟩ := pack hq hp side (D \ T) remain
    have free (R) (hr : R ∈ P) : Disjoint T R := Finset.disjoint_left.mpr fun e et er ↦ by
      have inside : e ∈ D \ T := cov ▸ Finset.mem_biUnion.mpr ⟨R,hr,er⟩
      exact (Finset.mem_sdiff.mp inside).2 et
    refine ⟨insert T P, ?_, ?_, ?_⟩
    · rw [Finset.biUnion_insert, cov]; ext e
      simp only [id_eq, Finset.mem_union,Finset.mem_sdiff]; grind
    · intro R hR S hS ne
      by_cases rt : R = T
      · subst R; exact free _ ((Finset.mem_insert.mp hS).resolve_left ne.symm)
      · have rp := (Finset.mem_insert.mp hR).resolve_left rt
        by_cases st : S = T
        · subst S; exact (free R rp).symm
        · exact sep rp ((Finset.mem_insert.mp hS).resolve_left st) ne
    · intro R hR; rcases Finset.mem_insert.mp hR with rfl | hR
      · refine ⟨Finset.card_pos.mp (size ▸ hq),by omega,0,Nat.zero_le _,fun w ↦ ?_⟩
        rw [filterT]; split_ifs <;> simp [size]
      · exact bounded _ hR
  · have low (z : Bool) : (D.filter (side · = z)).card < q :=
      Nat.lt_of_not_ge fun le ↦ enough ⟨z,le⟩
    by_cases non : D.Nonempty
    · have count := Finset.card_filter_add_card_filter_not (s := D) (fun e ↦ side e = true)
      have eq : (D.filter fun e ↦ ¬side e = true) = D.filter (side · = false) := by
        apply Finset.filter_congr; intro e _; cases side e <;> decide
      rw [eq] at count
      exact ⟨{D},by simp,by simp,fun R hr ↦ Finset.mem_singleton.mp hr ▸
        (show D.Nonempty ∧ _ from ⟨non,by have f := low false; have t := low true; omega,p,hp,div⟩)⟩
    · exact ⟨∅,by simp [Finset.not_nonempty_iff_eq_empty.mp non],by simp,by simp⟩
termination_by D.card
decreasing_by
  rw [Finset.card_sdiff_of_subset td, size]; have le := size ▸ Finset.card_le_card td; omega

/-- **A signed partition of the actual discrepancies of a pair.** Two sheets with sizes
divisible by $q>0$ have a partition of their symmetric difference into nonempty packets
of size at most $2q$. In each packet both directional counts are divisible by $q$ after
adding a single common padding count at most $q$. The sign of an edge is its membership
in the second sheet, not an independently assigned label.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: divisibility; signed discrepancy partition)][glockKuhnLoOsthus2023]. -/
public theorem signed_sheet_packets {V : Type*} [DecidableEq V] {q : ℕ} (hq : 0 < q)
    (H : Bool → Finset V) (div : ∀ z, q ∣ (H z).card) :
    let D := (H false \ H true) ∪ (H true \ H false)
    let side := fun v ↦ decide (v ∈ H true)
    ∃ P : Finset (Finset V), P.biUnion id = D ∧ (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ R ∈ P, R.Nonempty ∧ R.card ≤ 2 * q ∧ ∃ a ≤ q,
        ∀ z, q ∣ (R.filter (side · = z)).card + a := by
  classical
  intro D side
  let K := H false ∩ H true
  let p := K.card % q
  apply pack hq (p := p) (Nat.mod_lt _ hq).le
  intro z
  have eq : D.filter (side · = z) = H z \ H (!z) := by
    ext e; cases z <;> simp [side,D] <;> tauto
  have sub (z : Bool) : K ⊆ H z := by
    cases z
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_right
  have same : H z \ H (!z) = H z \ K := by ext e; cases z <;> simp [K]
  rw [eq, same, Finset.card_sdiff_of_subset (sub z)]
  have rem := Nat.mod_add_div K.card q
  have le := Finset.card_le_card (sub z)
  rw [show (H z).card - K.card + p = (H z).card - q * (K.card / q) by dsimp [p]; omega]
  exact Nat.dvd_sub (div z) (dvd_mul_right ..)

end MathlibExt.Combinatorics.UniversalCycles
