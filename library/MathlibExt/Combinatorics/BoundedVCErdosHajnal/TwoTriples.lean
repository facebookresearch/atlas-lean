/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.SeparatedTraces
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Embedding two transitive triples

A shattered set of 200 backedge vertices suffices to embed two transitive triples with any
prescribed orientations between them. Each of the 24 possible orders of an injective triple
on four witnesses gets a separate group of four vertices; the orientations between groups do
not matter.
-/

namespace MathlibExt.Combinatorics.TournamentBackedge

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted

private theorem chain_of_four {n : ℕ} {T : Fin n → Fin n → Prop} (ht : IsTournament T)
    (v : Fin 4 ↪ Fin n) : ∃ t : Fin 3 ↪ Fin 4, ∀ i j, i < j → T (v (t i)) (v (t j)) := by
  let R (a b : Fin 4) := T (v a) (v b)
  have conn {a b : Fin 4} (hab : a ≠ b) : R a b ∨ R b a := by
    by_cases h : R b a
    · exact Or.inr h
    · exact Or.inl ((ht.2 _ _ (v.injective.ne hab)).mpr h)
  have fork (i j k : Fin 4) (hjk : j ≠ k)
      (h : (R i j ∧ R i k) ∨ (R j i ∧ R k i)) : ∃ a b c, R a b ∧ R a c ∧ R b c := by
    rcases conn hjk with e | e <;> rcases h with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨i, j, k, p, q, e⟩
    · exact ⟨j, k, i, e, p, q⟩
    · exact ⟨i, k, j, q, p, e⟩
    · exact ⟨k, j, i, e, q, p⟩
  have h : ∃ a b c, R a b ∧ R a c ∧ R b c := by
    have h₁ := fork 0 1 2 (by decide)
    have h₂ := fork 0 1 3 (by decide)
    have h₃ := fork 0 2 3 (by decide)
    have e₁ := conn (a := 0) (b := 1) (by decide)
    have e₂ := conn (a := 0) (b := 2) (by decide)
    have e₃ := conn (a := 0) (b := 3) (by decide)
    rcases e₁ with a | a <;> rcases e₂ with b | b <;> rcases e₃ with c | c <;>
      first | exact h₁ (.inl ⟨a, b⟩) | exact h₁ (.inr ⟨a, b⟩) |
        exact h₂ (.inl ⟨a, c⟩) | exact h₂ (.inr ⟨a, c⟩) |
        exact h₃ (.inl ⟨b, c⟩) | exact h₃ (.inr ⟨b, c⟩)
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h
  let t := ![a, b, c]
  have order (i j : Fin 3) (hij : i < j) : R (t i) (t j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact hab | exact hac | exact hbc | exact absurd hij (by decide)
  have ne {i j} (hij : i < j) : t i ≠ t j := fun e => ht.1 _ (e ▸ order i j hij)
  exact ⟨⟨t, fun i j e => le_antisymm (le_of_not_gt fun h => ne h e.symm)
    (le_of_not_gt fun h => ne h e)⟩, order⟩

private theorem arcs_iff_lt {n k : ℕ} {T : Fin n → Fin n → Prop} (ht : IsTournament T)
    (v : Fin k ↪ Fin n) (h : ∀ i j, i < j → T (v i) (v j)) {i j : Fin k} :
    T (v i) (v j) ↔ i < j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact iff_of_true (h _ _ hij) hij
  · simp [ht.1]
  · exact iff_of_false (fun e => (ht.2 _ _ (v.injective.ne hji.ne)).mp (h _ _ hji) e) hji.not_gt

private abbrev Triple := Fin 3 ↪ Fin 4

private abbrev Slot := Fin 4 ⊕ (Triple × Fin 4)

/-- If the backedge graph of a tournament shatters at least 200 vertices, the tournament contains
two disjoint transitive triples realizing any prescribed matrix of arcs from the second to the
first. Each triple is listed in its transitive order. -/
public theorem twoTriples_of_shatters {n : ℕ} {T : Fin n → Fin n → Prop} (ht : IsTournament T)
    {s : Finset (Fin n)} (hs : (neighborhoods (graph T)).Shatters s) (hc : 200 ≤ s.card)
    (D : Fin 3 → Fin 3 → Prop) : ∃ z y : Fin 3 ↪ Fin n,
      (∀ i j, T (z i) (z j) ↔ i < j) ∧ (∀ i j, T (y i) (y j) ↔ i < j) ∧
      (∀ i j, y i ≠ z j) ∧ ∀ i j, T (y i) (z j) ↔ D i j := by
  classical
  obtain ⟨X, realize⟩ := externalTraces_of_shatters (m := 100) ht hs hc
  let e : Slot ≃ Fin 100 := Fintype.equivFinOfCardEq (by
    simp only [Slot, Triple, Fintype.card_sum, Fintype.card_prod, Fintype.card_embedding_eq,
      Fintype.card_fin]
    decide)
  let block (t : Triple) : Fin 4 ↪ Fin n := ⟨fun j => X (e (.inr (t, j))), by
    intro i j eq
    simpa using e.injective (X.injective eq)⟩
  choose u hu using fun t => chain_of_four ht (block t)
  let row (a : Fin 4) : Slot → Prop
    | .inl b => a = b
    | .inr (t, j) => ∃ p q, t p = a ∧ u t q = j ∧ D p q
  choose w hw wa using fun a => realize (fun k => row a (e.symm k))
  have key (a : Fin 4) (k : Slot) : T (w a) (X (e k)) ↔ row a k := by
    simpa using wa a (e k)
  let W : Fin 4 ↪ Fin n := ⟨w, fun {i j} eq => by
    have hi := (key i (.inl i)).mpr rfl
    rw [eq] at hi
    exact ((key j (.inl i)).mp hi).symm⟩
  obtain ⟨t, ht'⟩ := chain_of_four ht W
  refine ⟨(u t).trans (block t), t.trans W, fun _ _ => arcs_iff_lt ht _ (hu t),
    fun _ _ => arcs_iff_lt ht _ ht', fun i j => hw (t i) _, fun i j => ?_⟩
  change T (w (t i)) (X (e (.inr (t, u t j)))) ↔ D i j
  rw [key]
  simp [row, t.injective.eq_iff, (u t).injective.eq_iff]

end MathlibExt.Combinatorics.TournamentBackedge
