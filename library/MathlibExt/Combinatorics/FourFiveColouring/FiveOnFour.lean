/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ThinPalette
public import MathlibExt.Combinatorics.FourFiveColouring.FourFiveLower
public import MathlibExt.Combinatorics.FourFiveColouring.PaletteLimit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic

/-! Verify the five-colour predicate on each embedded four-set. -/

@[expose] public section

namespace FourFiveColouring

namespace MergedPalette

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TestCoverage ResidualGraph
open OldColouring RequestRows TerminalFresh

private theorem five {A : Type*} [DecidableEq A] (a b c d e f : A) (S : Finset A)
    (hsub : ({a,b} ∪ {c,d} ∪ {e,f} : Finset A) ⊆ S)
    (hAB : Disjoint ({a,b} : Finset A) {c,d}) (hAC : Disjoint ({a,b} : Finset A) {e,f})
    (hBC : Disjoint ({c,d} : Finset A) {e,f})
    (p : ¬ (a = b ∧ c = d)) (q : ¬ (a = b ∧ e = f)) (r : ¬ (c = d ∧ e = f)) : 5 ≤ S.card := by
  have bound := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAC, hBC⟩),
    card_union_of_disjoint hAB] at bound
  by_cases ab : a = b <;> by_cases cd : c = d <;> by_cases ef : e = f <;>
    simp_all
  omega

private theorem d_pair {A : Type*} [DecidableEq A] {a b c d : A} (p : a ≠ c) (q : a ≠ d)
    (r : b ≠ c) (s : b ≠ d) : Disjoint ({a,b} : Finset A) {c,d} := by
  apply disjoint_left.mpr; intro x h h'
  simp only [mem_insert, mem_singleton] at h h'
  rcases h with rfl | rfl <;> tauto

private def altAC : Fin 4 ↪ Fin 4 := ⟨![0,1,3,2], by decide⟩
private def altBC : Fin 4 ↪ Fin 4 := ⟨![0,2,3,1], by decide⟩

/- A conflict-free matching from a common retention pattern, extended by an assignment
satisfying the concrete residual constraints, gives five different colours on every four-set. -/
private theorem four_clique {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (B M : Finset (Label V C)) (hm : Matching (chart V C).support M) (sub : M ⊆ B)
    (free : Free (system B) M) (ρ : V × C → Bool) (keep : ∀ e ∈ M, Kept ρ e)
    {t : ℕ} {x : Finset V → Fin t} (safe : Safe (remain (graphEdges V) M) (colour M) x)
    (w : Fin 4 ↪ V) : 5 ≤ (seen (merge M x) w).card := by
  classical
  let Q := univ.image w
  by_cases thick : ∃ g ∈ M, g.triangle ⊆ Q
  · obtain ⟨g, hg, h⟩ := thick; exact whole hm ρ keep safe w hg h
  push Not at thick
  have inside (a : Fin 4) : w a ∈ Q := mem_image.mpr ⟨a, mem_univ _, rfl⟩
  let f (i j : Fin 4) := merge M x (w i) (w j)
  have sym (i j : Fin 4) : f i j = f j i := symm hm x _ _
  have adj (i j k : Fin 4) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : f i j ≠ f i k :=
    proper hm thick safe (inside i) (inside j) (inside k) (w.injective.ne a) (w.injective.ne b)
      (w.injective.ne c)
  have allow (v : Fin 4 ↪ Fin 4) := no_alternation hm sub free thick safe (v.trans w)
    (fun i => inside (v i))
  have pair {i j : Fin 4} (h : i ≠ j) : f i j ∈ seen (merge M x) w :=
    visible _ w (inside i) (inside j) (w.injective.ne h)
  have included (i j k l : Fin 4) (a : i ≠ j) (b : k ≠ l) :
      {f i j, f k l} ⊆ seen (merge M x) w :=
    insert_subset (pair a) (singleton_subset_iff.mpr (pair b))
  apply five (f 0 1) (f 2 3) (f 0 2) (f 1 3) (f 0 3) (f 1 2) _
  · apply union_subset (union_subset _ _) _ <;> apply included <;> decide
  · apply d_pair
    · exact adj 0 1 2 (by decide) (by decide) (by decide)
    · rw [sym 0 1]; exact adj 1 0 3 (by decide) (by decide) (by decide)
    · rw [sym 0 2]; exact adj 2 3 0 (by decide) (by decide) (by decide)
    · rw [sym 2 3, sym 1 3]; exact adj 3 2 1 (by decide) (by decide) (by decide)
  · apply d_pair
    · exact adj 0 1 3 (by decide) (by decide) (by decide)
    · rw [sym 0 1]; exact adj 1 0 2 (by decide) (by decide) (by decide)
    · rw [sym 2 3, sym 0 3]; exact adj 3 2 0 (by decide) (by decide) (by decide)
    · rw [sym 1 2]; exact adj 2 3 1 (by decide) (by decide) (by decide)
  · apply d_pair
    · exact adj 0 2 3 (by decide) (by decide) (by decide)
    · rw [sym 0 2, sym 1 2]; exact adj 2 0 1 (by decide) (by decide) (by decide)
    · rw [sym 1 3, sym 0 3]; exact adj 3 1 0 (by decide) (by decide) (by decide)
    · exact adj 1 3 2 (by decide) (by decide) (by decide)
  · exact allow (Function.Embedding.refl _)
  · rw [sym 2 3]; exact allow altAC
  · rw [sym 1 3, sym 1 2]; exact allow altBC

/-- **Combining the old and fresh palettes.** Let $M$ be a matching in a marked-triangle catalogue
$B$ with $k$ colours. Suppose it avoids the square conflicts of $B$, every selected label passes a
common retention pattern, and an assignment of $t$ fresh colours on the residual edges satisfies
the adjacency, mixed and all-fresh constraints. Then there is a symmetric $(4,5)$-colouring with
$k+t$ colours.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem feasible {n k t : ℕ} (B M : Finset (Label (Fin n) (Fin k)))
    (hm : Matching (chart (Fin n) (Fin k)).support M) (sub : M ⊆ B) (free : Free (system B) M)
    (ρ : Fin n × Fin k → Bool) (keep : ∀ e ∈ M, Kept ρ e) (x : Finset (Fin n) → Fin t)
    (safe : Safe (remain (graphEdges (Fin n)) M) (colour M) x) :
    ∃ c : Fin n → Fin n → Fin (k + t), (∀ a b, c a b = c b a) ∧ ∀ w : Fin 4 ↪ Fin n,
      5 ≤ ((univ : Finset (Fin 4)).offDiag.image fun p => c (w p.1) (w p.2)).card := by
  let f := merge M x
  refine ⟨fun a b => finSumFinEquiv (f a b), fun a b => congrArg _ (symm hm x a b), ?_⟩
  intro w
  have h := four_clique B M hm sub free ρ keep safe w
  rw [← card_image_of_injective (seen f w) finSumFinEquiv.injective] at h
  simpa only [seen, image_image, Function.comp_def] using h

end MergedPalette

end FourFiveColouring
