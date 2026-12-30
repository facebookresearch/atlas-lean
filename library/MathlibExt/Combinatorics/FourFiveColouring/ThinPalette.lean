/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.MergedPalette
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Without a whole selected triangle inside the four vertices, each owner accounts for at
most one of the six edges. Two opposite repetitions would form a forbidden cycle. -/

@[expose] public section

namespace FourFiveColouring

namespace MergedPalette

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TestCoverage ResidualGraph
open OldColouring RequestRows TerminalFresh

/- Each selected triangle meets the test set in at most two vertices, unless the whole
triangle lies inside it. -/
private theorem thin {V C : Type*} [DecidableEq V] {Q : Finset V} {g : Label V C}
    (out : ¬ g.triangle ⊆ Q) : (g.triangle ∩ Q).card ≤ 2 := by
  have ne : g.triangle ∩ Q ≠ g.triangle := fun eq => out (eq ▸ inter_subset_right)
  have lt := card_lt_card (ssubset_of_subset_of_ne inter_subset_left ne)
  rw [g.three] at lt; omega

private theorem edge_eq {V C : Type*} [DecidableEq V] {Q : Finset V} {g : Label V C}
    (out : ¬ g.triangle ⊆ Q)
    {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (ne : a ≠ b) (ga : a ∈ g.triangle) (gb : b ∈ g.triangle) :
    ({a,b} : Finset V) = g.triangle ∩ Q := eq_of_subset_of_card_le
      (insert_subset (mem_inter.mpr ⟨ga,ha⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨gb,hb⟩)))
      ((thin out).trans_eq (card_pair ne).symm)

/-- **Proper colouring in the absence of complete selected triangles.** Let $M$ be a matching and
let $Q$ contain no whole triangle of $M$. If the fresh colouring is safe on the complement, any
two distinct edges of $Q$ sharing a vertex have different merged colours.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem proper {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    (hm : Matching (chart V C).support M) {Q : Finset V} (out : ∀ g ∈ M, ¬ g.triangle ⊆ Q)
    {t : ℕ} {x : Finset V → Fin t} (safe : Safe (remain (graphEdges V) M) (colour M) x)
    {a b d : V} (ha : a ∈ Q) (hb : b ∈ Q) (hd : d ∈ Q) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    merge M x a b ≠ merge M x a d := by
  intro h
  obtain ⟨g,hg,ag,bg,dg⟩ := wedge hm safe ab ad bd h
  have eq := edge_eq (out g hg) ha hb ab ag bg
  have inc : d ∈ ({a,b} : Finset V) := eq ▸ mem_inter.mpr ⟨dg,hd⟩
  simp [ad.symm, bd.symm] at inc

private theorem equal_kind {V C : Type*} [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    {t : ℕ} {x : Finset V → Fin t} {a b c d : V} (eq : merge M x a b = merge M x c d) :
    (∃ i, colour M a b = some i ∧ colour M c d = some i) ∨
    (colour M a b = none ∧ colour M c d = none ∧ x {a,b} = x {c,d}) := by
  cases h : colour M a b <;> cases h' : colour M c d <;> simp_all [merge]

private def cycleEdge : Fin 4 ↪ Finset (Fin 4) := ⟨![{0,1},{1,2},{2,3},{3,0}], by decide⟩

private theorem old_cycle {V C : Type*} [DecidableEq V] [DecidableEq C] {B M : Finset (Label V C)}
    (hm : Matching (chart V C).support M) (sub : M ⊆ B) (free : Free (system B) M)
    {Q : Finset V} (out : ∀ g ∈ M, ¬ g.triangle ⊆ Q) (w : Fin 4 ↪ V) (hw : ∀ i, w i ∈ Q)
    {i j : C} (ij : i ≠ j) (h₀ : colour M (w 0) (w 1) = some i)
    (h₁ : colour M (w 1) (w 2) = some j) (h₂ : colour M (w 2) (w 3) = some i)
    (h₃ : colour M (w 3) (w 0) = some j) : False := by
  classical
  obtain ⟨g₀, m₀, p₀⟩ := owner h₀
  obtain ⟨g₁, m₁, p₁⟩ := owner h₁
  obtain ⟨g₂, m₂, p₂⟩ := owner h₂
  obtain ⟨g₃, m₃, p₃⟩ := owner h₃
  let g := ![g₀, g₁, g₂, g₃]
  have mem (a : Fin 4) : g a ∈ M := by fin_cases a <;> assumption
  have row (a : Fin 4) : (cycleEdge a).map w = (g a).triangle ∩ Q := by
    fin_cases a
    · change ({0,1} : Finset (Fin 4)).map w = _
      rw [map_insert, map_singleton]
      exact edge_eq (out _ m₀) (hw _) (hw _) p₀.1 p₀.2.1 p₀.2.2.1
    · change ({1,2} : Finset (Fin 4)).map w = _
      rw [map_insert, map_singleton]
      exact edge_eq (out _ m₁) (hw _) (hw _) p₁.1 p₁.2.1 p₁.2.2.1
    · change ({2,3} : Finset (Fin 4)).map w = _
      rw [map_insert, map_singleton]
      exact edge_eq (out _ m₂) (hw _) (hw _) p₂.1 p₂.2.1 p₂.2.2.1
    · change ({3,0} : Finset (Fin 4)).map w = _
      rw [map_insert, map_singleton]
      exact edge_eq (out _ m₃) (hw _) (hw _) p₃.1 p₃.2.1 p₃.2.2.1
  let f : Fin 4 ↪ Label V C := ⟨g, fun a b eq => cycleEdge.injective ((Finset.map_injective w)
    ((row a).trans ((congrArg (fun g : Label V C => g.triangle ∩ Q) eq).trans (row b).symm)))⟩
  let S := univ.image f
  have sm : S ⊆ M := fun z hz => by obtain ⟨a,_,rfl⟩ := mem_image.mp hz; exact mem a
  have square : IsSquare S := ⟨w, f, i, j, ij, rfl, fun a ha b hb => hm a (sm ha) b (sm hb),
    p₀, p₁, p₂, p₃⟩
  apply free S _ sm
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sm.trans sub,
    (card_image_of_injective _ f.injective).trans (by simp)⟩, square⟩

private def walk : Fin 4 ↪ Fin 4 := ⟨![0,1,3,2], by decide⟩
private def transpose : Fin 4 ↪ Fin 4 := ⟨![0,2,1,3], by decide⟩

/-- **Excluding two simultaneous opposite-edge equalities.** Let $M\subseteq B$ be a matching free
of square conflicts, and let $Q$ contain no whole selected triangle. With a safe fresh assignment,
on four distinct vertices $a,b,c,d\in Q$ the merged colours cannot satisfy both $c(ab)=c(cd)$ and
$c(ac)=c(bd)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem no_alternation {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {B M : Finset (Label V C)} (hm : Matching (chart V C).support M) (sub : M ⊆ B)
    (free : Free (system B) M) {Q : Finset V} (out : ∀ g ∈ M, ¬ g.triangle ⊆ Q)
    {t : ℕ} {x : Finset V → Fin t} (safe : Safe (remain (graphEdges V) M) (colour M) x)
    (w : Fin 4 ↪ V) (hw : ∀ i, w i ∈ Q) :
    ¬ (merge M x (w 0) (w 1) = merge M x (w 2) (w 3) ∧
      merge M x (w 0) (w 2) = merge M x (w 1) (w 3)) := by
  rintro ⟨ea, eb⟩
  obtain ⟨i, f₀, f₂⟩ | ⟨f₀, f₂, same₀⟩ := equal_kind ea <;>
    obtain ⟨j, f₁, f₃⟩ | ⟨f₁, f₃, same₁⟩ := equal_kind eb
  · have ij : i ≠ j := by
      intro eq
      apply proper hm out safe (hw 0) (hw 1) (hw 2) (w.injective.ne (by decide))
        (w.injective.ne (by decide)) (w.injective.ne (by decide))
      simp [merge, f₀, f₁, eq]
    exact old_cycle hm sub free out (walk.trans w) (fun a => hw (walk a)) ij f₀ f₃
      ((symmetric hm _ _).trans f₂) ((symmetric hm _ _).trans f₁)
  · exact safe.2.1 (transpose.trans w) i f₀ f₂
      ((no_owner_iff (w.injective.ne (by decide))).mp f₁)
      ((no_owner_iff (w.injective.ne (by decide))).mp f₃) same₁
  · exact safe.2.1 w j f₁ f₃ ((no_owner_iff (w.injective.ne (by decide))).mp f₀)
      ((no_owner_iff (w.injective.ne (by decide))).mp f₂) same₀
  · exact safe.2.2 w ((no_owner_iff (w.injective.ne (by decide))).mp f₀)
      ((no_owner_iff (w.injective.ne (by decide))).mp f₂)
      ((no_owner_iff (w.injective.ne (by decide))).mp f₁)
      ((no_owner_iff (w.injective.ne (by decide))).mp f₃) ⟨same₀, same₁⟩

end MergedPalette

end FourFiveColouring
