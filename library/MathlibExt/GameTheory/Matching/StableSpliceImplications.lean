/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Stable splices as closed sets of matching blocks -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.StableSpliceImplications

/-- **A matching splice.** Two perfect matchings $f,g$ respect a common partition into
blocks: each person has the same block label as either assigned partner. Choose a set of
blocks $S$. Within $S$ use $g$ and elsewhere use $f$. The partition is fixed, so the
result assigns every person on each side exactly one partner. Nothing requires $S$ to be
a union of blocks ranked in the same direction by the two sides.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.2, p. 189, compares stable matchings.
The blockwise recombination used in the stability test is defined here. -/
def splice {A B K : Type*} (f g : A ≃ B) (a : A → K) (b : B → K)
    (F : ∀ i, b (f i) = a i) (G : ∀ i, b (g i) = a i)
    (S : Set K) [DecidablePred (· ∈ S)] : A ≃ B where
  toFun i := if a i ∈ S then g i else f i
  invFun j := if b j ∈ S then g.symm j else f.symm j
  left_inv i := by by_cases e : a i ∈ S <;> simp [e, F, G]
  right_inv j := by
    have e₁ := F (f.symm j); have e₂ := G (g.symm j); simp only [Equiv.apply_symm_apply] at e₁ e₂
    by_cases e : b j ∈ S <;> simp [e,← e₁,← e₂]

/-- **Stability is closure under directed implications.** Let $f,g$ both be stable under
strict score comparisons on each side; a pair blocks only if both people strictly prefer
each other to their assigned partners. Insert a directed implication from block $u$ to
block $v$ whenever taking $g$ on $u$ and $f$ on $v$ would allow a blocking pair between
the two blocks. The spliced matching is stable exactly when every selected block forces
the selection of its implication successors. Consequently stable selections are closed
under union and intersection. With designated blocks forced into or out of the selection,
a stable extension exists exactly when no implication path leads from a forced-in block
to a forced-out one; paths of length zero count.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.2, p. 189, asks about two stable
matchings' partner comparisons. The implication and extension tests are proved here. -/
theorem characterize {A B K : Type*} (f g : A ≃ B) (a : A → K) (b : B → K)
    (F : ∀ i, b (f i) = a i) (G : ∀ i, b (g i) = a i) (u : A → B → ℝ) (v : B → A → ℝ) :
    let stable := fun M : A ≃ B => ∀ i j, ¬(u i (M i)<u i j ∧ v j (M.symm j)<v j i)
    let R := fun x y : K => ∃ i j, (a i=x ∧ b j=y ∧ u i (g i)<u i j ∧ v j (f.symm j)<v j i) ∨
      (b j=x ∧ a i=y ∧ u i (f i)<u i j ∧ v j (g.symm j)<v j i)
    let ok := fun S : Set K => @stable (by classical exact splice f g a b F G S)
    stable f → stable g →
      (∀ S, ok S ↔ ∀ x ∈ S, ∀ y, R x y → y ∈ S) ∧
      (∀ S T, ok S → ok T → ok (S ∪ T) ∧ ok (S ∩ T)) ∧
      ∀ U V : Set K, (∃ S, ok S ∧ U ⊆ S ∧ Disjoint S V) ↔
        ∀ x ∈ U, ∀ y ∈ V, ¬Relation.ReflTransGen R x y := by
  classical
  intro stable R ok sf sg
  have cl (S : Set K) : ok S ↔ ∀ x ∈ S, ∀ y, R x y → y ∈ S := by
    constructor
    · intro h x xs y edge; by_contra ys; obtain ⟨i, j, e|e⟩ := edge
      · obtain ⟨rfl, rfl, U, V⟩ := e; have z := h i j; simp [splice, xs, ys, U, V] at z
      · obtain ⟨rfl, rfl, U, V⟩ := e; have z := h i j; simp [splice, xs, ys, U, V] at z
    · intro close i j; by_cases p : a i ∈ S <;> by_cases q : b j ∈ S
      · simpa [splice, p, q] using sg i j
      · rintro ⟨m, n⟩; exact q (close _ p _ ⟨i, j, Or.inl ⟨rfl, rfl, by simpa [splice, p] using m,
          by simpa [splice, q] using n⟩⟩)
      · rintro ⟨m, n⟩; exact p (close _ q _ ⟨i, j, Or.inr ⟨rfl, rfl, by simpa [splice, p] using m,
          by simpa [splice, q] using n⟩⟩)
      · simpa [splice, p, q] using sf i j
  refine ⟨cl, ?_, ?_⟩
  · intro S T s t; rw [cl] at s t; constructor
    · apply (cl _).2; rintro x (xs|xt) y r
      · exact Or.inl (s _ xs _ r)
      · exact Or.inr (t _ xt _ r)
    · apply (cl _).2; rintro x ⟨xs, xt⟩ y r; exact ⟨s _ xs _ r, t _ xt _ r⟩
  · intro U V; constructor
    · rintro ⟨S, s, inc, dis⟩ x hx y hy path; apply Set.disjoint_left.mp dis _ hy; clear hy
      induction path with
      | refl => exact inc hx
      | tail _ r ih => exact (cl _).1 s _ ih _ r
    · intro no; let S := {y | ∃ x ∈ U, Relation.ReflTransGen R x y}
      refine ⟨S, (cl S).2 ?_, fun x h => ⟨x, h,.refl⟩, Set.disjoint_left.mpr ?_⟩
      · rintro x ⟨z, uz, path⟩ y e; exact ⟨z, uz, path.tail e⟩
      · rintro y ⟨x, ux, path⟩ vy; exact no x ux y vy path

end MathlibExt.GameTheory.StableSpliceImplications
