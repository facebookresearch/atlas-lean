/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# The one-column gap between separability and disjunctness

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§22.3, Definitions 22.3.2–22.3.3, pp. 417–418; §22.7, Exercise 22.2, p. 429; the exercise asks
for the un-erased implication with one fewer competitor; here the implication is proved with
erased rows and its one-column loss is shown sharp at zero erasures. -/

@[expose] public section
namespace GroupTesting.SeparabilityGap

open Finset
variable {I R : Type*} [DecidableEq R]

/-- **Separation after omitting test results.** For each item $i$ let $v_i$ be its finite
set of positive rows. Distinct item sets of size at most $d$ must have distinct unions of
positive rows even after any common set of at most $e$ rows is removed. At $e=0$ this is
ordinary separability for supports containing at most $d$ defectives.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§22.3, Definition 22.3.2 and Eq. (22.1), p. 417; separability compares unions of positive rows
for distinct supports of size at most d; here those unions must remain distinct after deletion
of any common set of up to e rows, reducing to the definition at e=0. -/
def Separates (v : I → Finset R) (d e : ℕ) : Prop :=
  ∀ S T : Finset I, S.card ≤ d → T.card ≤ d → ∀ E : Finset R, E.card ≤ e →
    S.biUnion v \ E = T.biUnion v \ E → S = T

/-- **Private rows forced by separation.** Suppose a binary test family distinguishes any
two sets of at most $d+1$ defectives after at most $e$ row outcomes are erased. For every
item $i$ outside a set $S$ of at most $d$ items, more than $e$ rows contain $i$ and none
of $S$. For $e=0$ this gives $d$-disjunctness from $(d+1)$-separability.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§22.7, Exercise 22.2, p. 429; the exercise asks for d-separability to imply (d−1)-disjunctness
without erasures; here separation at budget d+1 after any e common erasures forces at least e+1
private rows against each set of ≤d rivals. -/
theorem private_rows {v : I → Finset R} {d e : ℕ} (h : Separates v (d + 1) e)
    (S : Finset I) (i : I) (hS : S.card ≤ d) (hi : i ∉ S) : e < (v i \ S.biUnion v).card := by
  classical
  let E := v i \ S.biUnion v
  by_contra! hs
  have he : (insert i S).biUnion v \ E = S.biUnion v \ E := by
    rw [biUnion_insert]; ext x; simp only [E, mem_sdiff, mem_union]; tauto
  have eq := h _ _ (by rw [card_insert_of_notMem hi]; omega) (by omega) E hs he
  exact hi (eq ▸ mem_insert_self i S)

/-- **Witness family for the one-column loss.** For a positive defect budget $d$ use two
rows per ordinary item $j\in\{0,\dots,d-1\}$. Item $j$ appears in both rows of its pair.
One extra item appears in the first row of every pair and in none of their second rows.
The columns are represented by their sets of positive rows.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§22.7, Exercise 22.2, p. 429; the exercise asks for d-separability to imply (d−1)-disjunctness
without erasures; the sharpness witness introduced here has two rows per ordinary item and one
extra column supported once in every pair. -/
def columns (d : ℕ) : Option (Fin d) → Finset (Fin d × Bool)
  | none => univ ×ˢ {false}
  | some j => {(j, false), (j, true)}

private lemma marker {d : ℕ} (S : Finset (Option (Fin d))) (j : Fin d) :
    (j, true) ∈ S.biUnion (columns d) ↔ some j ∈ S := by
  constructor
  · intro h; obtain ⟨i, hi, hx⟩ := mem_biUnion.mp h
    cases i with
    | none => simp [columns] at hx
    | some k => have he : j = k := by simpa [columns] using hx
                simpa [he] using hi
  · intro h; exact mem_biUnion.mpr ⟨some j, h, by simp [columns]⟩

private lemma firstRow {d : ℕ} (S : Finset (Option (Fin d))) (j : Fin d) :
    (j, false) ∈ S.biUnion (columns d) ↔ none ∈ S ∨ some j ∈ S := by
  constructor
  · intro h; obtain ⟨i, hi, hx⟩ := mem_biUnion.mp h
    cases i with
    | none => exact Or.inl hi
    | some k => have he : j = k := by simpa [columns] using hx
                exact Or.inr (he ▸ hi)
  · rintro (h | h)
    · exact mem_biUnion.mpr ⟨none, h, by simp [columns]⟩
    · exact mem_biUnion.mpr ⟨some j, h, by simp [columns]⟩

/-- **Sharp separability without disjunctness at the same budget.** With $d$ ordinary items,
one extra item and the two-row-per-item family, all sets of at most $d$ items give distinct
unions. Nevertheless the $d$ ordinary columns cover every row of the extra item, so there
is no test separating that item from this whole set. In particular the loss of one in the
separability-to-disjunctness implication cannot be removed for any positive budget.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§22.7, Exercise 22.2, p. 429; the exercise asks for d-separability to imply (d−1)-disjunctness
without erasures; here that family is d-separable but not d-disjunct for each d>0, proving that
one cannot keep the same budget in general. -/
theorem sharp (d : ℕ) : Separates (columns d) d 0 ∧
    ∃ S : Finset (Option (Fin d)), S.card = d ∧ none ∉ S ∧
      columns d none ⊆ S.biUnion (columns d) := by
  let U := (univ : Finset (Fin d)).image some
  have hU : U.card = d := by simp [U, card_image_of_injective _ (Option.some_injective _)]
  have miss (S : Finset (Option (Fin d))) (hc : S.card ≤ d) (he : none ∈ S) :
      ∃ j : Fin d, some j ∉ S := by
    by_contra! hall
    have hfull : S = univ := eq_univ_of_forall (fun i ↦ by cases i with
      | none => exact he
      | some i => exact hall i)
    rw [hfull, card_univ, Fintype.card_option, Fintype.card_fin] at hc; omega
  constructor
  · intro S T hS hT E hE h
    have h₀ : E = ∅ := card_eq_zero.mp (by omega)
    simp only [h₀, sdiff_empty] at h
    have same (j : Fin d) : some j ∈ S ↔ some j ∈ T := by rw [← marker S, h, marker]
    have extra {A B : Finset (Option (Fin d))} (ha : A.card ≤ d) (he : none ∈ A)
        (hab : A.biUnion (columns d) = B.biUnion (columns d)) : none ∈ B := by
      obtain ⟨j,hj⟩ := miss A ha he
      have hit := (firstRow A j).2 (Or.inl he)
      rw [hab] at hit
      exact ((firstRow B j).1 hit).resolve_right fun hh ↦ hj ((marker A j).1
        (hab ▸ (marker B j).2 hh))
    ext i; cases i with
    | none => exact ⟨fun he ↦ extra hS he h, fun he ↦ extra hT he h.symm⟩
    | some i => exact same i
  · refine ⟨U, hU, by simp [U], ?_⟩
    rintro ⟨j,b⟩ hb
    have he : b = false := by simpa [columns] using hb
    subst b; exact (firstRow U j).2 (Or.inr (mem_image.mpr ⟨j, mem_univ _, rfl⟩))

end GroupTesting.SeparabilityGap
