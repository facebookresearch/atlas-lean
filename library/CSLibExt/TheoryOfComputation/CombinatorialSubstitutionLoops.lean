/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CombinatorialSubstitution
import Mathlib.Algebra.Group.Basic

/-!
# Loops of a combinatorial substitution

A loop of a combinatorial substitution in a pattern is a path, in the sense of the substitution's
semantics, whose last cell is its first cell and all of whose cells lie in the pattern; it is
simple when its cells other than the last one are pairwise distinct.

## Main definitions

* `Semantics.IsLoopOf S P γ`: `γ` is a loop of the pattern `P`.
* `Semantics.IsSimpleLoopOf S P γ`: `γ` is a simple loop of `P`.

## Main statements

* `Semantics.isSimpleLoopOf_singleton`: a single cell of `P` is a simple loop with image
  vector `0`.
* `Semantics.isSimpleLoopOf_pair`: so is a loop `(c, c', c)` along one starting pattern.

## References

* [T. Jolivet and J. Kari, *Consistency of multidimensional combinatorial substitutions*
  (§2.3)][jolivet2014consistency]
-/

public section

universe u

namespace Cslib.CombinatorialSubstitutionWanted

variable {d : ℕ} {A : Type u} {σ : Substitution d A}

/-- **Loop of a pattern.** For a semantics `S` of a substitution $\sigma$, a
$\mathcal C_\sigma$-loop of the pattern `P` is a $\mathcal C_\sigma$-path
$\gamma = (c_1, \ldots, c_n)$ (`S.isPath γ`) with $c_n = c_1$ all of whose cells lie in `P`; its
image vector is `S.imageVector γ`.

Source: [T. Jolivet and J. Kari, *Consistency of multidimensional combinatorial substitutions*
(§2.3, p. 3)][jolivet2014consistency]. -/
def Semantics.IsLoopOf (S : Semantics σ) (P : Pattern d A) (γ : List (Cell d A)) : Prop :=
  S.isPath γ ∧ γ.head? = γ.getLast? ∧ ∀ c ∈ γ, c ∈ P.cells

/-- **Simple loop of a pattern.** A loop $\gamma = (c_1, \ldots, c_n)$ of the pattern `P` is simple
when the cells $c_1, \ldots, c_{n-1}$ are pairwise distinct.

Source: [T. Jolivet and J. Kari, *Consistency of multidimensional combinatorial substitutions*
(§2.3, p. 3)][jolivet2014consistency], where a simple loop does not intersect itself; the ATLAS
roadmap page *Consistency of a substitution on a pattern is characterized by loops*. -/
def Semantics.IsSimpleLoopOf (S : Semantics σ) (P : Pattern d A) (γ : List (Cell d A)) : Prop :=
  S.IsLoopOf P γ ∧ γ.dropLast.Nodup

/-- **Unfolding loops.** `γ` is a loop of `P` exactly when it is a path, its first and last cells
agree, and all its cells lie in `P`.

Source: [T. Jolivet and J. Kari, *Consistency of multidimensional combinatorial substitutions*
(§2.3, p. 3)][jolivet2014consistency]. -/
theorem Semantics.isLoopOf_iff (S : Semantics σ) (P : Pattern d A) (γ : List (Cell d A)) :
    S.IsLoopOf P γ ↔ S.isPath γ ∧ γ.head? = γ.getLast? ∧ ∀ c ∈ γ, c ∈ P.cells :=
  Iff.rfl

/-- **Unfolding simple loops.** `γ` is a simple loop of `P` exactly when it is a loop of `P` and
the cells of `γ` other than its last one are pairwise distinct.

Source: the ATLAS roadmap page *Consistency of a substitution on a pattern is characterized by
loops*. -/
theorem Semantics.isSimpleLoopOf_iff (S : Semantics σ) (P : Pattern d A) (γ : List (Cell d A)) :
    S.IsSimpleLoopOf P γ ↔ S.IsLoopOf P γ ∧ γ.dropLast.Nodup :=
  Iff.rfl

/-- **A single cell is a simple loop.** For every cell `c` of the pattern `P`, the one-cell
sequence $(c)$ is a simple loop of `P`, and its image vector is `0`.

Source: the ATLAS roadmap page *Consistency of a substitution on a pattern is characterized by
loops*. -/
theorem Semantics.isSimpleLoopOf_singleton (S : Semantics σ) {P : Pattern d A} {c : Cell d A}
    (hc : c ∈ P.cells) : S.IsSimpleLoopOf P [c] ∧ S.imageVector [c] = some 0 := by
  refine ⟨⟨⟨?_, rfl, ?_⟩, List.nodup_nil⟩, ?_⟩
  · rw [S.isPath_iff]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · intro x hx y hy _
      rw [List.mem_singleton] at hx hy
      rw [hx, hy]
    · intro e he
      simp at he
  · intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact hc
  · rw [S.imageVector_spec]
    rfl

/-- A rule vector read backwards is the negated rule vector. -/
private theorem ruleVector_swap {c c' : Cell d A} {w : Vector d} (hw : RuleVector σ c c' w) :
    RuleVector σ c' c (-w) := by
  rcases hw with ⟨r, hr, hs, ht, hi, rfl⟩ | ⟨r, hr, hs, ht, hi, rfl⟩
  · exact Or.inr ⟨r, hr, hs, ht, hi, rfl⟩
  · exact Or.inl ⟨r, hr, hs, ht, hi, by funext i; simp⟩

/-- No cell has a rule vector with itself: a rule would have equal source and target types and
input `0`, and would be its own reversal. -/
private theorem not_ruleVector_self {c : Cell d A} {w : Vector d} :
    ¬ RuleVector σ c c w := by
  rintro (⟨r, hr, hs, ht, hi, -⟩ | ⟨r, hr, hs, ht, hi, -⟩) <;>
    exact σ.noReverse r hr r hr ⟨by rw [hs, ht], by rw [hs, ht], by rw [hi]; funext i; simp⟩

/-- **A back-and-forth loop along a starting pattern is a simple loop.** If two cells `c` and `c'`
of the pattern `P` form a translate of a starting pattern of `σ`, then $(c, c', c)$ is a simple
loop of `P`, and its image vector is `0`.

Source: the ATLAS roadmap page *Consistency of a substitution on a pattern is characterized by
loops*. -/
theorem Semantics.isSimpleLoopOf_pair (S : Semantics σ) {P : Pattern d A} {c c' : Cell d A}
    (hc : c ∈ P.cells) (hc' : c' ∈ P.cells) {Q : Pattern d A} (hQ : Q ∈ S.startingPatterns)
    {v : Vector d} (hcc' : ({c, c'} : Set (Cell d A)) = (S.translate v Q).cells) :
    S.IsSimpleLoopOf P [c, c', c] ∧ S.imageVector [c, c', c] = some 0 := by
  obtain ⟨r, hr, hQr⟩ := (S.startingPatterns_spec Q).mp hQ
  obtain ⟨w, hw⟩ := (exists_eq_translateCells_iff σ c c').mp
    ⟨r, hr, v, by rw [hcc', S.translate_spec, hQr]⟩
  have hne : c ≠ c' := by
    rintro rfl
    exact not_ruleVector_self hw
  have hw' := ruleVector_swap hw
  refine ⟨⟨⟨?_, rfl, ?_⟩, ?_⟩, ?_⟩
  · rw [S.isPath_iff]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · intro x hx y hy hxy
      have hxP : x ∈ P.cells := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hyP : y ∈ P.cells := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      exact P.distinct hxP hyP hxy
    · intro e he
      simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨w, hw⟩
      · exact ⟨-w, hw'⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp [hne]
  · rw [S.imageVector_spec]
    have h1 : S.ruleVector c c' = some w := (S.ruleVector_spec c c' w).mpr hw
    have h2 : S.ruleVector c' c = some (-w) := (S.ruleVector_spec c' c (-w)).mpr hw'
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons,
      List.foldlM_nil, h1, h2, Option.map_some]
    change some (0 + w + -w) = some 0
    congr 1
    funext i
    change 0 + w i + -w i = 0
    omega

end Cslib.CombinatorialSubstitutionWanted
