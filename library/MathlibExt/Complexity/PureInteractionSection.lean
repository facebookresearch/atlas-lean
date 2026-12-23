/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Function
open scoped NNReal

/-- **Fixing active symbols removes just those coordinates from a pure interaction.**
On $A^\iota$ for a finite alphabet $A$, a real score is pure on a finite $S$ if it depends
only on $S$ and averaging over any one coordinate in $S$ gives zero for every assignment of
the others. Fix any set $J$ of coordinates to specified symbols. The resulting score depends
only on $S\setminus J$. Averaging a list of coordinates returns zero if the list contains a
remaining active coordinate and otherwise leaves the section unchanged. In particular,
averaging over a list that contains every coordinate gives zero unless every active
coordinate was fixed. The symbol laws may differ between coordinates.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.21, p. 237, which states the case of one fixed coordinate
$i\in S$ (the restriction is pure on $S\setminus\{i\}$, with mean zero when $|S|\ge 2$).
Exercise 8.16, p. 236 (not read; unverified), states the corresponding projection identity
$(f^{=S})^{\subseteq T} = f^{=S}$ for $S\subseteq T$, else $0$, and the introduction to
Chapter 8, with Exercise 8.1, p. 235 (not read; unverified), notes that the theory holds with
a different law on each coordinate. The Lean statement fixes a whole set $J$ at once. -/
theorem pure_interaction_section {ι A : Type*} [DecidableEq ι] [Fintype A]
    (w : ι → A → ℝ≥0) (mass : ∀ i, (∑ a, (w i a : ℝ)) = 1) (S J : Finset ι)
    (f : (ι → A) → ℝ) (dep : DependsOn f (↑S : Set ι)) (z : ι → A) :
    let avg := fun i (g : (ι → A) → ℝ) x => ∑ a, (w i a : ℝ) * g (update x i a)
    let h := fun x => f (fun i => if i ∈ J then z i else x i)
    (∀ i ∈ S, ∀ x, avg i f x = 0) → DependsOn h (↑(S \ J) : Set ι) ∧
      ∀ l : List ι, l.foldr avg h = if ∃ i ∈ l, i ∈ S \ J then (0 : (ι → A) → ℝ) else h := by
  classical
  intro avg h center
  let patch (x : ι → A) i := if i∈J then z i else x i
  have locality : DependsOn h (↑(S \ J) : Set ι) := by
    intro x y same; apply dep; intro i hi
    by_cases frozen : i∈J
    · simp [frozen]
    · simpa only [frozen,ite_false] using same i (mem_sdiff.mpr ⟨hi,frozen⟩)
  have active {i} (hi : i∈S \ J) : avg i h=0 := by
    funext x; have outside := (mem_sdiff.mp hi).2
    have sw a : patch (update x i a)=update (patch x) i a := by
      funext j; by_cases e : j=i
      · subst j; simp [patch,outside]
      · simp [patch,update_of_ne e]
    change (∑ a,(w i a:ℝ)*f (patch (update x i a)))=0
    simp_rw [sw]; exact center i (mem_sdiff.mp hi).1 (patch x)
  have inactive {i} (hi : i∉S \ J) : avg i h=h := by
    funext x; have same a : h (update x i a)=h x := by
      apply locality; intro j hj; exact update_of_ne (show j≠i by rintro rfl; exact hi hj) ..
    dsimp only [avg]; simp_rw [same]; rw [← sum_mul,mass,one_mul]
  have zero i : avg i (0 : (ι → A) → ℝ)=0 := by funext x; simp [avg]
  refine ⟨locality,?_⟩; intro l; induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons,ih]
    have split : (∃ j∈i::l,j∈S \ J) ↔ (i∈S \ J ∨ ∃ j∈l,j∈S \ J) := by simp
    simp only [split]
    by_cases hit : ∃ j∈l,j∈S \ J
    · simp only [hit,or_true,ite_true,zero]
    · simp only [hit,or_false,ite_false]
      split_ifs with hi
      · exact active hi
      · exact inactive hi

end MathlibExt.Complexity
