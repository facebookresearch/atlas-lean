/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Coarsest stable labels for a finite walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. Vadhan evolves a finite walk using its transition
table. The state-equivalence refinement and its maximality are derived here, not an assertion
about hidden filtering under a special initial law.
-/

@[expose] public section
namespace MathlibExt.Probability.CoarsestWalkLabelRefinement
open Finset
variable {V : Type*}

/-- **Events measurable in current labels.** A set of states is visible at a stage of
refinement when related states cannot disagree on membership. For an equivalence relation
these are precisely the unions of its classes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. Vadhan defines one-step transition probabilities.
Here the events tested at a step are restricted by the current observed labels. -/
def visible (R : Finset (V × V)) (T : Finset V) := ∀ u v,(u,v) ∈ R → (u ∈ T ↔ v ∈ T)

open Classical in
/-- **Separate pairs with different visible transition probabilities.** Keep a related
pair only if the two conditional rows assign the same total to every currently visible
event. Rows on a finite state space may be stochastic, but the equality tests themselves
work for arbitrary real weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. The book evolves a finite Markov law. This
refinement acts on observation classes rather than on the law. -/
noncomputable def refine (P : V → V → ℝ) (R : Finset (V × V)) := R.filter (fun p ↦
  ∀ T : Finset V,visible R T → (∑ j ∈ T,P p.1 j)=∑ j ∈ T,P p.2 j)

/-- **Finite stabilization gives the coarsest stable refinement.** Start with any
equivalence table, for instance equality of initial labels. Iterating the row test preserves
equivalence and stabilizes after at most the initial number of ordered pairs. Its stable
table contains every other stable relation refining the input, so it forgets as much as
possible. For arbitrary real weights, related states have equal row sums into every final
class. If rows are nonnegative and sum to one, the distribution of the next class depends
only on the current class.
This is a pair-count termination bound, not a complexity claim about an implementation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. The source supplies the finite walk model. These
termination and universal-property statements for observed row refinement are derived here. -/
theorem stabilize (P : V → V → ℝ) (R : Finset (V × V)) (eq : Equivalence (fun i j ↦ (i, j) ∈ R)) :
    ∃ n ≤ R.card,let S := (refine P)^[n] R
      S ⊆ R ∧ refine P S=S ∧ Equivalence (fun i j ↦ (i,j) ∈ S) ∧
        ∀ Q ⊆ R,refine P Q=Q → Q ⊆ S := by
  classical
  have down (A : Finset (V × V)) : refine P A ⊆ A := filter_subset ..
  have mono {A B : Finset (V × V)} (sub : A ⊆ B) : refine P A ⊆ refine P B := by
    intro p hp; obtain ⟨old,h⟩ := mem_filter.mp hp; refine mem_filter.mpr ⟨sub old,?_⟩
    intro T t; exact h T (fun i j e ↦ t i j (sub e))
  have equiv (A : Finset (V × V)) (e : Equivalence (fun i j ↦ (i,j) ∈ A)) :
      Equivalence (fun i j ↦ (i,j) ∈ refine P A) := by
    constructor
    · intro i; exact mem_filter.mpr ⟨e.refl i,fun _ _ ↦ rfl⟩
    · intro i j h; obtain ⟨old,row⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨e.symm old,fun T v ↦ (row T v).symm⟩
    · intro i j k h g; obtain ⟨a,x⟩ := mem_filter.mp h; obtain ⟨b,y⟩ := mem_filter.mp g
      exact mem_filter.mpr ⟨e.trans a b,fun T v ↦ (x T v).trans (y T v)⟩
  have stop (A : Finset (V × V)) :
      ∃ n ≤ A.card,refine P ((refine P)^[n] A)=(refine P)^[n] A := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases h : refine P A=A
      · exact ⟨0,Nat.zero_le _,h⟩
      · have lt := ssubset_of_subset_of_ne (down A) h
        obtain ⟨n,b,fix⟩ := ih _ lt; refine ⟨n+1,by have z := card_lt_card lt; omega,?_⟩
        simpa only [Function.iterate_succ_apply] using fix
  obtain ⟨n,hn,fix⟩ := stop R; refine ⟨n,hn,?_,fix,?_,?_⟩
  · clear hn fix; induction n with
    | zero => exact Subset.rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (down _).trans ih
  · clear hn fix; induction n with
    | zero => exact eq
    | succ n ih => rw [Function.iterate_succ_apply']; apply equiv; exact ih
  · intro Q sub fixed; clear hn fix; induction n with
    | zero => exact sub
    | succ n ih => rw [Function.iterate_succ_apply']; exact fixed ▸ mono ih

end MathlibExt.Probability.CoarsestWalkLabelRefinement
