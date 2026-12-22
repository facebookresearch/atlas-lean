/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SearchProblems
public import Mathlib.Logic.Relation
public import MathlibExt.Computability.SemialgebraicInstance
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.List

/-!
# Polynomial local search

`PLSProblem` keeps the domain of instances explicit so that a `PLSRed` must respect it.
`PLS` collects the corresponding search relations, extended to malformed inputs for comparison
with `TFNP`. The search can take many steps; verification needs only one call to the improvement
algorithm.

## References

* [D. S. Johnson, C. H. Papadimitriou and M. Yannakakis, *How Easy Is Local Search?*
  (§2, pp. 82–85)][johnson1988localsearch].
* [T. Roughgarden, *Pure Nash Equilibria and PLS-Completeness*
  (Stanford CS364A, Lecture 19, §§2.2–2.3, pp. 4–5)][roughgarden2013pls].
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SearchProblemsWanted

open Cslib.Complexity

/-- A polynomial local search problem has polynomial-time tests for valid instances and feasible
solutions. On a valid input `x`, every feasible string has length at most `bound.eval x.length`.
Three polynomial-time maps give a feasible starting point, a signed binary integer cost, and an
improvement step. On a feasible point the step either returns a feasible neighbour of strictly
better cost (larger for maximization, smaller for minimization) or stops (`none`). As in the
algorithmic formulation, the step specifies the moves; there is no separate neighbourhood
oracle. We allow negative costs and use a length bound rather than padding feasible strings to
a common length.

Source: [D. S. Johnson, C. H. Papadimitriou and M. Yannakakis, *How Easy Is Local Search?*
(§2, pp. 82–83)][johnson1988localsearch]; [T. Roughgarden, *Pure Nash Equilibria and
PLS-Completeness* (§2.2, pp. 4–5, including notes 1–2)][roughgarden2013pls]. -/
structure PLSProblem where
  bound : Polynomial ℕ
  valid : DecisionProblem
  feasible : SearchRel
  maximize : Bool
  initial : List Bool → List Bool
  cost : List Bool × List Bool → ℤ
  improve : List Bool × List Bool → Option (List Bool)
  valid_poly : IsPolyTime valid
  feasible_poly : IsPolyTime (fun q : List Bool × List Bool => feasible q.1 q.2)
  initial_poly : IsPolyTime initial
  cost_poly : IsPolyTime cost
  improve_poly : IsPolyTime improve
  bounded : ∀ x s, valid x = true → feasible x s = true → s.length ≤ bound.eval x.length
  initial_feasible : ∀ x, valid x = true → feasible x (initial x) = true
  improves : ∀ x s t, valid x = true → feasible x s = true → improve (x, s) = some t →
    feasible x t = true ∧
      (if maximize then cost (x, s) < cost (x, t) else cost (x, t) < cost (x, s))

/-- On a valid instance, accept every feasible point where the improvement algorithm stops,
not just the point reached from the prescribed start. On other strings we assign exactly the
empty answer, a convention for representing the problem on all bitstrings.

Source: [T. Roughgarden, *Pure Nash Equilibria and PLS-Completeness*
(§2.2, pp. 4–5)][roughgarden2013pls] for valid instances. -/
def PLSProblem.solutions (P : PLSProblem) : SearchRel := fun x s =>
  if P.valid x then P.feasible x s && (P.improve (x, s)).isNone else s.isEmpty

/-- **Polynomial local search.** `PLS` consists of the relations asking for a local optimum of
some `PLSProblem`, with only the empty string accepted outside its instance domain.

Source: [D. S. Johnson, C. H. Papadimitriou and M. Yannakakis, *How Easy Is Local Search?*
(§2, p. 84)][johnson1988localsearch] for the class of relations on valid inputs. -/
def PLS : Set SearchRel := Set.range PLSProblem.solutions

/-- A PLS-reduction maps each valid source instance `x` to a valid target instance `f x`.
For every local optimum `s` of `f x`, `g (x, s)` must be a local optimum of `x`. Both maps
run in polynomial time; no condition is imposed on the images of nonoptimal points.

Source: [T. Roughgarden, *Pure Nash Equilibria and PLS-Completeness*
(§2.3, p. 5)][roughgarden2013pls]. -/
def PLSRed (P Q : PLSProblem) : Prop :=
  ∃ (f : List Bool → List Bool) (g : List Bool × List Bool → List Bool),
    IsPolyTime f ∧ IsPolyTime g ∧ ∀ x, P.valid x = true →
      Q.valid (f x) = true ∧ ∀ s, Q.solutions (f x) s = true → P.solutions x (g (x, s)) = true

/-- On every valid instance, finitely many improvement steps from the initial solution reach a
feasible point where no further move is returned. Zero steps are allowed.

Source: [T. Roughgarden, *Pure Nash Equilibria and PLS-Completeness*
(§2.2, p. 5)][roughgarden2013pls]. -/
theorem PLSProblem.exists_reachable_optimum (P : PLSProblem) (x : List Bool)
    (hx : P.valid x = true) :
    ∃ s, Relation.ReflTransGen (fun u v => P.improve (x, u) = some v) (P.initial x) s ∧
      P.feasible x s = true ∧ P.improve (x, s) = none := by
  let reachable := {s | Relation.ReflTransGen (fun u v => P.improve (x, u) = some v)
    (P.initial x) s}
  have feasible : ∀ s ∈ reachable, P.feasible x s = true := by
    intro s hs
    induction hs with
    | refl => exact P.initial_feasible x hx
    | tail _ h ih => exact (P.improves x _ _ hx ih h).1
  have fin : reachable.Finite :=
    (List.finite_length_le Bool (P.bound.eval x.length)).subset fun s hs =>
      P.bounded x s hx (feasible s hs)
  let potential (s : List Bool) := if P.maximize then -P.cost (x, s) else P.cost (x, s)
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image reachable potential fin ⟨P.initial x, .refl⟩
  refine ⟨s, hs, feasible s hs, ?_⟩
  cases h : P.improve (x, s) with
  | none => rfl
  | some t =>
    have hbetter := (P.improves x s t hx (feasible s hs) h).2
    have hlt : potential t < potential s := by
      cases hm : P.maximize <;> simpa [potential, hm] using hbetter
    exact (not_lt_of_ge (hmin t (.tail hs h)) hlt).elim

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- Every polynomial local search relation is polynomially balanced, decidable in polynomial
time and total on bitstrings. The inclusion in `TFNP` is derived here for the convention that
invalid instances have exactly the empty answer.

Source: [T. Roughgarden, *Pure Nash Equilibria and PLS-Completeness*
(§2.2, pp. 4–5)][roughgarden2013pls] for termination on valid instances. -/
theorem pls_subset_tfnp : PLS ⊆ TFNP := by
  rintro _ ⟨P, rfl⟩
  refine ⟨⟨⟨P.bound, ?_⟩, ?_⟩, ?_⟩
  · intro x s hs
    by_cases hx : P.valid x = true
    · simp only [PLSProblem.solutions, hx, ↓reduceIte, Bool.and_eq_true] at hs
      exact P.bounded x s hx hs.1
    · simp [PLSProblem.solutions, hx] at hs
      simp [hs]
  · -- `none` has empty encoding, whereas even `some []` has a tag bit.
    have hempty : IsPolyTime (List.isEmpty : List Bool → Bool) := by
      convert (isPolyTime_dup.comp (polyConst []).map_fst).comp polyLengthLe using 1
      funext s
      cases s <;> rfl
    have hnone : IsPolyTime (Option.isNone (α := List Bool)) :=
      polyFromRaw hempty (fun o => by cases o <;> rfl)
    have hnot : IsPolyTime Bool.not :=
      (isPolyTime_singleton.comp isPolyTime_dup).comp (isPolyTime_heads fun b _ => !b)
    have hv := isPolyTime_fst.comp P.valid_poly
    have hyes := polyCombinePair hv (polyCombinePair P.feasible_poly (P.improve_poly.comp hnone))
    have hno := polyCombinePair (hv.comp hnot) ((isPolyTime_swap.comp isPolyTime_fst).comp hempty)
    -- Disjoin the two acceptance cases using negation and conjunction on encoded pairs.
    convert (polyCombinePair (hyes.comp hnot) (hno.comp hnot)).comp hnot using 1
    funext ⟨x, s⟩
    simp only [Function.comp_apply, PLSProblem.solutions, Prod.swap]
    cases P.valid x <;> simp
  · intro x
    by_cases hx : P.valid x = true
    · obtain ⟨s, -, hs, hstop⟩ := P.exists_reachable_optimum x hx
      exact ⟨s, by simp [PLSProblem.solutions, hx, hs, hstop]⟩
    · exact ⟨[], by simp [PLSProblem.solutions, hx]⟩

end Cslib.SearchProblemsWanted
