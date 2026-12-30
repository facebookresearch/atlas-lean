/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Computability.Distributed.QuiescentConsistency.CommutationClosure
import Mathlib.Logic.Relation

/-!
# Commutation closure tests

Events are `Fin 3` and processes `Fin 3`, with `a`, `b` and `c` the events `0`, `1` and `2`.

* With each event its own process, the closure of `{[a, b]}` contains `[b, a]`, and the closure
  of `{[a, b, c]}` contains `[c, a, b]`.
* With each event its own process, the closure of `{[a, δ]}` is `{[a, δ]}`.
* With every event owned by process `0`, the closure of `{[a, b]}` is `{[a, b]}`.
* For every owner map, every language is contained in its closure.
-/

namespace CSLibExtTest.Distributed.QuiescentConsistency

open Cslib.Databases Cslib.Distributed.QuiescentConsistency

/-- Each event is its own process. -/
def own : Fin 3 → Fin 3 := id

/-- Every event belongs to process `0`. -/
def one : Fin 3 → Fin 3 := fun _ ↦ 0

/-- The independence relation of quiescent sequential consistency, as `qscClosure` uses it. -/
def indep (owner : Fin 3 → Fin 3) (x y : Option (Fin 3)) : Prop :=
  ∃ a b, x = some a ∧ y = some b ∧ owner a ≠ owner b

-- A swap step from `u` writes `u` as `l ++ x :: y :: t` with `x` and `y` independent.
private theorem swapStep_split {owner : Fin 3 → Fin 3} {u w : List (Option (Fin 3))}
    (h : SwapStep (indep owner) u w) :
    ∃ l t x y, indep owner x y ∧ u = l ++ x :: y :: t ∧ w = l ++ y :: x :: t := by
  rcases h with ⟨l, t, x, y, h⟩
  exact ⟨l, t, x, y, h, rfl, rfl⟩

-- A word of length two whose two symbols are not independent has no swap step.
private theorem no_swapStep_pair {owner : Fin 3 → Fin 3} {x y : Option (Fin 3)}
    (hxy : ¬ indep owner x y) (w : List (Option (Fin 3))) :
    ¬ SwapStep (indep owner) [x, y] w := by
  intro hstep
  obtain ⟨l, t, x', y', hind, hu, -⟩ := swapStep_split hstep
  rcases l with _ | ⟨z, l⟩
  · simp only [List.nil_append, List.cons.injEq] at hu
    obtain ⟨rfl, rfl, -⟩ := hu
    exact hxy hind
  · have := congrArg List.length hu
    simp only [List.length_cons, List.length_nil, List.cons_append, List.length_append] at this
    omega

-- A word with no swap step is the only word of its closure.
private theorem closure_singleton_of_no_swapStep {owner : Fin 3 → Fin 3}
    {u : List (Option (Fin 3))} (hu : ∀ w, ¬ SwapStep (indep owner) u w) :
    qscClosure owner {u} = {u} := by
  ext w
  constructor
  · rintro ⟨u', hu', h⟩
    have hu'' : u' = u := hu'
    subst hu''
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
    · show w = u'
      exact h.symm
    · exact absurd hc (hu c)
  · intro hw
    have hw' : w = u := hw
    subst hw'
    exact ⟨w, rfl, Relation.ReflTransGen.refl⟩

/-- With each event its own process, `[b, a]` is in the closure of `{[a, b]}`. -/
example : [some 1, some 0] ∈ qscClosure own {[some 0, some 1]} :=
  ⟨_, rfl, Relation.ReflTransGen.single
    (SwapStep.swap [] [] (some 0) (some 1) ⟨0, 1, rfl, rfl, by decide⟩)⟩

/-- With each event its own process, `[c, a, b]` is in the closure of `{[a, b, c]}`. -/
example : [some 2, some 0, some 1] ∈ qscClosure own {[some 0, some 1, some 2]} :=
  ⟨_, rfl, Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single
      (SwapStep.swap [some 0] [] (some 1) (some 2) ⟨1, 2, rfl, rfl, by decide⟩))
    (SwapStep.swap [] [some 1] (some 0) (some 2) ⟨0, 2, rfl, rfl, by decide⟩)⟩

/-- With each event its own process, the closure of `{[a, δ]}` is `{[a, δ]}`. -/
example : qscClosure own {[some 0, none]} = {[some 0, none]} :=
  closure_singleton_of_no_swapStep (no_swapStep_pair (by simp [indep]))

/-- With every event owned by process `0`, the closure of `{[a, b]}` is `{[a, b]}`. -/
example : qscClosure one {[some 0, some 1]} = {[some 0, some 1]} :=
  closure_singleton_of_no_swapStep (no_swapStep_pair (by simp [indep, one]))

/-- A language is contained in its closure. -/
example {P E : Type*} (owner : E → P) (L : Language (Option E)) : L ≤ qscClosure owner L := by
  intro u hu
  exact ⟨u, hu, Relation.ReflTransGen.refl⟩

end CSLibExtTest.Distributed.QuiescentConsistency
