/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.ContinuousPlanner
public import Mathlib.Data.ENat.Lattice

/-!
# Farber's topological complexity of a configuration space

Farber's unreduced topological complexity $\mathrm{TC}(X)$ of a configuration space $X$ is the least
number $k \ge 1$ of open sets covering $X \times X$ on each of which the endpoint fibration
$\pi : PX \to X \times X$, $\pi(\gamma) = (\gamma(0), \gamma(1))$, has a continuous section, a
continuous motion planner; it is $\infty$ if no finite such cover exists. The reduced topological
complexity is $\mathrm{TC}(X) - 1$. A nonempty path-connected space has $\mathrm{TC}(X) = 1$ exactly
when it has one global continuous motion planner, which holds exactly when it is contractible.

**Setting.** The path space $PX$ is the space of continuous maps from $[0, 1]$ to $X$ with the
compact-open topology, as in `ContinuousPlanner`; a section over an open set
$U \subseteq X \times X$ is a continuous map from $U$ to $PX$ whose value at $(a, b)$ is a path
from $a$ to $b$. The values lie in the natural numbers extended by $\infty$. The definition needs
no hypothesis on $X$; path-connectedness enters the characterization of $\mathrm{TC}(X) = 1$.

* `HasLocalMotionPlanner`, `HasMotionPlanningCover`, `topologicalComplexity`,
  `reducedTopologicalComplexity`: local planners, covers by $k$ open sets with local planners, and
  the unreduced and reduced topological complexities.
* `one_le_topologicalComplexity`, `topologicalComplexity_eq_top_iff`: the values lie in
  $\{1, 2, \dots\} \cup \{\infty\}$, and $\infty$ means no finite cover.
* `topologicalComplexity_eq_one_iff`, `topologicalComplexity_eq_one_iff_contractible`:
  $\mathrm{TC}(X) = 1$ exactly for one global planner, hence exactly for contractible spaces.
* `reducedTopologicalComplexity_add_one`, `reducedTopologicalComplexity_eq_zero_iff`: the two
  conventions.

## References

* M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry 29(2)
  (2003), definition of topological complexity, in substance.
* M. Farber, *Invitation to Topological Robotics*, European Mathematical Society (2008), in
  substance.
-/

@[expose] public section

open scoped unitInterval
open ContinuousMap

namespace Cslib.Planning.MotionPlanning

variable (X : Type*) [TopologicalSpace X]

/-- **A local continuous motion planner** over a set $U \subseteq X \times X$: a continuous map
$s : U \to PX$ with $s(a, b)(0) = a$ and $s(a, b)(1) = b$, a continuous section of the endpoint
fibration over $U$.

Source: M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry
29(2) (2003), in substance. Introduced here, as notation: this definition. -/
def HasLocalMotionPlanner (U : Set (X × X)) : Prop :=
  ∃ s : C(U, C(I, X)), ∀ p : U, s p 0 = (p : X × X).1 ∧ s p 1 = (p : X × X).2

/-- **A motion planning cover of $X \times X$ by $k$ sets.** Open sets $U_1, \dots, U_k$ covering
$X \times X$, each with a local continuous motion planner.

Source: M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry
29(2) (2003), in substance. Introduced here, as notation: this definition. -/
def HasMotionPlanningCover (k : ℕ) : Prop :=
  ∃ U : Fin k → Set (X × X), (∀ m, IsOpen (U m)) ∧ (⋃ m, U m) = Set.univ ∧
    ∀ m, HasLocalMotionPlanner X (U m)

/-- **Farber's topological complexity of a space $X$, unreduced.** The least positive integer $k$
for which $X \times X$ has a motion planning cover by $k$ open sets, and $\infty$ if there is none.

Source: M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry
29(2) (2003), definition of topological complexity, in substance. Introduced here, as notation:
this definition. -/
noncomputable def topologicalComplexity : ℕ∞ :=
  ⨅ (k : ℕ) (_ : 1 ≤ k) (_ : HasMotionPlanningCover X k), (k : ℕ∞)

/-- **The reduced topological complexity.** The unreduced topological complexity minus one, which is
$\infty$ when the unreduced one is $\infty$.

Source: M. Farber, *Invitation to Topological Robotics*, European Mathematical Society (2008), in
substance. Introduced here, as notation: this definition. -/
noncomputable def reducedTopologicalComplexity : ℕ∞ :=
  topologicalComplexity X - 1

/-- **The topological complexity is at least $1$.**

Source: derived here. -/
theorem one_le_topologicalComplexity : 1 ≤ topologicalComplexity X :=
  le_iInf₂ fun k hk => le_iInf fun _ => by exact_mod_cast hk

/-- **The topological complexity is $\infty$ exactly when no finite motion planning cover exists.**

Source: derived here. -/
theorem topologicalComplexity_eq_top_iff :
    topologicalComplexity X = ⊤ ↔ ∀ k, 1 ≤ k → ¬ HasMotionPlanningCover X k := by
  simp [topologicalComplexity, iInf_eq_top]

-- A cover by one open set with a local planner is a global planner.
private theorem hasMotionPlanningCover_one_iff :
    HasMotionPlanningCover X 1 ↔ HasContinuousMotionPlanner X := by
  constructor
  · rintro ⟨U, -, hcov, hplan⟩
    have hU : U 0 = Set.univ := by
      rw [← hcov]
      ext p
      simp only [Set.mem_iUnion]
      exact ⟨fun h => ⟨0, h⟩, fun ⟨m, h⟩ => Fin.fin_one_eq_zero m ▸ h⟩
    obtain ⟨s, hs⟩ := hplan 0
    let t : C(X × X, C(I, X)) := s.comp ⟨fun p => ⟨p, hU ▸ Set.mem_univ p⟩, by fun_prop⟩
    refine ⟨t, fun a b => ⟨⟨t (a, b), (hs _).1, (hs _).2⟩, rfl⟩⟩
  · rintro ⟨s, hs⟩
    refine ⟨fun _ => Set.univ, fun _ => isOpen_univ, Set.iUnion_const _, fun _ => ?_⟩
    refine ⟨s.comp ⟨fun p => (p : X × X), continuous_subtype_val⟩, fun p => ?_⟩
    obtain ⟨q, hq⟩ := hs (p : X × X).1 (p : X × X).2
    refine ⟨?_, ?_⟩
    · change s ((p : X × X).1, (p : X × X).2) 0 = _
      rw [← hq]
      exact q.source
    · change s ((p : X × X).1, (p : X × X).2) 1 = _
      rw [← hq]
      exact q.target

/-- **The topological complexity of $X$ is $1$ exactly when $X$ has a single global continuous
motion planner.**

Source: derived here. -/
theorem topologicalComplexity_eq_one_iff :
    topologicalComplexity X = 1 ↔ HasContinuousMotionPlanner X := by
  rw [← hasMotionPlanningCover_one_iff]
  constructor
  · intro h
    by_contra hno
    have : ∀ k, 1 ≤ k → HasMotionPlanningCover X k → (2 : ℕ∞) ≤ k := by
      intro k hk hc
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have : k = 1 := by omega
        subst this
        exact absurd hc hno
      · exact_mod_cast hk2
    have h2 : (2 : ℕ∞) ≤ topologicalComplexity X :=
      le_iInf₂ fun k hk => le_iInf fun hc => this k hk hc
    rw [h] at h2
    exact absurd h2 (by decide)
  · intro h
    exact le_antisymm (iInf₂_le_of_le 1 le_rfl (iInf_le_of_le h (by simp)))
      (one_le_topologicalComplexity X)

/-- **A nonempty path-connected space has topological complexity $1$ exactly when it is
contractible.**

Source: M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry
29(2) (2003), Theorem 1, in substance. Derived here: this statement. -/
theorem topologicalComplexity_eq_one_iff_contractible [PathConnectedSpace X] :
    topologicalComplexity X = 1 ↔ ContractibleSpace X :=
  (topologicalComplexity_eq_one_iff X).trans (hasContinuousMotionPlanner_iff_contractible X)

/-- **The reduced topological complexity plus one is the unreduced topological complexity.**

Source: derived here. -/
theorem reducedTopologicalComplexity_add_one :
    reducedTopologicalComplexity X + 1 = topologicalComplexity X :=
  tsub_add_cancel_of_le (one_le_topologicalComplexity X)

/-- **The reduced topological complexity is $0$ exactly when the unreduced one is $1$.**

Source: derived here. -/
theorem reducedTopologicalComplexity_eq_zero_iff :
    reducedTopologicalComplexity X = 0 ↔ topologicalComplexity X = 1 := by
  rw [reducedTopologicalComplexity, tsub_eq_zero_iff_le]
  exact ⟨fun h => le_antisymm h (one_le_topologicalComplexity X), fun h => h.le⟩

end Cslib.Planning.MotionPlanning
