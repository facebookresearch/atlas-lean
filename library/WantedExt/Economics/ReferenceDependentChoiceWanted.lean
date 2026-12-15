/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Preference.OrdinalInvariance
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false

namespace WantedExt.Economics.Choice

open Filter Set TopologicalSpace MathlibExt.Economics
open scoped Topology

/-- **Representation of reference-dependent choice.** On a separable metric space `X`, let
`c` choose a nonempty subset of each nonempty compact menu. Assume that pairwise choices are
continuous: if `x n → a` and `y n → b` and every `x n` is chosen from `{x n, y n}`, then `a`
is chosen from `{a, b}`.

A point `z` is a revealed reference for `x` if some `y` witnesses either that adding `z` to
`{x,y}` makes `x` chosen when it was not, or that `y` was chosen and the expanded choice
intersects `{x,y}` in exactly `{x}`. It is a potential reference if for every `y` for which the
expanded choice is not exactly `{z}`, adding `z` preserves the choice of `x` and preserves the
exclusion of `y`, whenever those held in the pair. A cover is a family of menus with union `S`
each of which meets `c S`.

The following are equivalent:

* Pairwise choice is transitive (No-Cycle); pairs whose two points are chosen together in some
  menu choose both points (RI); a finite chain of one or more revealed-reference steps makes its
  first point a potential reference for its last (RA); and each cover containing a doubleton has
  some member `T` whose choice is `c S ∩ T` (RCon).
* There exist one continuous utility `u`, one nonempty family `U` of real-valued functions, and
  one assignment `r` of optional references to menus. With no reference the choice maximizes
  `u` on the whole menu. If `r S = some z`, then `z` belongs to `S` but is not chosen, and the
  choice maximizes `u` on the alternatives in `S` that weakly dominate `z` according to every
  function in `U`. Every nonempty compact submenu containing `z` and meeting `c S` also has a
  reference, and its choice uses the same filter against `z`, not necessarily its own reference.

Source: E. A. Ok, P. Ortoleva and G. Riella, *Revealed (P)Reference Theory*, American Economic
Review 105(1) (2015), 299–321, §§I.A–D and II.A, Definitions 1–2 and Theorem 1, pp. 303–308,
https://doi.org/10.1257/aer.20111046. -/
public theorem_wanted reference_dependent_choice_representation
    (X : Type*) [MetricSpace X] [SeparableSpace X]
    (c : {S : Set X // IsCompact S ∧ S.Nonempty} → Set X)
    (hc : ∀ S, (c S).Nonempty ∧ c S ⊆ (S : Set X)) :
    let Menu := {S : Set X // IsCompact S ∧ S.Nonempty}
    let pair (x y : X) : Menu := ⟨{x, y}, isCompact_singleton.insert x, ⟨x, by simp⟩⟩
    let triple (x y z : X) : Menu :=
      ⟨{x, y, z}, (isCompact_singleton.insert y).insert x, ⟨x, by simp⟩⟩
    let revealed (z x : X) : Prop := ∃ y : X,
      x ∈ c (triple x y z) \ c (pair x y) ∨
        (y ∈ c (pair x y) ∧ {x, y} ∩ c (triple x y z) = {x})
    let potential (z x : X) : Prop := ∀ y : X, c (triple x y z) ≠ {z} →
      (x ∈ c (pair x y) → x ∈ c (triple x y z)) ∧
        (y ∉ c (pair x y) → y ∉ c (triple x y z))
    let cover (S : Menu) (𝒯 : Set Menu) : Prop :=
      (⋃ T ∈ 𝒯, (T : Set X)) = (S : Set X) ∧
        ∀ T ∈ 𝒯, (c S ∩ (T : Set X)).Nonempty
    let noCycle := ∀ x y z : X, x ∈ c (pair x y) → y ∈ c (pair y z) → x ∈ c (pair x z)
    let indifference := ∀ x y : X,
      (∃ S : Menu, {x, y} ⊆ c S) → {x, y} = c (pair x y)
    let referenceAcyclicity := ∀ z x : X, Relation.TransGen revealed z x → potential z x
    let referenceConsistency := ∀ (S : Menu) (𝒯 : Set Menu), cover S 𝒯 →
      (∃ x y : X, x ≠ y ∧ pair x y ∈ 𝒯) → ∃ T ∈ 𝒯, c T = c S ∩ (T : Set X)
    (∀ (x y : ℕ → X) (a b : X), Tendsto x atTop (𝓝 a) → Tendsto y atTop (𝓝 b) →
      (∀ n, x n ∈ c (pair (x n) (y n))) → a ∈ c (pair a b)) →
    ((noCycle ∧ indifference ∧ referenceAcyclicity ∧ referenceConsistency) ↔
      ∃ (u : X → ℝ) (U : Set (X → ℝ)) (r : Menu → Option X),
        Continuous u ∧ U.Nonempty ∧
        let upper (z : X) := {y : X | ∀ v ∈ U, v z ≤ v y}
        ∀ S : Menu,
          (r S = none → c S = utilityChoice u (S : Set X)) ∧
          (∀ z : X, r S = some z → z ∈ (S : Set X) \ c S ∧
            c S = utilityChoice u ((S : Set X) ∩ upper z) ∧
            ∀ T : Menu, (T : Set X) ⊆ (S : Set X) → z ∈ (T : Set X) →
              (c S ∩ (T : Set X)).Nonempty →
              r T ≠ none ∧ c T = utilityChoice u ((T : Set X) ∩ upper z)))

end WantedExt.Economics.Choice
