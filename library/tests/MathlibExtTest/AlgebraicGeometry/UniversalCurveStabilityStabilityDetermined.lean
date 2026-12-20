/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.UniversalCurveStabilityStabilityDetermined
import Mathlib.Tactic.FinCases

open MathlibExt.AlgebraicGeometry.UniversalCurveStability
open WantedExt.AlgebraicGeometry.UniversalCurveStability

/-- The theta graph of genus two: two rational vertices joined by three edges, with the unique
marking on the first vertex. -/
noncomputable def thetaGraph : StableGraph 2 1 where
  vertices := 2
  nonempty := by decide
  edges := 3
  endpoint _ h := h
  genus _ := 0
  marking _ := 0
  connected := by
    have h01 : EndpointMapMultigraph.AdjacentUsing (fun _ : Fin 3 => (0 : Fin 2))
        (fun _ => (1 : Fin 2)) Finset.univ 0 1 := by
      unfold EndpointMapMultigraph.AdjacentUsing
      exact ⟨0, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    have h10 := (EndpointMapMultigraph.adjacentUsing_symm _ _ _).1 h01
    intro v w
    fin_cases v <;> fin_cases w
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h10
    · exact Relation.ReflTransGen.refl
  totalGenus := by simp
  stable := by
    intro v
    fin_cases v <;> decide

/-- The one-vertex graph of genus two carrying the unique marking. -/
noncomputable def pointGraph : StableGraph 2 1 where
  vertices := 1
  nonempty := by decide
  edges := 0
  endpoint e := e.elim0
  genus _ := 2
  marking _ := 0
  connected v w := by
    rw [Subsingleton.elim v w]
  totalGenus := by simp
  stable := by
    intro v
    fin_cases v
    decide

-- The theta graph has three edges, so it is not a determining graph.
example : ¬IsDeterminingGraph thetaGraph := by
  rintro ⟨-, -, h | ⟨h, -⟩⟩ <;> simp [thetaGraph] at h

-- The one-vertex graph is not a determining graph either.
example : ¬IsDeterminingGraph pointGraph := by
  rintro ⟨h, -⟩
  simp [pointGraph] at h

-- Agreement on determining graphs forces agreement at both vertices of the theta graph.
example (d : ℚ) (φ ψ : UniversalStability 2 1 d)
    (agree : ∀ G : StableGraph 2 1, IsDeterminingGraph G → ∀ v, φ.weight G v = ψ.weight G v) :
    φ.weight thetaGraph (0 : Fin 2) = ψ.weight thetaGraph (0 : Fin 2) ∧
      φ.weight thetaGraph (1 : Fin 2) = ψ.weight thetaGraph (1 : Fin 2) :=
  ⟨stability_determined 2 1 le_rfl le_rfl d φ ψ agree _ _,
    stability_determined 2 1 le_rfl le_rfl d φ ψ agree _ _⟩

-- The conclusion also covers graphs with a single vertex.
example (d : ℚ) (φ ψ : UniversalStability 2 1 d)
    (agree : ∀ G : StableGraph 2 1, IsDeterminingGraph G → ∀ v, φ.weight G v = ψ.weight G v) :
    φ.weight pointGraph (0 : Fin 1) = ψ.weight pointGraph (0 : Fin 1) :=
  stability_determined 2 1 le_rfl le_rfl d φ ψ agree _ _

-- A degree-zero parameter that vanishes on determining graphs is the zero parameter.
example {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) (φ : UniversalStability g n 0)
    (h : ∀ G : StableGraph g n, IsDeterminingGraph G → ∀ v, φ.weight G v = 0) :
    ∀ G : StableGraph g n, ∀ v, φ.weight G v = 0 :=
  stability_determined g n hg hn 0 φ (zeroStability g n) h

-- Two parameters with the same values on determining graphs have equal weight functions.
example {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) (d : ℚ) (φ ψ : UniversalStability g n d)
    (agree : ∀ G : StableGraph g n, IsDeterminingGraph G → ∀ v, φ.weight G v = ψ.weight G v) :
    φ.weight = ψ.weight :=
  funext fun G => funext fun v => stability_determined g n hg hn d φ ψ agree G v
