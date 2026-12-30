/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.MultistationarityPositiveParameterization
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! # The isomerization network on concrete data

The network $X_1 \to X_2$, $X_2 \to X_1$ with mass-action rates $x_1$ and $x_2$ has
$f(x) = (x_2 - x_1, x_1 - x_2)$ and the conservation matrix $W = (1\ 1)$. The examples check that
$\hat x \mapsto (\hat x, \hat x)$ is a positive parameterization of its positive equilibria, that
the equilibrium $\Phi(\hat x)$ lies in the class with $c = 2 \hat x$, that the system is
dissipative (its conservation law $x_1 + x_2$ has positive coefficients), that the only siphon of
its place/transition net is $\{X_1, X_2\}$, and that no class with a positive point has boundary
equilibria, so in particular $(1, 0)$ is not an equilibrium.
-/

namespace DomainsTest.Biology.Biophysics.MultistationarityPositiveParameterization

open WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
open Domains.Biology.Biophysics.MultistationarityPositiveParameterization

-- Reaction `0` is `X₁ → X₂` and reaction `1` is `X₂ → X₁`.
private noncomputable def G : ReactionSystem 2 2 where
  α := !![1, 0; 0, 1]
  β := !![0, 1; 1, 0]
  v := fun x => ![x 0, x 1]

private def W : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

private def piv : Fin 1 → Fin 2 := fun _ => 0

private noncomputable def Φ : (Fin 1 → ℝ) → Fin 2 → ℝ := fun ξ => ![ξ 0, ξ 0]

private theorem N_eq : G.N = !![-1, 1; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ReactionSystem.N, G]

private theorem f_apply (x : Fin 2 → ℝ) : G.f x = ![x 1 - x 0, x 0 - x 1] := by
  ext i
  fin_cases i <;> simp [ReactionSystem.f, ReactionSystem.N, G, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

private theorem admissible : G.Admissible := by
  have hv : G.v = id := by
    funext x
    ext i
    fin_cases i <;> rfl
  refine ⟨by rw [hv]; exact contDiff_id, fun x hx j => ?_, fun x _ j i hi hα => ?_⟩
  · fin_cases j <;> simp [G, hx 0, hx 1]
  · fin_cases i <;> fin_cases j <;> simp_all [G]

private theorem rowReduced : IsRowReducedConservation G.N W piv := by
  rw [N_eq]
  refine ⟨?_, ?_, fun w hw => ?_, fun a b hab => absurd hab (by simp [Subsingleton.elim a b]),
    fun k => by simp [W, piv], fun k j hj => absurd hj (by simp [piv]),
    fun k k' hk => absurd (Subsingleton.elim k' k) hk⟩
  · rw [linearIndependent_unique_iff]
    intro h
    have := congrFun h 0
    simp [W] at this
  · ext i j
    fin_cases i
    fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 := hw 0
    simp [Fin.sum_univ_two] at h1
    have hw' : w = w 0 • W 0 := by
      ext i
      fin_cases i
      · simp [W]
      · simp [W]
        linarith
    rw [hw']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

-- `ξ ↦ (ξ, ξ)` is a positive parameterization of the positive equilibria.
private theorem parameterization : IsPositiveParameterization G 1 Φ := by
  rw [isPositiveParameterization_iff]
  refine ⟨by norm_num, fun ξ hξ => ⟨fun i => ?_, ?_⟩, fun x hx hfx => ⟨![x 0], ?_, ?_⟩⟩
  · fin_cases i <;> simpa [Φ] using hξ 0
  · rw [f_apply]
    ext i
    fin_cases i <;> simp [Φ]
  · intro i
    fin_cases i
    simpa using hx 0
  · have h := congrFun hfx 0
    rw [f_apply] at h
    simp at h
    ext i
    fin_cases i
    · simp [Φ]
    · simp [Φ]
      linarith

-- The equilibrium `Φ(ξ)` lies in the class with `c = 2 ξ`.
example (ξ : Fin 1 → ℝ) (hξ : ∀ i, 0 < ξ i) :
    Φ ξ ∈ posClassSet W ![2 * ξ 0] ∧ G.f (Φ ξ) = 0 := by
  have h := (positiveEquilibria_parameterized parameterization W piv).1 ξ hξ
  have hc : W.mulVec (Φ ξ) = ![2 * ξ 0] := by
    ext i
    fin_cases i
    simp [W, Φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rwa [hc] at h

-- The system is dissipative: `x₁ + x₂` is a conservation law with positive coefficients.
example : G.Dissipative W :=
  dissipative_of_conservative admissible rowReduced (ω := fun _ => 1) (fun _ => one_pos)
    fun j => by fin_cases j <;> simp [N_eq, Fin.sum_univ_two]

-- Every siphon of the place/transition net is `{X₁, X₂}`.
private theorem siphon_eq {Z : Set (Fin 2)} (hZ : (petriNet G).IsSiphon Z) : Z = Set.univ := by
  obtain ⟨⟨i, hi⟩, hprod⟩ := hZ
  have h01 : (0 : Fin 2) ∈ Z → (1 : Fin 2) ∈ Z := fun h0 => by
    obtain ⟨k, hk, hα⟩ := @hprod 1 ⟨0, h0, by rw [petriNet_output]; simp [G]⟩
    rw [petriNet_input] at hα
    fin_cases k <;> simp_all [G]
  have h10 : (1 : Fin 2) ∈ Z → (0 : Fin 2) ∈ Z := fun h1 => by
    obtain ⟨k, hk, hα⟩ := @hprod 0 ⟨1, h1, by rw [petriNet_output]; simp [G]⟩
    rw [petriNet_input] at hα
    fin_cases k <;> simp_all [G]
  have h0 : (0 : Fin 2) ∈ Z := by
    fin_cases i
    · exact hi
    · exact h10 hi
  ext k
  fin_cases k <;> simp [h0, h01 h0]

-- No class with a positive point has boundary equilibria; in particular `(1, 0)` is not an
-- equilibrium.
example : G.f ![1, 0] ≠ 0 := by
  have h := noBoundaryEquilibria_of_siphons admissible
    (fun x hx j hj => by
      fin_cases j
      · simpa [G] using hj 0 (by simp [G])
      · simpa [G] using hj 1 (by simp [G]))
    rowReduced (fun Z hZ => ⟨fun _ => 1, fun _ => zero_le_one, ⟨0, one_pos⟩,
      fun j => by fin_cases j <;> simp [N_eq, Fin.sum_univ_two],
      fun i _ => by rw [siphon_eq hZ.1]; exact Set.mem_univ i⟩)
  refine h ![1] ⟨![1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num, ?_⟩ ![1, 0]
    ⟨fun i => by fin_cases i <;> norm_num, ?_⟩ ⟨1, rfl⟩
  · ext i
    fin_cases i
    simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · ext i
    fin_cases i
    simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end DomainsTest.Biology.Biophysics.MultistationarityPositiveParameterization
