/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Combinatorics.Optimization.GoemansWilliamson

open Finset
open scoped BigOperators

open Real

private abbrev V := Fin 5
private def edge (i j : V) : Bool := i+1 == j || j+1 == i
private def weight (i j : V) : ℝ := if edge i j then 1 else 0
private def cut (S : Finset V) : ℕ :=
  ∑ p ∈ pairs V, if (p.1 ∈ S ↔ p.2 ∈ S) then 0 else if edge p.1 p.2 then 1 else 0
private lemma cast_cut (S : Finset V) : cutWeight weight S = (cut S : ℝ) := by
  unfold cutWeight cut weight
  push_cast
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> norm_num

private noncomputable def angle (i : V) := (i.val : ℝ) * (4 * π / 5)
private noncomputable def vec (i : V) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![cos (angle i), sin (angle i)]
private lemma gram (i j : V) : inner ℝ (vec i) (vec j) = cos (angle i - angle j) := by
  simp [vec, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, cos_sub, mul_comm]
private lemma norms (i : V) : ‖vec i‖ = 1 := by
  have e := gram i i
  rw [real_inner_self_eq_norm_sq, sub_self, cos_zero] at e
  nlinarith [norm_nonneg (vec i)]
private lemma neighbor_inner (i j : V) (h : edge i j = true) :
    inner ℝ (vec i) (vec j) = cos (4 * π / 5) := by
  rw [gram]
  have wrap : cos (4 * (4 * π / 5)) = cos (4 * π / 5) := by
    rw [show 4 * (4 * π / 5) = -(4 * π / 5) + 2 * (2 * π) by ring]
    rw [show 2*(2*π) = 2*π + 2*π by ring, ← add_assoc, cos_add_two_pi, cos_add_two_pi, cos_neg]
  have step (a : V) : cos (angle a - angle (a+1)) = cos (4 * π / 5) := by
    have diff : angle a - angle (a+1) =
        if a = 4 then 4 * (4 * π / 5) else -(4 * π / 5) := by
      fin_cases a <;> norm_num [angle, Fin.isValue] <;> ring
    rw [diff]; split_ifs
    · exact wrap
    · exact cos_neg _
  have adj : i+1 = j ∨ j+1 = i := by simpa [edge] using h
  rcases adj with e | e
  · subst j; exact step i
  · subst i; rw [show angle (j+1) - angle j = -(angle j - angle (j+1)) by ring, cos_neg]
    exact step j

/-- **Five-cycle MAX-CUT gap.** With value normalized by the five edges, the largest cut of
the five-cycle has value $4/5$, but a feasible matrix for the semidefinite relaxation has value
$(5+\sqrt5)/8>4/5$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §11.7, Example 11.73, p. 366, gives the cut optimum and the planar
witness. Exercise 11.32, p. 379, asks for the SDP lower bound and gives its exact radical
form. Feasibility and the strict gap are proved here, not optimality of the SDP certificate. -/
theorem five_cycle_max_cut_gap :
    let w := fun i j : Fin 5 => if i+1 = j ∨ j+1 = i then (1 : ℝ) else 0
    IsGreatest (Set.range fun S : Finset (Fin 5) => cutWeight w S / 5) (4/5) ∧
      ∃ Y : Matrix (Fin 5) (Fin 5) ℝ, SDPFeasible Y ∧ sdpObjective w Y / 5 = (5 + √5) / 8 ∧
        (4/5 : ℝ) < (5 + √5) / 8 := by
  intro w
  have ew : w = weight := by funext i j; simp [w, weight, edge]
  rw [ew]
  refine ⟨⟨⟨{0,2}, ?_⟩, ?_⟩, Matrix.gram ℝ vec, (sdpFeasible_gram weight norms).1, ?_, ?_⟩
  · change cutWeight weight {0,2} / 5 = 4/5
    rw [cast_cut, show cut {0,2} = 4 by decide]; norm_num
  · rintro z ⟨S, rfl⟩
    have h := (show ∀ S : Finset V, cut S ≤ 4 by decide) S
    change cutWeight weight S / 5 ≤ 4/5
    rw [cast_cut]; gcongr; exact_mod_cast h
  · rw [(sdpFeasible_gram weight norms).2, vectorObjective]
    have term (p : V × V) : weight p.1 p.2 * (1 - inner ℝ (vec p.1) (vec p.2)) / 2 =
        (if edge p.1 p.2 then (1:ℝ) else 0) * ((1 - cos (4*π/5)) / 2) := by
      cases h : edge p.1 p.2 with
      | false => simp [weight, h]
      | true => simp [weight, h, neighbor_inner _ _ h]
    simp_rw [term]
    rw [← sum_mul, sum_boole,
      show ((pairs V).filter fun p => edge p.1 p.2 = true).card = 5 by decide,
      show 4*π/5 = π - π/5 by ring, cos_sub, cos_pi, sin_pi, cos_pi_div_five]
    push_cast; ring
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]

end MathlibExt.Combinatorics.Optimization.GoemansWilliamson
