/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MaximumEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open SimpleGraph Finset
open Domains.Chemistry.SpectralMolecularGraphTheory (graphEnergy)

-- The complement of the folded 5-cube (the 5-regular Clebsch convention).
-- Encode an antipodal class by the representative whose fifth bit is zero.
-- The five folded-cube moves have XOR masks 1,2,4,8,15; all other nonzero
-- masks give the ten neighbors in the complement.
private abbrev clebschCompl := fromRel (fun i j : Fin 16 =>
  (i.val ^^^ j.val) ∉ ({1, 2, 4, 8, 15} : Finset ℕ))

private lemma clebsch_params : clebschCompl.IsSRGWith 16 10 6 6 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact (by decide +kernel : ∀ i, clebschCompl.degree i = 10)
  · exact (by decide +kernel : ∀ i j, clebschCompl.Adj i j →
      Fintype.card (clebschCompl.commonNeighbors i j) = 6)
  · intro i j ne notAdj
    exact (by decide +kernel : ∀ i j, i ≠ j → ¬clebschCompl.Adj i j →
      Fintype.card (clebschCompl.commonNeighbors i j) = 6) i j ne notAdj

example : graphEnergy clebschCompl = 40 := by
  have eq := clebschCompl.adjacencyEnergy_eq_koolenMoulton_iff.mpr ⟨2, by decide, clebsch_params⟩
  norm_num at eq; exact eq

-- Same order and same degree do not suffice. This circulant joins offsets ±1 through ±5.
-- The adjacent vertices 0 and 1 have eight common neighbors rather than six.
private abbrev circleTen := fromRel (fun i j : Fin 16 => (j - i).val ≤ 5)
example : (∀ i, circleTen.degree i = 10) ∧ graphEnergy circleTen < 40 := by
  refine ⟨by decide +kernel, ?_⟩
  have bound := circleTen.adjacencyEnergy_le_koolenMoulton
  have root : Real.sqrt 16 = 4 := by norm_num
  norm_num [root] at bound
  apply lt_of_le_of_ne bound; intro eq
  have hit : graphEnergy circleTen = (Fintype.card (Fin 16) : ℝ) *
      (1 + Real.sqrt (Fintype.card (Fin 16))) / 2 := by norm_num [eq, root]
  obtain ⟨t, _, h⟩ := circleTen.adjacencyEnergy_eq_koolenMoulton_iff.mp hit
  have n := h.card; change 16 = 4*t^2 at n
  have two : t = 2 := by
    by_contra! bad; rcases lt_or_gt_of_ne bad with low | high <;> nlinarith
  subst t
  have c := h.of_adj 0 1 (by decide)
  exact (by decide +kernel : Fintype.card (circleTen.commonNeighbors 0 1) ≠ 2^2+2) c

-- At t=1 the complete graph qualifies: the nonedge condition is vacuous.
example : graphEnergy (⊤ : SimpleGraph (Fin 4)) = 6 := by
  have s : (⊤ : SimpleGraph (Fin 4)).IsSRGWith 4 3 2 2 := by
    refine ⟨rfl, (by decide : ∀ i : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree i = 3), ?_, ?_⟩
    · intro i j adj; simpa using card_commonNeighbors_top adj.ne
    · intro i j ne notAdj; exact (notAdj ne).elim
  have eq := (⊤ : SimpleGraph (Fin 4)).adjacencyEnergy_eq_koolenMoulton_iff.mpr ⟨1, by decide, s⟩
  norm_num at eq; exact eq

-- The empty sum is already maximal on zero vertices.
example : graphEnergy (⊥ : SimpleGraph (Fin 0)) = 0 := by
  simp [graphEnergy]

-- On the four-vertex star, the three leaves contribute 48 to the sum of squared
-- degree deviations. Without evaluating its eigenvalues this improves the bound 6 to 5.
private abbrev claw := fromRel (fun i _ : Fin 4 => i = 0)
example : graphEnergy claw ≤ 5 := by
  have deg : ∀ i : Fin 4, claw.degree i = if i = 0 then 3 else 1 := by decide +kernel
  have h := claw.adjacencyEnergy_degree_deviation
  norm_num [Fin.sum_univ_succ, deg] at h
  linarith
