/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.IharaBass
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open SimpleGraph Matrix Polynomial

-- The triangle 123 has a pendant edge 01. With n=m the excess factors disappear,
-- but the four unequal degrees must still be used: 1,3,2,2 in this order.
private abbrev twig := fromRel (fun i j : Fin 4 => (i ≠ 0 ∧ j ≠ 0) ∨ (i = 0 ∧ j = 1))

private lemma twig_det {R : Type*} [CommRing R] (t u : R) :
    (t • 1 - u • twig.nonbacktrackingMatrix R).det = t ^ 2 * (t ^ 3 - u ^ 3) ^ 2 := by
  have size : twig.edgeFinset.card = 4 := by decide +kernel
  have deg : ∀ i, twig.degree i = ![1, 3, 2, 2] i := by decide +kernel
  have h := twig.iharaBass_homogeneous t u
  dsimp only at h; rw [size, Fintype.card_fin] at h
  simp only [Nat.sub_self, pow_zero, one_mul] at h
  rw [h]
  let a := -(t * u); let b := t ^ 2 + u ^ 2
  let M : Matrix (Fin 4) (Fin 4) R :=
    !![t ^ 2, a, 0, 0; a, t ^ 2 + 2 * u ^ 2, a, a; 0, a, b, a; 0, a, a, b]
  have eq : (t ^ 2 - u ^ 2) • 1 - (t * u) • twig.adjMatrix R + u ^ 2 • twig.degMatrix R = M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [adjMatrix_apply, degMatrix, diagonal_apply, one_apply, M, a, b, deg,
        fromRel_adj, smul_eq_mul] <;> ring
  have idx : (1 : Fin 4).succAbove 2 = 3 := by decide
  rw [eq, det_succ_row_zero]
  simp [M, det_fin_three, Fin.sum_univ_succ, a, b, submatrix_apply, idx]; ring

example (u : ℤ) : (1 - u • twig.nonbacktrackingMatrix ℤ).det = (1 - u ^ 3) ^ 2 := by
  simpa using twig_det (1 : ℤ) u

example (t : ℚ) : (twig.nonbacktrackingMatrix ℚ).charpoly.eval t = t ^ 2 * (t ^ 3 - 1) ^ 2 := by
  rw [eval_charpoly]
  simpa only [scalar_apply, ← smul_one_eq_diagonal, one_smul, one_pow] using twig_det t (1 : ℚ)

-- Immediate reversal is impossible even at a degree-one vertex, while the next
-- dart from the triangle into the pendant edge is a legitimate terminal step.
example : let intoLeaf : twig.Dart := ⟨(1, 0), by decide⟩
    let intoHub : twig.Dart := ⟨(2, 1), by decide⟩
    (∀ d, twig.nonbacktrackingMatrix ℤ intoLeaf d = 0) ∧
      twig.nonbacktrackingMatrix ℤ intoHub intoLeaf = 1 ∧
      twig.nonbacktrackingMatrix ℤ intoHub intoHub.symm = 0 := by decide +kernel

-- On the single-edge tree, B is zero and det(I-uB)=1, not zero at u=1. The
-- two-vertex determinant is 1-u², on the opposite side of the excess factor.
private abbrev singleEdge := (⊤ : SimpleGraph (Fin 2))
example (u : ZMod 8) : (1 - u • singleEdge.nonbacktrackingMatrix (ZMod 8)).det = 1 ∧
    (1 - u • singleEdge.adjMatrix (ZMod 8) + u ^ 2 • (singleEdge.degMatrix (ZMod 8) - 1)).det =
      1 - u ^ 2 := by
  have zero : singleEdge.nonbacktrackingMatrix (ZMod 8) = 0 := by
    have impossible : ∀ d e : singleEdge.Dart, ¬(d.snd = e.fst ∧ d.symm ≠ e) := by decide +kernel
    ext d e; simp [nonbacktrackingMatrix, DartAdj, impossible]
  have dd : (1 - u • singleEdge.nonbacktrackingMatrix (ZMod 8)).det = 1 := by rw [zero]; simp
  refine ⟨dd, ?_⟩
  have h := singleEdge.iharaBass_det u
  rw [dd, show singleEdge.edgeFinset.card = 1 by decide +kernel, Fintype.card_fin] at h
  simpa using h.symm

-- Over Q, the regular graph K₄ has the nonexceptional dart eigenvalue 2, which
-- corresponds to vertex eigenvalue 3. Lift the constant vertex vector of value
-- 3: every directed edge then receives value 1.
private abbrev K := (⊤ : SimpleGraph (Fin 4))
example : ∃ x : LinearMap.ker (toLin'
    (((2 : ℚ) ^ 2 - 1) • 1 - (2 : ℚ) • K.adjMatrix ℚ + K.degMatrix ℚ)),
    (∀ v, x.val v = 3) ∧
      ∀ d, ((K.iharaBassKernelEquiv (2 : ℚ) (by norm_num)).symm x).val d = 1 := by
  have vec : (fun _ : Fin 4 => (3 : ℚ)) ∈ LinearMap.ker (toLin'
      (((2 : ℚ) ^ 2 - 1) • 1 - (2 : ℚ) • K.adjMatrix ℚ + K.degMatrix ℚ)) := by
    apply _root_.funext; intro v; fin_cases v <;> decide +kernel
  refine ⟨⟨_, vec⟩, fun _ => rfl, fun d => ?_⟩
  rw [iharaBassKernelEquiv_symm_apply]; norm_num

-- Modulo 8 at u = 3, the factor 1-u² vanishes, but the uncancelled dart
-- determinant of the pendant-triangle graph is still 4.
example : (1 - (3 : ZMod 8) • twig.nonbacktrackingMatrix (ZMod 8)).det = 4 := by
  have h := twig_det (1 : ZMod 8) 3
  rw [one_smul] at h; exact h.trans (by decide +kernel)

-- This graph has positive edge excess, 6-4=2. At u=1 the dart determinant
-- vanishes regardless of the value of the remaining vertex determinant.
example : (1 - K.nonbacktrackingMatrix ℤ).det = 0 := by
  have h := K.iharaBass_det (1 : ℤ)
  rw [show K.edgeFinset.card = 6 by decide +kernel, Fintype.card_fin] at h
  simpa using h

-- Empty matrices have determinant one. Isolated vertices do not require a
-- minimum-degree hypothesis in the polynomial identity.
example {R : Type*} [CommRing R] (u : R) :
    (1 - u • (⊥ : SimpleGraph (Fin 3)).nonbacktrackingMatrix R).det = 1 := by
  let G := (⊥ : SimpleGraph (Fin 3))
  let : IsEmpty G.Dart := ⟨fun d => d.adj⟩
  exact Matrix.det_isEmpty

-- Modulo 15 at u = 2, 1-u² is nonzero but annihilates 5. Simply cancelling
-- powers of that factor after specialization would not justify this value.
example : ((1 : ZMod 15) - 2 ^ 2) ≠ 0 ∧ ((1 : ZMod 15) - 2 ^ 2) * 5 = 0 ∧
    (1 - (2 : ZMod 15) • twig.nonbacktrackingMatrix (ZMod 15)).det = 4 := by
  refine ⟨by decide, by decide, ?_⟩
  have h := twig_det (1 : ZMod 15) 2
  rw [one_smul] at h; exact h.trans (by decide +kernel)

-- At t = 0 on the irregular graph the vertex kernel contains the leaf coordinate. The
-- lifted vector distinguishes the two directions of the leaf edge, not just its endpoints.
example : ∃ x : LinearMap.ker (toLin'
    (((0 : ℚ) ^ 2 - 1) • 1 - (0 : ℚ) • twig.adjMatrix ℚ + twig.degMatrix ℚ)),
    ∀ d, ((twig.iharaBassKernelEquiv (0 : ℚ) (by norm_num)).symm x).val d =
      if d.fst = 0 then 1 else 0 := by
  let f : Fin 4 → ℚ := fun v => if v = 0 then 1 else 0
  have hf : f ∈ LinearMap.ker (toLin'
      (((0 : ℚ) ^ 2 - 1) • 1 - (0 : ℚ) • twig.adjMatrix ℚ + twig.degMatrix ℚ)) := by
    apply _root_.funext; intro v; fin_cases v <;> decide +kernel
  refine ⟨⟨f, hf⟩, fun d => ?_⟩
  rw [iharaBassKernelEquiv_symm_apply]; simp [f]
