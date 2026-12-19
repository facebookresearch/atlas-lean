/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-!
# Spectral invariants of molecular graphs: tests

Concrete values of the spectral invariants: the coefficients of the characteristic polynomial of
the single edge $K_2$, whose characteristic polynomial is $x^2 - 1$; the eigenvalues, energy,
nullity, matching number and Coulson integrands of edgeless graphs; the real Coulson integrand at
$0$; the characteristic polynomial of an edgeless labeled graph; and the isomorphism classes of
trees on no vertices.
-/

@[expose] public section

namespace DomainsTest.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

open Domains.Chemistry.SpectralMolecularGraphTheory Matrix Polynomial

/-- The single edge on two vertices. -/
private abbrev K2 : SimpleGraph (Fin 2) := ⊤

private theorem K2_adjMatrix : K2.adjMatrix ℝ = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K2, SimpleGraph.adjMatrix_apply]

private theorem K2_charpoly : (K2.adjMatrix ℝ).charpoly = X ^ 2 - 1 := by
  rw [K2_adjMatrix, Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, sub_eq_add_neg]

/-- The characteristic polynomial of $K_2$ is $x^2 - 1$: $a_0 = 1$, $a_1 = 0$, $a_2 = -1$, and
the coefficients beyond the number of vertices are $0$. -/
private theorem K2_charpolyCoeff :
    charpolyCoeff K2 0 = 1 ∧ charpolyCoeff K2 1 = 0 ∧ charpolyCoeff K2 2 = -1 ∧
      charpolyCoeff K2 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [charpolyCoeff, Fintype.card_fin, K2_charpoly] <;>
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- The edgeless graph on two vertices. -/
private abbrev E2 : SimpleGraph (Fin 2) := ⊥

private theorem E2_adjEigenvalues : adjEigenvalues E2 = 0 :=
  ((E2.isHermitian_adjMatrix ℝ).eigenvalues_eq_zero_iff).mpr (by simp)

/-- An edgeless graph has every adjacency eigenvalue equal to $0$, so energy $0$ and nullity equal
to its number of vertices. -/
private theorem E2_energy_nullity : graphEnergy E2 = 0 ∧ nullity E2 = 2 := by
  refine ⟨?_, ?_⟩
  · simp [graphEnergy, E2_adjEigenvalues]
  · simp [nullity, E2_adjEigenvalues]

/-- An edgeless graph has matching number $0$. -/
private theorem E2_matchingNumber : matchingNumber E2 = 0 := by
  have h : {k : ℕ | ∃ M : E2.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨M, -, rfl⟩
      have hM : M.edgeSet = ∅ :=
        Set.eq_empty_of_subset_empty (fun e he => by simpa [E2] using M.edgeSet_subset he)
      simp [hM]
    · rintro rfl
      exact ⟨⊥, fun v hv => by simp at hv, by simp⟩
  simp [matchingNumber, h]

/-- The complex Coulson integrand of an edgeless graph vanishes. -/
private theorem E2_coulsonIntegrand (x : ℝ) : coulsonIntegrand E2 x = 0 := by
  simp [coulsonIntegrand, E2_adjEigenvalues]

/-- The real Coulson integrand takes the value $2m$ at $0$; for $K_2$, $m = 1$. -/
private theorem K2_coulsonRealIntegrand_zero : coulsonRealIntegrand K2 0 = 2 := by
  simp only [coulsonRealIntegrand, ↓reduceIte,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  norm_num

/-- The edgeless labeled graph on two vertices has characteristic polynomial $x^2$. -/
private theorem E2_finAdjCharpoly : finAdjCharpoly E2 = X ^ 2 := by
  unfold finAdjCharpoly
  convert Matrix.charpoly_zero (n := Fin 2) (R := ℤ) using 2
  all_goals first
    | (ext i j; simp [SimpleGraph.adjMatrix_apply])
    | simp

/-- There is no tree on no vertices, so there are no isomorphism classes of such trees, and none
with a cospectral mate. -/
private theorem treeIsoClasses_zero :
    treeIsoClasses 0 = ∅ ∧ cospectralTreeIsoClasses 0 = ∅ := by
  have h : treeIsoClasses 0 = ∅ := by
    ext C
    simp only [treeIsoClasses, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨T, hT, -⟩
    obtain ⟨v⟩ := hT.1.nonempty
    exact v.elim0
  refine ⟨h, ?_⟩
  ext C
  simp [cospectralTreeIsoClasses, h]

/-- Every class with a cospectral mate is a class of trees. -/
private theorem cospectral_subset (n : ℕ) : cospectralTreeIsoClasses n ⊆ treeIsoClasses n :=
  fun _ hC => hC.1

end DomainsTest.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants
