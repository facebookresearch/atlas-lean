/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FluxCoupling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for flux coupling relations and the kernel test

The networks `!![1, -1]` and `!![1, -1, 0]`, each with all reactions
irreversible, exercise the kernel test for full coupling: a coupled pair in
both directions of the equivalence, and an uncoupled pair in both directions.
The network `!![1, -1]` with only reaction `0` irreversible exercises the
coupled case with a mix of reversible and irreversible reactions, in both
directions. The last examples exercise directional coupling, partial coupling
and an uncoupling witness on the networks `!![1, -1]` and `!![1, -1, 0]`.

Sources: A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool
for the computation of flux coupling in genome-scale metabolic networks", BMC
Bioinformatics 13 (2012) 57, Eq. (1), Definitions 1–2 and Lemma 1,
https://doi.org/10.1186/1471-2105-13-57; A. P. Burgard, E. V. Nikolaev,
C. H. Schilling and C. D. Maranas, "Flux coupling analysis of genome-scale
metabolic network reconstructions", Genome Research 14 (2004) 301–312,
https://doi.org/10.1101/gr.1926504.
-/

namespace DomainsTest.Biology.FluxCoupling

open WantedExt.Biology.FluxCouplingWanted

private def netA : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

private def irrA : Finset (Fin 2) := Finset.univ

private theorem mem_coneA : (fun _ => (1 : ℝ)) ∈ fluxCone netA irrA := by
  refine ⟨?_, ?_⟩
  · ext k
    fin_cases k
    simp [netA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro i _
    norm_num

private theorem noBlockedA : ∀ k, ¬IsBlocked netA irrA k := by
  intro k hblocked
  have hcon := hblocked (fun _ => 1) mem_coneA
  exact one_ne_zero hcon

private theorem kernelRelA : ∃ lam : ℝ, lam ≠ 0 ∧
    ∀ v ∈ LinearMap.ker netA.mulVecLin, v 0 = lam * v 1 := by
  refine ⟨1, by norm_num, ?_⟩
  intro v hv
  have hSv : netA.mulVec v = 0 := by
    have e := LinearMap.mem_ker.mp hv
    rwa [Matrix.mulVecLin_apply] at e
  have h01 : v 0 = v 1 := by
    have h0 := congrFun hSv 0
    simp [netA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    linarith
  rw [h01, one_mul]

private theorem coupledA : FullyCoupled netA irrA 0 1 := by
  refine ⟨1, by norm_num, ?_⟩
  intro v hv
  have hSv : netA.mulVec v = 0 := hv.1
  have h10 : v 1 = v 0 := by
    have h0 := congrFun hSv 0
    simp [netA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    linarith
  rw [h10, one_mul]

example : ∃ lam : ℝ, lam ≠ 0 ∧
    ∀ v ∈ LinearMap.ker netA.mulVecLin, v 0 = lam * v 1 :=
  (fullyCoupled_iff_kernel 1 2 netA irrA 0 1 noBlockedA).mp coupledA

example : FullyCoupled netA irrA 0 1 :=
  (fullyCoupled_iff_kernel 1 2 netA irrA 0 1 noBlockedA).mpr kernelRelA

private def netC : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

private def irrC : Finset (Fin 2) := {0}

private theorem mem_coneC : (fun _ => (1 : ℝ)) ∈ fluxCone netC irrC := by
  refine ⟨?_, ?_⟩
  · ext k
    fin_cases k
    simp [netC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro i hi
    simp only [irrC, Finset.mem_singleton] at hi
    subst hi
    norm_num

private theorem noBlockedC : ∀ k, ¬IsBlocked netC irrC k := by
  intro k hblocked
  have hcon := hblocked (fun _ => 1) mem_coneC
  exact one_ne_zero hcon

private theorem coupledC : FullyCoupled netC irrC 0 1 := by
  refine ⟨1, by norm_num, ?_⟩
  intro v hv
  have hSv : netC.mulVec v = 0 := hv.1
  have h10 : v 1 = v 0 := by
    have h0 := congrFun hSv 0
    simp [netC, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    linarith
  rw [h10, one_mul]

private theorem kernelRelC : ∃ lam : ℝ, lam ≠ 0 ∧
    ∀ v ∈ LinearMap.ker netC.mulVecLin, v 0 = lam * v 1 := by
  refine ⟨1, by norm_num, ?_⟩
  intro v hv
  have hSv : netC.mulVec v = 0 := by
    have e := LinearMap.mem_ker.mp hv
    rwa [Matrix.mulVecLin_apply] at e
  have h01 : v 0 = v 1 := by
    have h0 := congrFun hSv 0
    simp [netC, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    linarith
  rw [h01, one_mul]

example : ∃ lam : ℝ, lam ≠ 0 ∧
    ∀ v ∈ LinearMap.ker netC.mulVecLin, v 0 = lam * v 1 :=
  (fullyCoupled_iff_kernel 1 2 netC irrC 0 1 noBlockedC).mp coupledC

example : FullyCoupled netC irrC 0 1 :=
  (fullyCoupled_iff_kernel 1 2 netC irrC 0 1 noBlockedC).mpr kernelRelC

private def netB : Matrix (Fin 1) (Fin 3) ℝ := !![1, -1, 0]

private def irrB : Finset (Fin 3) := Finset.univ

private def w01 : Fin 3 → ℝ := ![1, 1, 0]

private def w2 : Fin 3 → ℝ := ![0, 0, 1]

private theorem mulVec_w01 : netB.mulVec w01 = 0 := by
  ext k
  fin_cases k
  simp [netB, w01, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem mulVec_w2 : netB.mulVec w2 = 0 := by
  ext k
  fin_cases k
  simp [netB, w2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem mem_w01 : w01 ∈ fluxCone netB irrB := by
  refine ⟨mulVec_w01, ?_⟩
  intro i _
  fin_cases i <;> norm_num [w01]

private theorem mem_w2 : w2 ∈ fluxCone netB irrB := by
  refine ⟨mulVec_w2, ?_⟩
  intro i _
  fin_cases i <;> norm_num [w2]

private theorem noBlockedB : ∀ k, ¬IsBlocked netB irrB k := by
  intro k
  fin_cases k
  · intro hblocked
    have hcon := hblocked w01 mem_w01
    norm_num [w01] at hcon
  · intro hblocked
    have hcon := hblocked w01 mem_w01
    norm_num [w01] at hcon
  · intro hblocked
    have hcon := hblocked w2 mem_w2
    norm_num [w2] at hcon

private theorem notKernelB : ¬∃ lam : ℝ, lam ≠ 0 ∧
    ∀ v ∈ LinearMap.ker netB.mulVecLin, v 0 = lam * v 2 := by
  rintro ⟨lam, hlam0, hlam⟩
  have hmem : w2 ∈ LinearMap.ker netB.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact mulVec_w2
  have hcon := hlam w2 hmem
  simp [w2] at hcon
  exact hlam0 hcon.symm

private theorem notCoupledB : ¬FullyCoupled netB irrB 0 2 := by
  rintro ⟨lam, hlam0, hlam⟩
  have hcon := hlam w01 mem_w01
  simp [w01] at hcon
  exact hlam0 hcon.symm

example : ¬FullyCoupled netB irrB 0 2 :=
  mt (fullyCoupled_iff_kernel 1 3 netB irrB 0 2 noBlockedB).mp notKernelB

example : ¬∃ lam : ℝ, lam ≠ 0 ∧
    ∀ v ∈ LinearMap.ker netB.mulVecLin, v 0 = lam * v 2 :=
  mt (fullyCoupled_iff_kernel 1 3 netB irrB 0 2 noBlockedB).mpr notCoupledB

-- In `netA` every steady state has `v 0 = v 1`, so reaction `0` is directionally and partially
-- coupled to reaction `1`.
example : DirectionalCoupling netA irrA 0 1 := by
  intro v hv h0
  have hS := congrFun hv.1 0
  simp [netA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hS
  linarith

example : PartialCoupling netA irrA 0 1 := by
  intro v hv
  have hS := congrFun hv.1 0
  simp [netA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hS
  constructor <;> intro h <;> linarith

-- In `netB` the steady state `w2` vanishes at reaction `0` and not at reaction `2`.
example : UncouplingWitness netB irrB 0 2 :=
  ⟨w2, mem_w2, by norm_num [w2], by norm_num [w2]⟩

end DomainsTest.Biology.FluxCoupling
