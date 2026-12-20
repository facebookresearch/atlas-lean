/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Separated singleton Walsh coefficients certify the unique registration of cube coordinates.**
For every permutation $\pi$ of the coordinates, the singleton coefficient of
$F_\pi(x)=f(x\circ\pi)$ at $\pi(i)$ equals that of $f$ at $i$.
Suppose distinct singleton coefficients of a real reference table $f$ differ by at least
$\delta>0$. If a permutation brings the table within root mean square $\delta/2$ of a measured
table, strictly, then every measured singleton has the matched reference singleton as its
unique nearest fingerprint. No second coordinate permutation can meet the same error bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.30(a), p. 39, asks how Walsh coefficients transform under
coordinate permutations. The unique recovery of a noisy coordinate registration from separated
singleton coefficients and its quantitative separation in mean square are proved here. -/
theorem walsh_coordinate_registration {n : ℕ} (f g : BoolCube n → ℝ) (δ : ℝ) (pos : 0 < δ)
    (sep : ∀ i j : Fin n,i≠j → δ≤|boolFourierCoeff n f {i}-boolFourierCoeff n f {j}|) :
    let A := fun i => boolFourierCoeff n f {i}
    let b := fun i => boolFourierCoeff n g {i}
    let F := fun (π : Equiv.Perm (Fin n)) (x : BoolCube n) => f (x ∘ π)
    let ok := fun π => (𝔼 x,(g x-F π x)^2)<(δ/2)^2
    (∀ π i,boolFourierCoeff n (F π) {π i}=A i) ∧
      (∀ π,ok π → ∀ i j,i≠j → |b (π i)-A i| < |b (π i)-A j|) ∧
      ∀ π τ,ok π → ok τ → π=τ := by
  classical
  intro A b F ok
  have singleton (π : Equiv.Perm (Fin n)) i : boolFourierCoeff n (F π) {π i}=A i := by
    dsimp only [F,A]; simp_rw [boolFourierCoeff_eq_sum_div_two_pow,cubeChi_singleton]
    congr 1
    let e : BoolCube n ≃ BoolCube n := Equiv.arrowCongr π.symm (Equiv.refl Bool)
    exact e.sum_comp (fun x => f x*cubeVal (x i))
  have matchBound π (h : ok π) i : |b (π i)-A i|<δ/2 := by
    have single := single_le_sum (fun S _ => sq_nonneg (boolFourierCoeff n (fun x => g x-F π x) S))
      (mem_univ ({π i} : Finset (Fin n)))
    rw [←expect_sq_eq_sum_boolFourierCoeff_sq,boolFourierCoeff_sub,singleton] at single
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (single.trans_lt h) (by positivity))
  have closest π (h : ok π) i j (ne : i≠j) : |b (π i)-A i| < |b (π i)-A j| := by
    have tri := abs_sub_le (A i) (b (π i)) (A j); rw [abs_sub_comm (A i) (b (π i))] at tri
    have s : δ≤|A i-A j| := sep i j ne; linarith only [tri,s,matchBound π h i]
  refine ⟨singleton,closest,?_⟩; intro π τ hp ht; apply Equiv.ext; intro i
  let j := τ.symm (π i); have eq : τ j=π i := τ.apply_symm_apply _
  by_contra bad; have ne : i≠j := fun e => bad (eq.symm.trans (congrArg τ e.symm))
  have one := closest π hp i j ne; have two := closest τ ht j i ne.symm
  rw [eq] at two; exact (lt_asymm one two)

end BooleanCube
