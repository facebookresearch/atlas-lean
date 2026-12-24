/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset IncidenceAlgebra
open scoped BigOperators

/-- **A lower cube design determines a unique supported interpolant and its sharp error gain.**
Identify zero-one vectors with their sets of ones. Let $D$ be any downward-closed family of
sites; use the same family of squarefree monomials. Möbius inversion gives their unique
coefficients from the site values. At any set $T$ the evaluation weight of site $U$ is the
sum of $\mu(U,S)$ over design monomials $S\subseteq T$. Summing the absolute weights gives
the attained worst absolute extrapolation error for data errors of size at most one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.9(a–b), pp. 35–36, asks for a unique multilinear
representation in zero-one coordinates on the full cube. For arbitrary downward-closed finite
designs, the supported interpolant, its exact pointwise extrapolation weights, and their
attained absolute-error amplification are proved here. -/
theorem lower_cube_interpolation {n : ℕ} (D : Finset (Finset (Fin n)))
    (lower : ∀ S ∈ D, ∀ U, U ⊆ S → U ∈ D) :
    let C := fun (g : Finset (Fin n) → ℝ) S => ∑ U∈Iic S,mu ℝ U S*g U
    let E := fun (c : Finset (Fin n) → ℝ) T => ∑ S∈D with S⊆T,c S
    let W := fun T U => ∑ S∈D with S⊆T,mu ℝ U S
    (∀ g,∀ S∈D,E (C g) S=g S) ∧
      (∀ c g,(∀ S∈D,E c S=g S) ↔ ∀ S∈D,c S=C g S) ∧
      (∀ g T,E (C g) T=∑ U∈D,W T U*g U) ∧
      ∀ T,IsGreatest {r : ℝ | ∃ g : Finset (Fin n) → ℝ,(∀ U∈D,|g U|≤1) ∧ |E (C g) T|=r}
        (∑ U∈D,|W T U|) := by
  classical
  intro C E W
  have cut S (hs : S∈D) : D.filter (fun U => U⊆S)=Iic S := by
    ext U; simp only [mem_filter,mem_Iic]; exact ⟨And.right,fun h => ⟨lower S hs U h,h⟩⟩
  have coeff g S (hs : S∈D) : C g S=∑ U∈D,mu ℝ U S*g U := by
    dsimp only [C]; rw [←cut S hs]; apply sum_subset (filter_subset ..); intro U h notin
    have ne : ¬U≤S := fun h' => notin (mem_filter.mpr ⟨h,h'⟩)
    rw [apply_eq_zero_of_not_le ne,zero_mul]
  have row g T : E (C g) T=∑ U∈D,W T U*g U := by
    dsimp only [E,W]; rw [sum_congr rfl (fun S h => coeff g S (mem_filter.mp h).1),sum_comm]
    simp only [sum_mul]
  have obs g S (hs : S∈D) : E (C g) S=g S := by
    rw [row]; have kernel U : W S U=if U=S then 1 else 0 := by
      dsimp only [W]; rw [cut S hs,←sum_Icc_mu_right (𝕜 := ℝ) U S]
      symm; apply sum_subset (fun T h => mem_Iic.mpr (mem_Icc.mp h).2)
      intro T ht outside
      exact apply_eq_zero_of_not_le (fun le => outside (mem_Icc.mpr ⟨le,mem_Iic.mp ht⟩)) _
    simp_rw [kernel,ite_mul,one_mul,zero_mul]; simp [hs]
  refine ⟨obs,?_,row,?_⟩
  · intro c g; constructor
    · intro eq S hs
      let F := fun U : Finset (Fin n) => ∑ V∈Iic U,c V
      have atU U (hu : U∈D) : F U=g U := by simpa only [F,E,cut U hu] using eq U hu
      rw [moebius_inversion_bot c F (fun _ => rfl) S]; apply sum_congr rfl; intro U hu
      rw [atU U (lower S hs U (mem_Iic.mp hu))]
    · intro eq S hs; rw [←obs g S hs]; apply sum_congr rfl; intro U h
      exact eq U (mem_filter.mp h).1
  · intro T; let sign := fun U => if W T U<0 then (-1:ℝ) else 1
    refine ⟨⟨sign,fun U _ => by dsimp only [sign]; split_ifs <;> norm_num,?_⟩,?_⟩
    · rw [row]; have cell U : W T U*sign U=|W T U| := by
        dsimp only [sign]; split_ifs with lt <;> simp [abs_of_neg,abs_of_nonneg,lt,le_of_not_gt]
      simp_rw [cell]; exact abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    · rintro _ ⟨g,bd,rfl⟩; rw [row]; apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum; intro U h; rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (bd U h) (abs_nonneg (W T U))

end BooleanCube
