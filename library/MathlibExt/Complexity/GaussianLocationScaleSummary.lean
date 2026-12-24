/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Two contrasts classify lossless summaries for Gaussian location and scale.**
Independent readings have common mean $m$ and variances $s v_i$ with known $v_i>0$ and
unknown $s>0$. Two data vectors have the same parameter likelihood ratios exactly when
their precision-weighted sums and sums of squares both agree. Relative to $(0,1)$, the
contrasts $(1,1)$ and $(0,2)$ already characterize this equivalence. A real linear summary
preserves all the likelihood ratios exactly when it is injective.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the Gaussian density. The exact data
equivalence for all shared-location and shared-scale likelihood ratios with known relative
variances, and the obstruction to noninjective linear compression, are proved here. -/
theorem gaussian_location_scale_summary {I : Type*} [Fintype I] (v : I → ℝ) (pos : ∀ i, 0 < v i) :
    let S := fun x : I → ℝ => ∑ i,x i/v i
    let Q := fun x : I → ℝ => ∑ i,(x i)^2/v i
    let L := fun m s (x : I → ℝ) => -(Fintype.card I:ℝ)*log s/2-(∑ i,(x i-m)^2/v i)/(2*s)
    let contrast := fun m s x => L m s x-L 0 1 x
    let same := fun x y => ∀ m s : ℝ,0<s → contrast m s x=contrast m s y
    (∀ x y,same x y ↔ S x=S y ∧ Q x=Q y) ∧
      (∀ x y,same x y ↔ contrast 1 1 x=contrast 1 1 y ∧ contrast 0 2 x=contrast 0 2 y) ∧
      ∀ k : ℕ,∀ A : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ),
        (∀ x y,A x=A y → same x y) ↔ Function.Injective A := by
  classical
  intro S Q L contrast same
  let P := ∑ i,(v i)⁻¹
  have expand m x : (∑ i,(x i-m)^2/v i)=Q x-2*m*S x+m^2*P := by
    have term i : (x i-m)^2/v i=(x i)^2/v i-2*m*(x i/v i)+m^2*(v i)⁻¹ := by ring
    simp_rw [term,sum_add_distrib,sum_sub_distrib,←mul_sum]; rfl
  have form m s x : contrast m s x=
      -(Fintype.card I:ℝ)*log s/2-(Q x-2*m*S x+m^2*P)/(2*s)+Q x/2 := by
    dsimp only [contrast,L]; simp_rw [expand]; simp
  have both x y : (contrast 1 1 x=contrast 1 1 y ∧ contrast 0 2 x=contrast 0 2 y)
      ↔ S x=S y ∧ Q x=Q y := by
    simp_rw [form]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]
  have eq x y : same x y ↔ S x=S y ∧ Q x=Q y := by
    constructor
    · intro all; exact (both _ _).mp ⟨all 1 1 one_pos,all 0 2 (by norm_num)⟩
    · rintro ⟨a,b⟩ m s _; rw [form,form,a,b]
  refine ⟨eq,fun x y => (eq x y).trans (both x y).symm,?_⟩; intro k A; constructor
  · intro sufficient; apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro x zero
    have h := ((eq x 0).mp (sufficient x 0 (by rw [zero,map_zero]))).2
    have q0 : Q 0=0 := by simp [Q]
    rw [q0] at h
    funext i
    have coord := (sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg (sq_nonneg _) (pos i).le)).mp
      h i (mem_univ _)
    have sq := (div_eq_zero_iff.mp coord).resolve_right (pos i).ne'
    change x i=0; nlinarith only [sq]
  · intro inj x y h; exact inj h ▸ fun _ _ _ => rfl

end MathlibExt.Probability
