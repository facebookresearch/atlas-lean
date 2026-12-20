/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The Gram matrices of flip half-differences of tables of mean square one are exactly those of
random subset indicators.**
For every real table $f$, the half-differences $(f(x) - f(x^{\oplus i}))/2$ have Gram matrix
with $(i, j)$ entry $\sum_{S \ni i, j} \hat f(S)^2$. For every probability vector $p$ on the
subsets of the coordinates, the table $\sum_S \sqrt{p_S}\,\chi_S$ has mean square one, and its
Gram matrix has $(i, j)$ entry $\sum_{S \ni i, j} p_S$. A matrix is the Gram matrix of the
half-differences of some table of mean square one if and only if it has the form
$(\sum_{S \ni i, j} p_S)_{i,j}$ for some probability vector $p$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition. Proposition 2.26, p. 49, expands the half-difference
$(f(x) - f(x^{\oplus i}))/2$ as $\sum_{S \ni i} \hat f(S)\,\chi_S$ and identifies its mean
square with the influence of coordinate $i$; with Theorem 2.20, p. 48, which writes that influence
as $\sum_{S \ni i} \hat f(S)^2$, this gives the diagonal entries of the first identity.
Proposition 2.37, p. 51, expresses the cube Laplacian in terms of single-coordinate flips and
Walsh degrees. The off-diagonal entries and the converse realization are proved here. -/
theorem cube_flip_gram_realization {n : ℕ} :
    let D := fun (f : BoolCube n → ℝ) i x => (f x-f (flipCoord x i))/2
    let G := fun f (i j : Fin n) => 𝔼 x,D f i x*D f j x
    let mix := fun (p : Finset (Fin n) → ℝ) (i j : Fin n) => ∑ S with i∈S ∧ j∈S,p S
    let table := fun (p : Finset (Fin n) → ℝ) x => ∑ S,Real.sqrt (p S)*cubeChi n S x
    (∀ f,G f=mix (fun S => boolFourierCoeff n f S^2)) ∧
      (∀ p,(∀ S,0≤p S) → (∑ S,p S)=1 → (𝔼 x,table p x^2)=1 ∧ G (table p)=mix p) ∧
      ∀ M,(∃ f,(𝔼 x,f x^2)=1 ∧ G f=M) ↔ (∃ p,(∀ S,0≤p S) ∧ (∑ S,p S)=1 ∧ mix p=M) := by
  classical
  intro D G mix table
  have cf f i S : boolFourierCoeff n (D f i) S=if i∈S then boolFourierCoeff n f S else 0 := by
    have e x : D f i x=∑ T,(if i∈T then boolFourierCoeff n f T else 0)*cubeChi n T x := by
      dsimp only [D]; rw [←sum_boolFourierCoeff_mul_cubeChi f x,
        ←sum_boolFourierCoeff_mul_cubeChi f (flipCoord x i),←sum_sub_distrib,sum_div]
      apply sum_congr rfl; intro T _; rw [cubeChi_flipCoord]; split_ifs <;> ring
    rw [funext e,boolFourierCoeff_sum_mul_cubeChi]
  have gram f : G f=mix (fun S => boolFourierCoeff n f S^2) := by
    funext i j; dsimp only [G,mix]; rw [expect_mul_eq_sum_boolFourierCoeff_mul,sum_filter]
    apply sum_congr rfl; intro S _; rw [cf,cf]
    by_cases l : i∈S <;> by_cases r : j∈S <;> simp [l,r,sq]
  have en f : (𝔼 x,f x^2)=∑ S,boolFourierCoeff n f S^2 := expect_sq_eq_sum_boolFourierCoeff_sq f
  have realize p (pos : ∀ S,0≤p S) (mass : (∑ S,p S)=1) :
      (𝔼 x,table p x^2)=1 ∧ G (table p)=mix p := by
    have co S : boolFourierCoeff n (table p) S=Real.sqrt (p S) :=
      boolFourierCoeff_sum_mul_cubeChi ..
    constructor
    · rw [en]; simp_rw [co,Real.sq_sqrt (pos _)]; exact mass
    · rw [gram]; simp_rw [co,Real.sq_sqrt (pos _)]
  refine ⟨gram,realize,?_⟩; intro M; constructor
  · rintro ⟨f,unit,e⟩; exact ⟨_,fun _ => sq_nonneg _,(en f).symm.trans unit,(gram f).symm.trans e⟩
  · rintro ⟨p,hp,h1,rfl⟩; exact ⟨_,realize p hp h1⟩

end BooleanCube
