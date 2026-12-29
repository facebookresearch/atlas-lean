/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open scoped BigOperators
open Finset Real

/-- **Positive convolution energy is equivalent to having a real convolution square root.**
A real cube kernel $K$ has nonnegative quadratic form $\mathbb E[g(K*g)]$ for every real
score $g$ exactly when $K=H*H$ for some real score $H$, and exactly when every Walsh
coefficient $\widehat K(S)$ is nonnegative. In that case there is a unique such $H$ with
nonnegative Walsh coefficients. Every real $H$ with $H*H=K$ satisfies
$|\widehat H(S)|=\sqrt{\widehat K(S)}$ for every $S$. No positivity of $H$ in the original
cube coordinates is required.

Sources: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, gives the Walsh transform of a convolution. The
Walsh-coefficient criterion (and the step from a nonnegative form to nonnegative coefficients)
is the case $G=\mathbb F_2^n$ of Bochner's theorem for locally compact abelian groups:
H. Reiter and J. D. Stegeman, *Classical Harmonic Analysis and Locally Compact Groups* (2000),
p. 149 (not read; unverified). The equivalence with having a real convolution square root,
the uniqueness of the root with nonnegative Walsh coefficients and the formula for
$|\widehat H(S)|$ are proved here; the root need not be a probability density. -/
theorem positive_cube_convolution_roots {n : ℕ} (K : BoolCube n → ℝ) :
    let positive := ∀ g : BoolCube n → ℝ, 0 ≤ 𝔼 x, g x * boolConv K g x
    (positive ↔ ∃ H, boolConv H H = K) ∧ (positive ↔ ∀ S, 0 ≤ boolFourierCoeff n K S) ∧
      (positive → ∃! H, boolConv H H = K ∧ ∀ S, 0 ≤ boolFourierCoeff n H S) ∧
      (∀ H, boolConv H H = K → ∀ S, |boolFourierCoeff n H S| = sqrt (boolFourierCoeff n K S)) := by
  classical
  intro positive
  let c := boolFourierCoeff n K
  have spec : positive ↔ ∀ S, 0 ≤ c S := by
    constructor
    · intro pos S; have e := pos (cubeChi n S)
      rw [expect_mul_eq_sum_boolFourierCoeff_mul] at e
      simpa [boolFourierCoeff_boolConv,boolFourierCoeff_cubeChi,c] using e
    · intro nn g; rw [expect_mul_eq_sum_boolFourierCoeff_mul]
      apply sum_nonneg; intro S _; rw [boolFourierCoeff_boolConv]
      exact mul_nonneg_iff.mpr (by rcases le_total 0 (boolFourierCoeff n g S) with h|h
                                   · exact Or.inl ⟨h,mul_nonneg (nn S) h⟩
                                   · exact Or.inr ⟨h,mul_nonpos_of_nonneg_of_nonpos (nn S) h⟩)
  have sqr H (h : boolConv H H=K) S : boolFourierCoeff n H S^2=c S := by
    dsimp [c]; rw [←h,boolFourierCoeff_boolConv,pow_two]
  have absval H (h : boolConv H H=K) S : |boolFourierCoeff n H S|=sqrt (c S) := by
    rw [←sqr H h S,Real.sqrt_sq_eq_abs]
  have uniq (pos : positive) : ∃! H, boolConv H H=K ∧ ∀ S, 0 ≤ boolFourierCoeff n H S := by
    let H := fun x => ∑ S,sqrt (c S)*cubeChi n S x
    have hF S : boolFourierCoeff n H S=sqrt (c S) := boolFourierCoeff_sum_mul_cubeChi ..
    refine ⟨H,⟨?_,fun S => hF S ▸ sqrt_nonneg _⟩,?_⟩
    · apply boolFourierCoeff_injective; funext S
      rw [boolFourierCoeff_boolConv,hF,←sq,Real.sq_sqrt (spec.mp pos S)]
    · rintro G ⟨eq,nn⟩; apply boolFourierCoeff_injective; funext S
      rw [hF,←absval G eq S,abs_of_nonneg (nn S)]
  refine ⟨⟨fun h => (uniq h).exists.imp fun _ e => e.1,?_⟩,spec,uniq,absval⟩
  rintro ⟨H,h⟩; apply spec.mpr; intro S; rw [←sqr H h S]; exact sq_nonneg _

end BooleanCube
