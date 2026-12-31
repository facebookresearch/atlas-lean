/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-!
# Sign choices for solutions of a binary sextic equation

This module proves `MvPolynomial.binarySexticSignFibers`, which describes the fiber of
coordinatewise squaring on ordered homogeneous solutions $(\xi, \eta)$ of
$\eta^2 + f_2 \xi^2 = 4 f_2 f_4 - f_3^2$ in $\mathbb{R}[x, y]$ when the right-hand side is
squarefree.
-/

@[expose] public section

namespace MvPolynomial

private lemma not_isUnit_of_isHomogeneous_pos {p : MvPolynomial (Fin 2) ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : 0 < n) : ¬ IsUnit p := by
  intro hu
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
  rcases hu with ⟨c, hc, rfl⟩
  have h0 : (C c : MvPolynomial (Fin 2) ℝ).IsHomogeneous 0 := isHomogeneous_C _ c
  have hne : (C c : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    simpa [C_eq_zero] using hc.ne_zero
  have hdeg : n = 0 := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr hne
    have h1 := hp (mem_support_iff.mp hm)
    have h2 := h0 (mem_support_iff.mp hm)
    omega
  omega

/-- Let $f_2,f_3,f_4$ be real binary forms of degrees $2,3,4$ respectively, with
$f_2z^2+f_3z+f_4$ nonnegative on $\mathbb R^3$. Suppose $f_2$ is not the square of a real
linear form, $f_2$ does not divide $f_3$, and $D=4f_2f_4-f_3^2$ has no nonconstant square
divisor in $\mathbb R[x,y]$. Forms are homogeneous polynomials, including zero.

Pfister and Scheiderer state that for each solution $(\xi,\eta)$ of $\eta^2+f_2\xi^2=D$
in real binary forms of degrees $2,3$ respectively, the ordered solutions with squares
$(\xi^2,\eta^2)$ are exactly the four distinct pairs obtained by choosing the two signs
independently.

In fact the proof only uses squarefreeness of $D = 4 f_2 f_4 - f_3^2$, homogeneity of $\xi$
and $\eta$ of positive degrees $2$ and $3$, and the equation $\eta^2 + f_2 \xi^2 = D$; the
remaining hypotheses are kept to preserve the target signature.

Source: [Albrecht Pfister and Claus Scheiderer, *An elementary proof of Hilbert's theorem on
ternary quartics*, Journal of Algebra 371 (2012), 1–25, doi:10.1016/j.jalgebra.2012.07.042
(arXiv:1009.3144v1, §2.7, p. 8)][pfister2012ternary]. The reduction to squarefreeness and
degree positivity alone is derived here. -/
theorem binarySexticSignFibers (f₂ f₃ f₄ : MvPolynomial (Fin 2) ℝ)
    (_hf₂ : f₂.IsHomogeneous 2) (_hf₃ : f₃.IsHomogeneous 3) (_hf₄ : f₄.IsHomogeneous 4)
    (_hnonneg : ∀ (p : Fin 2 → ℝ) (z : ℝ),
      0 ≤ f₂.eval p * z ^ 2 + f₃.eval p * z + f₄.eval p)
    (_hnonsq : ¬ ∃ l : MvPolynomial (Fin 2) ℝ, l.IsHomogeneous 1 ∧ f₂ = l ^ 2)
    (_hndvd : ¬ f₂ ∣ f₃) (_hsqfree : Squarefree (4 * f₂ * f₄ - f₃ ^ 2))
    (ξ η : MvPolynomial (Fin 2) ℝ) (_hξ : ξ.IsHomogeneous 2) (_hη : η.IsHomogeneous 3)
    (_hsol : η ^ 2 + f₂ * ξ ^ 2 = 4 * f₂ * f₄ - f₃ ^ 2) :
    let fiber := {q : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ |
      q.1.IsHomogeneous 2 ∧ q.2.IsHomogeneous 3 ∧
      q.2 ^ 2 + f₂ * q.1 ^ 2 = 4 * f₂ * f₄ - f₃ ^ 2 ∧
      q.1 ^ 2 = ξ ^ 2 ∧ q.2 ^ 2 = η ^ 2}
    fiber = {(ξ, η), (ξ, -η), (-ξ, η), (-ξ, -η)} ∧ fiber.ncard = 4 := by
  intro fiber
  have hset : fiber = {(ξ, η), (ξ, -η), (-ξ, η), (-ξ, -η)} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨_, _, _, ha, hb⟩
      rw [sq_eq_sq_iff_eq_or_eq_neg] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · rintro (h | h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact ⟨_hξ, _hη, _hsol, rfl, rfl⟩
      · exact ⟨_hξ, _hη.neg, by simpa using _hsol, rfl, neg_sq η⟩
      · exact ⟨_hξ.neg, _hη, by simpa using _hsol, neg_sq ξ, rfl⟩
      · exact ⟨_hξ.neg, _hη.neg, by simpa using _hsol, neg_sq ξ, neg_sq η⟩
  have hξ_ne : ξ ≠ 0 := by
    intro hξ0
    have hη_sq : η * η ∣ 4 * f₂ * f₄ - f₃ ^ 2 := by
      refine ⟨1, ?_⟩
      simpa [hξ0, sq] using _hsol.symm
    exact not_isUnit_of_isHomogeneous_pos _hη (by norm_num) (_hsqfree η hη_sq)
  have hη_ne : η ≠ 0 := by
    intro hη0
    have hξ_sq : ξ * ξ ∣ 4 * f₂ * f₄ - f₃ ^ 2 := by
      refine ⟨f₂, ?_⟩
      simpa [hη0, sq, mul_comm] using _hsol.symm
    exact not_isUnit_of_isHomogeneous_pos _hξ (by norm_num) (_hsqfree ξ hξ_sq)
  have hξ_neg : ξ ≠ -ξ := fun h => hξ_ne (by
    have h2 : (2 : MvPolynomial (Fin 2) ℝ) * ξ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hη_neg : η ≠ -η := fun h => hη_ne (by
    have h2 : (2 : MvPolynomial (Fin 2) ℝ) * η = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num))
  refine ⟨hset, ?_⟩
  rw [hset]
  have hcard : ({(ξ, η), (ξ, -η), (-ξ, η), (-ξ, -η)} :
      Set (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ)) =
      (({(ξ, η), (ξ, -η), (-ξ, η), (-ξ, -η)} :
        Finset (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ)) : Set _) := by
    simp
  rw [hcard, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hη_neg]
  · simp [hξ_neg, Ne.symm hη_neg]
  · simp [hξ_neg, hη_neg]

end MvPolynomial
