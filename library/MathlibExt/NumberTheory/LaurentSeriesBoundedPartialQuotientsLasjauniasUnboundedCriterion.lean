/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotients
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedPartialQuotientsOfSmall
import MathlibExt.NumberTheory.LaurentSeriesConvergentProperties

/-!
# Lasjaunias's criterion for unbounded partial quotients

Let $\alpha = (A\alpha^q + B)/(C\alpha^q + D)$ over a field with $q$ elements. An approximation
$P/Q$ of $\alpha$ gives the approximation $(AP^q + BQ^q)/(CP^q + DQ^q)$. Under the conditions of
the criterion this step can be repeated, and the approximations $P_k/Q_k$ it produces make
$|Q_k|^2\,|\alpha - P_k/Q_k|$ arbitrarily small, which bounded partial quotients exclude.

## References

* [T. Chaichana, N. Chitmung and V. Laohakosol, *Certain Algebraic Formal Laurent Series with
  Bounded Partial Quotients* (Lemma 8, which quotes Lasjaunias)][chaichana2026certain]
  (`integers-2026-A57-lem-8`), retracted by the authors
* [A. Lasjaunias, *Continued fractions for algebraic formal power series over a finite base field*
  (Lemma 3 and its proof)][lasjaunias1999continued]
-/

namespace MetaMathlibExt

open HahnSeries

/-- The conditions of the criterion on an approximation `P / Q` of `α`: `q` is the size of the
field, `w` the order of `C α ^ q + D`, `c` and `δ` the degrees of `C` and `A D - B C`, `e` the
order of `Q α - P` and `d` the degree of `Q`. -/
private def StepCondition (q w c δ e d : ℤ) : Prop :=
  w + c < q * (e + d) ∧ δ + 2 * w < (q - 1) * (e + d) ∧ δ < (q - 1) * (e - d)

/-- The conditions pass to the next approximation, and `e - d` grows. -/
private theorem StepCondition.step {q w c δ e d : ℤ} (hq : 2 ≤ q)
    (h : StepCondition q w c δ e d) :
    StepCondition q w c δ (q * e - δ - w) (q * d - w) ∧
      e - d + 1 ≤ (q * e - δ - w) - (q * d - w) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> nlinarith

private theorem order_sub_eq_left {K : Type*} [Field K] {x y : LaurentSeries K} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x.order < y.order) : x - y ≠ 0 ∧ (x - y).order = x.order := by
  have hlt : x.orderTop < y.orderTop := by
    rw [← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hy]
    exact WithTop.coe_lt_coe.mpr h
  have hne : x - y ≠ 0 := orderTop_ne_top.mp ((orderTop_sub hlt).trans_ne hlt.ne_top)
  refine ⟨hne, WithTop.coe_eq_coe.mp ?_⟩
  rw [order_eq_orderTop_of_ne_zero hne, orderTop_sub hlt, order_eq_orderTop_of_ne_zero hx]

/-- The degree of the denominator and the order of the residual after one step. -/
private theorem mobius_step {K : Type*} [Field K] [Fintype K] (A B C D : Polynomial K)
    (hΔ : A * D - B * C ≠ 0) (hC : C ≠ 0) (α : LaurentSeries K) (hα : LaurentIsIrrational α)
    (hfix : α = (polyToLaurentInv A * α ^ Fintype.card K + polyToLaurentInv B) /
      (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D))
    (P Q : Polynomial K) (hQ : Q ≠ 0)
    (hF : (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D).order + C.natDegree <
      Fintype.card K * ((polyToLaurentInv Q * α - polyToLaurentInv P).order + Q.natDegree)) :
    C * P ^ Fintype.card K + D * Q ^ Fintype.card K ≠ 0 ∧
      ((C * P ^ Fintype.card K + D * Q ^ Fintype.card K).natDegree : ℤ) =
        Fintype.card K * Q.natDegree -
          (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D).order ∧
      (polyToLaurentInv (C * P ^ Fintype.card K + D * Q ^ Fintype.card K) * α -
          polyToLaurentInv (A * P ^ Fintype.card K + B * Q ^ Fintype.card K)).order =
        Fintype.card K * (polyToLaurentInv Q * α - polyToLaurentInv P).order -
          (A * D - B * C).natDegree -
          (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D).order := by
  set q := Fintype.card K with hq
  set W := polyToLaurentInv C * α ^ q + polyToLaurentInv D with hW
  set E := polyToLaurentInv Q * α - polyToLaurentInv P with hE
  have hWne : W ≠ 0 := laurentMobius_den_ne_zero A B C D α hα hfix
  have hEne : E ≠ 0 := sub_ne_zero.mpr (hα P Q hQ)
  have hQe := polyToLaurentInv_ne_zero Q hQ
  have hCe := polyToLaurentInv_ne_zero C hC
  have hΔe := polyToLaurentInv_ne_zero _ hΔ
  have hS : polyToLaurentInv (C * P ^ q + D * Q ^ q) =
      polyToLaurentInv Q ^ q * W - polyToLaurentInv C * E ^ q := by
    have hFrob : E ^ q = polyToLaurentInv Q ^ q * α ^ q - polyToLaurentInv P ^ q := by
      rw [← mul_pow]
      exact map_sub (FiniteField.frobeniusAlgHom K (LaurentSeries K)) _ _
    rw [hFrob, hW]
    simp only [polyToLaurentInv, map_add, map_mul, map_pow]
    ring
  have hlead : (polyToLaurentInv Q ^ q * W).order = W.order - q * Q.natDegree := by
    rw [order_mul (pow_ne_zero _ hQe) hWne, order_pow, order_polyToLaurentInv, nsmul_eq_mul]
    ring
  have hlt : (polyToLaurentInv Q ^ q * W).order < (polyToLaurentInv C * E ^ q).order := by
    rw [hlead, order_mul hCe (pow_ne_zero _ hEne), order_pow, order_polyToLaurentInv,
      nsmul_eq_mul]
    linarith
  obtain ⟨hne, hord⟩ := order_sub_eq_left (mul_ne_zero (pow_ne_zero _ hQe) hWne)
    (mul_ne_zero hCe (pow_ne_zero _ hEne)) hlt
  rw [← hS] at hne hord
  have hSne : C * P ^ q + D * Q ^ q ≠ 0 := fun h => hne (by rw [h, polyToLaurentInv_zero])
  refine ⟨hSne, ?_, ?_⟩
  · rw [order_polyToLaurentInv, hlead] at hord
    linarith
  · have hres : polyToLaurentInv (C * P ^ q + D * Q ^ q) * α -
        polyToLaurentInv (A * P ^ q + B * Q ^ q) =
        polyToLaurentInv (A * D - B * C) * E ^ q * W⁻¹ := by
      have hid := laurentMobius_sub_identity A B C D α hα hfix P Q hSne
      rw [← hq, ← hW, ← hE] at hid
      field_simp at hid ⊢
      linear_combination hid
    rw [hres, order_mul (mul_ne_zero hΔe (pow_ne_zero _ hEne)) (inv_ne_zero hWne),
      order_mul hΔe (pow_ne_zero _ hEne), LaurentSeries.order_inv W hWne, order_pow,
      order_polyToLaurentInv, nsmul_eq_mul]
    ring

/-- Repeating the step gives approximations `P / Q` for which the order of `Q α - P` exceeds the
degree of `Q` by any given amount. -/
private theorem growing_approximations {K : Type*} [Field K] [Fintype K] (A B C D : Polynomial K)
    (hΔ : A * D - B * C ≠ 0) (hC : C ≠ 0) (α : LaurentSeries K) (hα : LaurentIsIrrational α)
    (hfix : α = (polyToLaurentInv A * α ^ Fintype.card K + polyToLaurentInv B) /
      (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D))
    (P Q : Polynomial K) (hQ : Q ≠ 0)
    (h : StepCondition (Fintype.card K)
      (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D).order C.natDegree
      (A * D - B * C).natDegree (polyToLaurentInv Q * α - polyToLaurentInv P).order Q.natDegree)
    (n : ℕ) :
    ∃ P Q : Polynomial K, Q ≠ 0 ∧ StepCondition (Fintype.card K)
        (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D).order C.natDegree
        (A * D - B * C).natDegree (polyToLaurentInv Q * α - polyToLaurentInv P).order
        Q.natDegree ∧
      (n : ℤ) ≤ (polyToLaurentInv Q * α - polyToLaurentInv P).order - Q.natDegree := by
  have hq : 2 ≤ (Fintype.card K : ℤ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  induction n with
  | zero =>
    refine ⟨P, Q, hQ, h, ?_⟩
    obtain ⟨_, _, h₃⟩ := h
    push_cast
    by_contra! hneg
    nlinarith
  | succ n ih =>
    obtain ⟨P, Q, hQ, h, hn⟩ := ih
    obtain ⟨hS, hdeg, hord⟩ := mobius_step A B C D hΔ hC α hα hfix P Q hQ h.1
    obtain ⟨hstep, hgrow⟩ := h.step hq
    refine ⟨A * P ^ Fintype.card K + B * Q ^ Fintype.card K,
      C * P ^ Fintype.card K + D * Q ^ Fintype.card K, hS, ?_, ?_⟩ <;> rw [hdeg, hord]
    · exact hstep
    · push_cast
      linarith

@[expose] public noncomputable section

section LaurentContinuedFraction

variable {K : Type*} [Field K]

/-- **Lasjaunias's criterion for unbounded partial quotients.** Let $\mathbb{F}_q$ be a finite
field, let $A, B, C, D \in \mathbb{F}_q[x]$ with $\Delta = AD - BC \ne 0$ and $C \ne 0$, and let
$\alpha \in \mathbb{F}_q((x^{-1}))$ be irrational with $\alpha = (A\alpha^q + B)/(C\alpha^q + D)$.
Write $|y| = |x|^{\deg y}$ for the absolute value on $\mathbb{F}_q((x^{-1}))$, where $\deg y$ is
the largest exponent of $x$ occurring in $y \ne 0$, and write $P_n/Q_n$ for the convergents and
$b_n$ for the partial quotients of $\alpha$. Suppose that for some $n \ge 0$ there are coprime
$P, Q \in \mathbb{F}_q[x]$ with $Q \ne 0$ and $P/Q = P_n/Q_n$ such that
$|\alpha - P/Q|^q < |\alpha^q + D/C|$, $|\alpha - P/Q|^{q-1} < |\Delta|^{-1}\,|C\alpha^q + D|^2$
and $|b_{n+1}|^{q-1} > |\Delta|$. Then $\alpha$ does not have bounded partial quotients.

INTEGERS A57 prints the second condition with $|\Delta|$ in place of $|\Delta|^{-1}$. The proof of
Lasjaunias's Lemma 3 has the inverse, which is what makes $(AP^q + BQ^q)/(CP^q + DQ^q)$ closer to
$\alpha$ than $P/Q$ is. The authors of A57 have retracted the article. Their notice says that the
first hypothesis of Lemma 8, which is the second condition here, needs a correction.

Sources:
- [T. Chaichana, N. Chitmung and V. Laohakosol, *Certain Algebraic Formal Laurent Series with
  Bounded Partial Quotients* (Lemma 8, which quotes Lasjaunias)][chaichana2026certain]
  (`integers-2026-A57-lem-8`), retracted by the authors, notice of 28 December 2026:
  <https://math.colgate.edu/~integers/aa57/aa57.retract.pdf>.
- [A. Lasjaunias, *Continued fractions for algebraic formal power series over a finite base field*
  (Lemma 3 and its proof)][lasjaunias1999continued], read in the author's copy:
  <https://web.archive.org/web/20240619231104/https://www.math.u-bordeaux.fr/~alasjaun/FFA99.pdf>. -/
public theorem lasjaunias_unbounded_criterion [Fintype K] (A B C D : Polynomial K)
    (hΔ : A * D - B * C ≠ 0) (hC : C ≠ 0) (α : LaurentSeries K) (hα : LaurentIsIrrational α)
    (hfix : α = (polyToLaurentInv A * α ^ Fintype.card K + polyToLaurentInv B) /
      (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D))
    (n : ℕ) (P Q : Polynomial K) (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    (hconv : polyToLaurentInv P * laurentConvDen α (n + 1) =
      polyToLaurentInv Q * laurentConvNum α (n + 1))
    (hF : (α ^ Fintype.card K + polyToLaurentInv D / polyToLaurentInv C).order <
      Fintype.card K * (α - polyToLaurentInv P / polyToLaurentInv Q).order)
    (h₁ : -((Fintype.card K : ℤ) - 1) * (α - polyToLaurentInv P / polyToLaurentInv Q).order <
      -((A * D - B * C).natDegree : ℤ) -
        2 * (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D).order)
    (h₂ : ((A * D - B * C).natDegree : ℤ) <
      -((Fintype.card K : ℤ) - 1) * (laurentPartialQuotient α (n + 1)).order) :
    ¬ LaurentHasBoundedPartialQuotients α := by
  have hq : 2 ≤ (Fintype.card K : ℤ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hCe := polyToLaurentInv_ne_zero C hC
  have hQe := polyToLaurentInv_ne_zero Q hQ
  have hEne : polyToLaurentInv Q * α - polyToLaurentInv P ≠ 0 := sub_ne_zero.mpr (hα P Q hQ)
  -- The orders of `α - P / Q` and `α ^ q + D / C`.
  have hr : (α - polyToLaurentInv P / polyToLaurentInv Q).order =
      (polyToLaurentInv Q * α - polyToLaurentInv P).order + Q.natDegree := by
    have h : polyToLaurentInv Q * α - polyToLaurentInv P =
        polyToLaurentInv Q * (α - polyToLaurentInv P / polyToLaurentInv Q) := by field_simp
    rw [h, order_mul hQe (right_ne_zero_of_mul (h ▸ hEne)), order_polyToLaurentInv]
    ring
  have hw : (α ^ Fintype.card K + polyToLaurentInv D / polyToLaurentInv C).order =
      (polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D).order + C.natDegree := by
    have h : polyToLaurentInv C * α ^ Fintype.card K + polyToLaurentInv D =
        polyToLaurentInv C * (α ^ Fintype.card K + polyToLaurentInv D / polyToLaurentInv C) := by
      field_simp
    have hWne := laurentMobius_den_ne_zero A B C D α hα hfix
    rw [h, order_mul hCe (right_ne_zero_of_mul (h ▸ hWne)), order_polyToLaurentInv]
    ring
  -- `Q` divides the denominator of the convergent, so the order of `Q α - P` exceeds the degree of
  -- `Q` by at least the degree of the next partial quotient.
  have hg : -(laurentPartialQuotient α (n + 1)).order ≤
      (polyToLaurentInv Q * α - polyToLaurentInv P).order - Q.natDegree := by
    obtain ⟨hVne, _, _, hstep⟩ := LaurentConvergent.denominator_step α hα n
    obtain ⟨hRne, hRo⟩ := LaurentConvergent.residual_order α hα (n + 1)
    obtain ⟨U, hU⟩ := exists_polyToLaurentInv_eq_laurentConvNum α (n + 1)
    obtain ⟨V, hV⟩ := exists_polyToLaurentInv_eq_laurentConvDen α (n + 1)
    have hVz : V ≠ 0 := by
      rintro rfl
      exact hVne (by rw [← hV, polyToLaurentInv_zero])
    have hdvd : Q ∣ V := by
      refine hPQ.symm.dvd_of_dvd_mul_left ⟨U, polyToLaurentInv_injective ?_⟩
      rw [polyToLaurentInv_mul, polyToLaurentInv_mul, hU, hV, hconv]
    have hle : (Q.natDegree : ℤ) ≤ V.natDegree := by
      exact_mod_cast Polynomial.natDegree_le_of_dvd hdvd hVz
    have ho := congrArg HahnSeries.order
      (show laurentConvDen α (n + 1) * (polyToLaurentInv Q * α - polyToLaurentInv P) =
        polyToLaurentInv Q * (laurentConvDen α (n + 1) * α - laurentConvNum α (n + 1)) by
          linear_combination -hconv)
    rw [order_mul hVne hEne, order_mul hQe hRne, hRo, order_polyToLaurentInv, hstep, ← hV,
      order_polyToLaurentInv] at ho
    linarith
  rintro ⟨M, hM⟩
  obtain ⟨P', Q', hQ', _, hn⟩ := growing_approximations A B C D hΔ hC α hα hfix P Q hQ
    ⟨by rw [← hw, ← hr]; exact hF, by rw [← hr]; linarith, h₂.trans_le (by nlinarith)⟩
    (M + 1).toNat
  have hbound := bounded_approximation α hα M hM P' Q' hQ'
  have hM' := Int.self_le_toNat (M + 1)
  omega

end LaurentContinuedFraction

end

end MetaMathlibExt
