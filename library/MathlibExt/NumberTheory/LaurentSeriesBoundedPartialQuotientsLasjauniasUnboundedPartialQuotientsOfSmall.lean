/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotients
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.LaurentSeriesCloseApproximations


/-!
# Small hyperquadratic roots have unbounded partial quotients

Over a finite field, an irrational root of $x\alpha^{q+1}+D\alpha+x^\ell=0$, with
$\ell \ge 1$ and $D(0)\ne0$, has unbounded partial quotients when its order exceeds
$(q-1)\ell+1$. The proof constructs polynomial rational approximations whose residual
orders minus denominator degrees grow without bound, contradicting the bound obtained
from adjacent convergent denominators.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 6 (`integers-2026-A57-thm-6`).
-/

namespace MetaMathlibExt

open HahnSeries

/-- **Approximations of a Laurent series with bounded partial quotients.** Let $\alpha$ be an
irrational Laurent series over a field $K$ and $B$ an integer such that no partial quotient of
$\alpha$ has a nonzero coefficient below degree $-B$. Then for polynomials $P$ and $Q \ne 0$, the
order of $Q \alpha - P$, with $P$ and $Q$ read in the inverse variable, is at most
$\deg Q + B$. -/
public theorem bounded_approximation {K : Type*} [Field K] (α : LaurentSeries K)
    (hα : LaurentIsIrrational α) (B : ℤ)
    (hB : ∀ n : ℕ, ∀ m : ℤ, m < -B → (laurentPartialQuotient α n).coeff m = 0)
    (P Q : Polynomial K) (hQ : Q ≠ 0) :
    (polyToLaurentInv Q * α - polyToLaurentInv P).order ≤ (Q.natDegree : ℤ) + B := by
  by_contra! hbig
  obtain ⟨n, hlow, hhigh⟩ := exists_laurentConvDen_order_bracket α hα Q.natDegree
  obtain ⟨U, hU⟩ := exists_polyToLaurentInv_eq_laurentConvNum α (n + 1)
  obtain ⟨V, hV⟩ := exists_polyToLaurentInv_eq_laurentConvDen α (n + 1)
  obtain ⟨hVne, _, hdrop, hstep⟩ := LaurentConvergent.denominator_step α hα n
  have hbne : laurentPartialQuotient α (n + 1) ≠ 0 := by
    intro hz
    rw [hz, order_zero, zero_add] at hstep
    omega
  have hb : -B ≤ (laurentPartialQuotient α (n + 1)).order := by
    by_contra! h
    exact coeff_order_eq_zero.not.mpr hbne (hB _ _ h)
  let E := polyToLaurentInv Q * α - polyToLaurentInv P
  let F := laurentConvDen α (n + 1) * α - laurentConvNum α (n + 1)
  have hE : E ≠ 0 := sub_ne_zero.mpr (hα P Q hQ)
  obtain ⟨hF, hFo⟩ := LaurentConvergent.residual_order α hα (n + 1)
  have hQe := polyToLaurentInv_ne_zero Q hQ
  let X := laurentConvDen α (n + 1) * E
  let Y := polyToLaurentInv Q * F
  have hXne : X ≠ 0 := mul_ne_zero hVne hE
  have hYne : Y ≠ 0 := mul_ne_zero hQe hF
  have hXo : X.order = (laurentConvDen α (n + 1)).order + E.order :=
    order_mul hVne hE
  have hYo : Y.order = -(Q.natDegree : ℤ) - (laurentConvDen α (n + 2)).order := by
    rw [order_mul hQe hF, order_polyToLaurentInv, hFo]
    rfl
  have hXpos : (0 : WithTop ℤ) < X.orderTop := by
    rw [← order_eq_orderTop_of_ne_zero hXne, ← WithTop.coe_zero, WithTop.coe_lt_coe, hXo]
    change (Q.natDegree : ℤ) + B < E.order at hbig
    omega
  have hYpos : (0 : WithTop ℤ) < Y.orderTop := by
    rw [← order_eq_orderTop_of_ne_zero hYne, ← WithTop.coe_zero, WithTop.coe_lt_coe, hYo]
    omega
  let T := U * Q - V * P
  have hT : polyToLaurentInv T = X - Y := by
    simp only [T, X, Y, E, F, polyToLaurentInv_sub, polyToLaurentInv_mul, hU, hV]
    ring
  have hmin := min_orderTop_le_orderTop_sub (x := X) (y := Y)
  rw [← hT] at hmin
  have hTzero : T = 0 := by
    by_contra ht
    have hpos := (lt_min hXpos hYpos).trans_le hmin
    rw [← order_eq_orderTop_of_ne_zero (polyToLaurentInv_ne_zero T ht),
      ← WithTop.coe_zero, WithTop.coe_lt_coe, order_polyToLaurentInv] at hpos
    omega
  have hXY : X = Y := sub_eq_zero.mp (by rw [← hT, hTzero, polyToLaurentInv_zero])
  have hord := congrArg HahnSeries.order hXY
  rw [hXo, hYo] at hord
  change (Q.natDegree : ℤ) + B < E.order at hbig
  omega

private theorem small_root_degree {K : Type*} [Field K] [Fintype K]
    (ℓ : ℕ) (D : Polynomial K) (α : LaurentSeries K) (hα : α ≠ 0)
    (hroot : laurentInvVar K * α ^ (Fintype.card K + 1) + polyToLaurentInv D * α +
      laurentInvVar K ^ ℓ = 0) (hpos : 0 < α.order) :
    (D.natDegree : ℤ) = α.order + ℓ := by
  have hx : laurentInvVar K ≠ 0 := by simp [laurentInvVar]
  have hxo : (laurentInvVar K).order = -1 := order_single one_ne_zero
  have hterm : (laurentInvVar K * α ^ (Fintype.card K + 1)).order =
      -1 + (Fintype.card K + 1 : ℕ) * α.order := by
    rw [order_mul hx (pow_ne_zero _ hα), hxo, order_pow, nsmul_eq_mul]
  have hpow : (laurentInvVar K ^ ℓ).order = -(ℓ : ℤ) := by
    rw [order_pow, hxo, nsmul_eq_mul]
    ring
  have hlt : (laurentInvVar K ^ ℓ).orderTop <
      (laurentInvVar K * α ^ (Fintype.card K + 1)).orderTop := by
    rw [← order_eq_orderTop_of_ne_zero (pow_ne_zero _ hx),
      ← order_eq_orderTop_of_ne_zero (mul_ne_zero hx (pow_ne_zero _ hα)),
      WithTop.coe_lt_coe, hpow, hterm]
    have hq : 0 < (Fintype.card K : ℤ) := by exact_mod_cast Fintype.card_pos
    push_cast
    nlinarith
  have heq : polyToLaurentInv D * α =
      -(laurentInvVar K * α ^ (Fintype.card K + 1) + laurentInvVar K ^ ℓ) := by
    linear_combination hroot
  have hsum := orderTop_add_eq_right hlt
  have hsumne : laurentInvVar K * α ^ (Fintype.card K + 1) + laurentInvVar K ^ ℓ ≠ 0 :=
    orderTop_ne_top.mp (hsum.trans_ne hlt.ne_top)
  have hDne : polyToLaurentInv D ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at heq
    exact hsumne (neg_eq_zero.mp heq.symm)
  have hm := congrArg HahnSeries.order heq
  rw [order_mul hDne hα, order_neg, order_polyToLaurentInv] at hm
  have ho := order_eq_orderTop_of_ne_zero hsumne
  rw [hsum, ← order_eq_orderTop_of_ne_zero (pow_ne_zero _ hx), WithTop.coe_eq_coe] at ho
  rw [ho, hpow] at hm
  omega

private theorem growing_approximations {K : Type*} [Field K] [Fintype K]
    (ℓ : ℕ) (D : Polynomial K) (hD : D ≠ 0) (α : LaurentSeries K) (hα : LaurentIsIrrational α)
    (hroot : laurentInvVar K * α ^ (Fintype.card K + 1) + polyToLaurentInv D * α +
      laurentInvVar K ^ ℓ = 0) (hr : (ℓ : ℤ) + 2 ≤ α.order)
    (hd : (D.natDegree : ℤ) = α.order + ℓ) (n : ℕ) :
    ∃ P Q : Polynomial K, Q ≠ 0 ∧ P.natDegree ≤ Q.natDegree ∧
      (Q.natDegree : ℤ) + α.order + n ≤
        (polyToLaurentInv Q * α - polyToLaurentInv P).order := by
  have hαne : α ≠ 0 := by
    intro hz
    exact hα 0 1 one_ne_zero (by simp [hz, polyToLaurentInv_zero, polyToLaurentInv_one])
  have hx : laurentInvVar K ≠ 0 := by simp [laurentInvVar]
  have hq : 2 ≤ (Fintype.card K : ℤ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  induction n with
  | zero =>
    refine ⟨0, 1, one_ne_zero, by simp, ?_⟩
    simp [polyToLaurentInv_zero, polyToLaurentInv_one]
  | succ n ih =>
    obtain ⟨P, Q, hQ, hPQ, herr⟩ := ih
    let q := Fintype.card K
    let R := -(Polynomial.X ^ ℓ * Q ^ q)
    let S := Polynomial.X * P ^ q + D * Q ^ q
    have hdq : (D * Q ^ q).natDegree = D.natDegree + q * Q.natDegree := by
      rw [Polynomial.natDegree_mul hD (pow_ne_zero _ hQ), Polynomial.natDegree_pow]
    have hxp : (Polynomial.X * P ^ q).natDegree ≤ 1 + q * Q.natDegree := by
      calc
        _ ≤ Polynomial.X.natDegree + (P ^ q).natDegree := Polynomial.natDegree_mul_le
        _ = 1 + q * P.natDegree := by rw [Polynomial.natDegree_X, Polynomial.natDegree_pow]
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left q hPQ) 1
    have hlt : (Polynomial.X * P ^ q).natDegree < (D * Q ^ q).natDegree := by
      rw [hdq]
      have : 1 < D.natDegree := by omega
      omega
    have hSdeg : S.natDegree = D.natDegree + q * Q.natDegree := by
      exact (Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt).trans hdq
    have hS : S ≠ 0 := by
      intro hz
      rw [hz, Polynomial.natDegree_zero] at hSdeg
      omega
    have hRdeg : R.natDegree = ℓ + q * Q.natDegree := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul
        (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ hQ),
        Polynomial.natDegree_X_pow, Polynomial.natDegree_pow]
    let E := polyToLaurentInv Q * α - polyToLaurentInv P
    have hE : E ≠ 0 := sub_ne_zero.mpr (hα P Q hQ)
    have hFrob : E ^ q = (polyToLaurentInv Q * α) ^ q - polyToLaurentInv P ^ q :=
      map_sub (FiniteField.frobeniusAlgHom K (LaurentSeries K)) _ _
    have herror : polyToLaurentInv S * α - polyToLaurentInv R =
        -(laurentInvVar K * α * E ^ q) := by
      simp only [S, R, polyToLaurentInv, map_add, map_mul, map_pow, map_neg,
        Polynomial.aeval_X] at ⊢
      rw [hFrob, mul_pow]
      simp only [polyToLaurentInv] at hroot ⊢
      rw [pow_succ] at hroot
      linear_combination (Polynomial.aeval (laurentInvVar K) Q) ^ q * hroot
    have horder : (polyToLaurentInv S * α - polyToLaurentInv R).order =
        -1 + α.order + (q : ℤ) * E.order := by
      rw [herror, order_neg, order_mul (mul_ne_zero hx hαne) (pow_ne_zero _ hE),
        order_mul hx hαne, order_pow, nsmul_eq_mul]
      rw [show (laurentInvVar K).order = -1 from order_single one_ne_zero]
    refine ⟨R, S, hS, ?_, ?_⟩
    · rw [hRdeg, hSdeg]
      omega
    · rw [horder, hSdeg]
      change (Q.natDegree : ℤ) + α.order + n ≤ E.order at herr
      have hqn : 2 ≤ (q : ℤ) := hq
      push_cast
      nlinarith


@[expose] public noncomputable section

section LaurentContinuedFraction

variable {K : Type*} [Field K]

/-- **Small roots of a hyperquadratic equation have unbounded partial quotients.** Let
$\mathbb{F}_q$ be a finite field, let $\ell \ge 1$ and let $D \in \mathbb{F}_q[x]$ with
$D(0) \ne 0$. Write $|y| = |x|^{\deg y}$ for the absolute value on $\mathbb{F}_q((x^{-1}))$, where
$\deg y$ is the largest exponent of $x$ occurring in $y \ne 0$. If
$\alpha \in \mathbb{F}_q((x^{-1}))$ is irrational, satisfies $x\alpha^{q+1} + D\alpha + x^\ell = 0$
and $|\alpha| < |x|^{-((q-1)\ell + 1)}$, then $\alpha$ does not have bounded partial quotients.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 6 (`integers-2026-A57-thm-6`). -/
public theorem lasjaunias_unboundedPartialQuotients_of_small [Fintype K] (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) (D : Polynomial K) (hD : D.coeff 0 ≠ 0) (α : LaurentSeries K)
    (hα : LaurentIsIrrational α)
    (hroot : laurentInvVar K * α ^ (Fintype.card K + 1) + polyToLaurentInv D * α +
      laurentInvVar K ^ ℓ = 0)
    (hsmall : ((Fintype.card K : ℤ) - 1) * ℓ + 1 < α.order) :
    ¬ LaurentHasBoundedPartialQuotients α
    := by
  have hq : 2 ≤ (Fintype.card K : ℤ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hℓ' : 1 ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
  have hr : (ℓ : ℤ) + 2 ≤ α.order := by nlinarith
  have hαne : α ≠ 0 := by
    intro hz
    exact hα 0 1 one_ne_zero (by simp [hz, polyToLaurentInv_zero, polyToLaurentInv_one])
  have hd := small_root_degree ℓ D α hαne hroot (by omega)
  have hDne : D ≠ 0 := by
    intro hz
    exact hD (by simp [hz])
  rintro ⟨B, hB⟩
  obtain ⟨P, Q, hQ, _, herr⟩ := growing_approximations ℓ D hDne α hα hroot hr hd
    (B + 1).toNat
  have hbound := bounded_approximation α hα B hB P Q hQ
  have hn := Int.self_le_toNat (B + 1)
  omega

end LaurentContinuedFraction

end

end MetaMathlibExt
