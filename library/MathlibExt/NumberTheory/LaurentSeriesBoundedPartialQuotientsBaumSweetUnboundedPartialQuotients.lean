/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesConvergentProperties
public import Mathlib.Algebra.Polynomial.FieldDivision
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsFrobenius
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLaurentSubConvergentOrder
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLaurentMobiusOrderIdentities
public import MathlibExt.NumberTheory.LaurentSeriesCloseApproximations
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasPartialQuotientBound
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedPartialQuotientsOfSmall
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsBaumSweetXCubicPartialQuotientDegreeLeTwo
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsAyadiCubicBoundedPartialQuotients
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Baum–Sweet: unbounded partial quotients for higher degrees

We prove `MetaMathlibExt.baumSweet_unboundedPartialQuotients`: for $n > 1$ and
$g \in \mathbb{F}_2[x]$ of degree at least $1$, a root $f \in \mathbb{F}_2((x^{-1}))$ of
$f^{2^n+1} + g^{-1} f + 1 = 0$ does not have bounded partial quotients.

Write $q = 2^n$. In characteristic $2$ the equation gives the identity
$(gP^q + Q^q) f + gQ^q = g f (Qf + P)^q$ for all polynomials $P, Q$. Starting from
$P = Q = 1$, where $f + 1$ has order $\deg g$, the map $(P, Q) \mapsto (gQ^q, gP^q + Q^q)$
produces approximations whose residual order minus denominator degree grows from $s$ to at least
$qs - 2\deg g$. Since $q \ge 4$ this quantity is unbounded, which shows both that $f$ is
irrational and that its partial quotients are unbounded.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 2 (quoting Baum and Sweet, Theorem 5) (`integers-2026-A57-thm-2`).
-/

public section

namespace MetaMathlibExt

section Helpers

open HahnSeries

private theorem bounded_approximation' {K : Type*} [Field K] (α : LaurentSeries K)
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

private theorem order_add_eq_left_of_lt' {K : Type*} [Field K] {x y : LaurentSeries K}
    (hx : x ≠ 0) (h : x.order < y.order) : x + y ≠ 0 ∧ (x + y).order = x.order := by
  by_cases hy : y = 0
  · simp [hy, hx]
  have h' : x.orderTop < y.orderTop := by
    rw [← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hy]
    exact_mod_cast h
  have hadd := orderTop_add_eq_left h'
  have hxy : x + y ≠ 0 := by
    intro h0
    rw [h0, orderTop_zero] at hadd
    exact hx (orderTop_eq_top.mp hadd.symm)
  refine ⟨hxy, WithTop.coe_injective ?_⟩
  rw [order_eq_orderTop_of_ne_zero hxy, order_eq_orderTop_of_ne_zero hx]
  exact hadd

private theorem polyToLaurentInv_pow' {K : Type*} [Field K] (P : Polynomial K) (k : ℕ) :
    polyToLaurentInv (P ^ k) = polyToLaurentInv P ^ k := by
  induction k with
  | zero => simp [polyToLaurentInv_one]
  | succ k ih => rw [pow_succ, polyToLaurentInv_mul, ih, pow_succ]

private theorem two_eq_zero_laurent : (2 : LaurentSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  calc (2 : LaurentSeries (ZMod 2)) = algebraMap (ZMod 2) (LaurentSeries (ZMod 2)) 2 :=
        (map_ofNat _ 2).symm
    _ = 0 := by rw [h, map_zero]

private theorem add_pow_two_pow_laurent (a b : LaurentSeries (ZMod 2)) (n : ℕ) :
    (a + b) ^ (2 ^ n) = a ^ (2 ^ n) + b ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    linear_combination (a ^ 2 ^ n * b ^ 2 ^ n) * two_eq_zero_laurent

end Helpers

@[expose] public noncomputable section

section LaurentContinuedFraction

variable {K : Type*} [Field K]

/-- **Baum–Sweet: unbounded partial quotients for higher degrees.** Let $n > 1$ and let
$g \in \mathbb{F}_2[x]$ have degree at least $1$. If $f \in \mathbb{F}_2((x^{-1}))$ satisfies
$f^{2^n+1} + g^{-1} f + 1 = 0$, then $f$ does not have bounded partial quotients.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 2 (quoting Baum and Sweet, Theorem 5) (`integers-2026-A57-thm-2`). -/
public theorem baumSweet_unboundedPartialQuotients (n : ℕ) (hn : 1 < n)
    (g : Polynomial (ZMod 2)) (hg : 1 ≤ g.natDegree) (f : LaurentSeries (ZMod 2))
    (hf : f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f + 1 = 0) :
    ¬ LaurentHasBoundedPartialQuotients f
    := by
  classical
  have hq4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hq4' : (4 : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hq4
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hGne : polyToLaurentInv g ≠ 0 := polyToLaurentInv_ne_zero g hg0
  have hGo : (polyToLaurentInv g).order = -(g.natDegree : ℤ) := order_polyToLaurentInv g
  have hd : (1 : ℤ) ≤ g.natDegree := by exact_mod_cast hg
  have h2 := two_eq_zero_laurent
  have hroot : polyToLaurentInv g * f ^ (2 ^ n + 1) + f + polyToLaurentInv g = 0 := by
    linear_combination polyToLaurentInv g * hf - f * mul_inv_cancel₀ hGne
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity), mul_zero, zero_add, zero_add] at hroot
    exact hGne hroot
  -- The order of `f` is zero.
  have hford : f.order = 0 := by
    have hmul : f * (f ^ (2 ^ n) + (polyToLaurentInv g)⁻¹) = 1 := by
      linear_combination hf - h2
    have hS : f ^ (2 ^ n) + (polyToLaurentInv g)⁻¹ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact zero_ne_one hmul
    have ho := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul hf0 hS, HahnSeries.order_one] at ho
    have hinv : ((polyToLaurentInv g)⁻¹).order = g.natDegree := by
      rw [LaurentSeries.order_inv _ hGne, hGo, neg_neg]
    have hpow : (f ^ (2 ^ n)).order = ((2 ^ n : ℕ) : ℤ) * f.order := by
      rw [HahnSeries.order_pow, nsmul_eq_mul]
    rcases lt_trichotomy f.order 0 with hlt | heq | hgt
    · have hlt' : (f ^ (2 ^ n)).order < ((polyToLaurentInv g)⁻¹).order := by
        rw [hpow, hinv]
        nlinarith
      have := (order_add_eq_left_of_lt' (pow_ne_zero _ hf0) hlt').2
      rw [this, hpow] at ho
      nlinarith
    · exact heq
    · have hmin := HahnSeries.min_order_le_order_add hS
      rw [hpow, hinv] at hmin
      have : 0 < min (((2 ^ n : ℕ) : ℤ) * f.order) (g.natDegree : ℤ) :=
        lt_min (by nlinarith) (by omega)
      omega
  -- The series `f + 1` is nonzero with order at least `deg g`.
  have hueq : polyToLaurentInv g * f * (f + 1) ^ (2 ^ n) =
      1 + (polyToLaurentInv g + 1) * (f + 1) := by
    have hfrob := add_pow_two_pow_laurent f 1 n
    linear_combination hroot + polyToLaurentInv g * f * hfrob -
      (polyToLaurentInv g + f + 1) * h2
  have hu0 : f + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity), mul_zero, mul_zero, add_zero] at hueq
    exact zero_ne_one hueq
  have hu1 : 1 ≤ (f + 1).order := by
    by_contra! hlt
    have hc := HahnSeries.coeff_order_eq_zero.not.mpr hu0
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one] at hc
    rcases lt_or_eq_of_le (show (f + 1).order ≤ 0 by omega) with hneg | hz
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), ite_eq_right (by omega)] at hc
      exact hc (zero_add 0)
    · rw [hz, ite_eq_left rfl] at hc
      have hf00 : f.coeff 0 ≠ 0 := by
        have := HahnSeries.coeff_order_eq_zero.not.mpr hf0
        rwa [hford] at this
      revert hc hf00
      generalize f.coeff 0 = c
      revert c
      decide
  have hud : (g.natDegree : ℤ) ≤ (f + 1).order := by
    by_contra! hlt
    have hG1 := order_add_eq_left_of_lt' (x := polyToLaurentInv g) (y := 1) hGne
      (by rw [hGo, HahnSeries.order_one]; omega)
    have hprod : ((polyToLaurentInv g + 1) * (f + 1)).order =
        -(g.natDegree : ℤ) + (f + 1).order := by
      rw [HahnSeries.order_mul hG1.1 hu0, hG1.2, hGo]
    have hR := order_add_eq_left_of_lt' (x := (polyToLaurentInv g + 1) * (f + 1)) (y := 1)
      (mul_ne_zero hG1.1 hu0) (by rw [hprod, HahnSeries.order_one]; omega)
    have hL : (polyToLaurentInv g * f * (f + 1) ^ (2 ^ n)).order =
        -(g.natDegree : ℤ) + ((2 ^ n : ℕ) : ℤ) * (f + 1).order := by
      rw [HahnSeries.order_mul (mul_ne_zero hGne hf0) (pow_ne_zero _ hu0),
        HahnSeries.order_mul hGne hf0, HahnSeries.order_pow, nsmul_eq_mul, hGo, hford]
      ring
    rw [hueq, add_comm, hR.2, hprod] at hL
    nlinarith
  -- The approximation sequence.
  let step : Polynomial (ZMod 2) × Polynomial (ZMod 2) →
      Polynomial (ZMod 2) × Polynomial (ZMod 2) :=
    fun pq => (g * pq.2 ^ (2 ^ n), g * pq.1 ^ (2 ^ n) + pq.2 ^ (2 ^ n))
  let sq : ℕ → Polynomial (ZMod 2) × Polynomial (ZMod 2) := fun k => step^[k] (1, 1)
  let E : ℕ → LaurentSeries (ZMod 2) := fun k =>
    polyToLaurentInv (sq k).2 * f + polyToLaurentInv (sq k).1
  have hsucc (k : ℕ) : sq (k + 1) = step (sq k) := Function.iterate_succ_apply' step k (1, 1)
  have hEsucc (k : ℕ) : E (k + 1) = polyToLaurentInv g * f * E k ^ (2 ^ n) := by
    have hfrob := add_pow_two_pow_laurent (polyToLaurentInv (sq k).2 * f)
      (polyToLaurentInv (sq k).1) n
    simp only [E, hsucc k, step, polyToLaurentInv_add, polyToLaurentInv_mul,
      polyToLaurentInv_pow']
    linear_combination polyToLaurentInv (sq k).2 ^ (2 ^ n) * hroot -
      polyToLaurentInv g * f * hfrob -
      polyToLaurentInv g * polyToLaurentInv (sq k).2 ^ (2 ^ n) * f * f ^ (2 ^ n) * h2
  have hinv (k : ℕ) : (sq k).2 ≠ 0 ∧ E k ≠ 0 ∧
      (g.natDegree : ℤ) * (k + 1) ≤ (E k).order - ((sq k).2.natDegree : ℤ) := by
    induction k with
    | zero =>
      have hE0 : E 0 = f + 1 := by
        simp [E, sq, polyToLaurentInv_one]
      refine ⟨by simp [sq], by rw [hE0]; exact hu0, ?_⟩
      rw [hE0, show (sq 0).2 = 1 from rfl, Polynomial.natDegree_one]
      push_cast
      linarith
    | succ k ih =>
      obtain ⟨hQ, hEk, hqual⟩ := ih
      set P := (sq k).1 with hP_def
      set Q := (sq k).2 with hQ_def
      have hEne : E (k + 1) ≠ 0 := by
        rw [hEsucc]
        exact mul_ne_zero (mul_ne_zero hGne hf0) (pow_ne_zero _ hEk)
      have hEo : (E (k + 1)).order =
          -(g.natDegree : ℤ) + ((2 ^ n : ℕ) : ℤ) * (E k).order := by
        rw [hEsucc, HahnSeries.order_mul (mul_ne_zero hGne hf0) (pow_ne_zero _ hEk),
          HahnSeries.order_mul hGne hf0, HahnSeries.order_pow, nsmul_eq_mul, hGo, hford]
        ring
      have hQne := polyToLaurentInv_ne_zero Q hQ
      have hm0 : (0 : ℤ) ≤ Q.natDegree := by positivity
      have hdk : (g.natDegree : ℤ) ≤ (g.natDegree : ℤ) * (k + 1) := by nlinarith
      -- `deg P ≤ deg Q`.
      have hPdeg : P.natDegree ≤ Q.natDegree := by
        by_cases hP : P = 0
        · rw [hP, Polynomial.natDegree_zero]
          exact Nat.zero_le _
        have hPe : polyToLaurentInv P = E k + -(polyToLaurentInv Q * f) := by
          simp only [E, ← hP_def, ← hQ_def]
          ring
        have hPne := polyToLaurentInv_ne_zero P hP
        have hmin := HahnSeries.min_order_le_order_add (hPe ▸ hPne)
        rw [← hPe, HahnSeries.order_neg, HahnSeries.order_mul hQne hf0, hford,
          order_polyToLaurentInv, order_polyToLaurentInv] at hmin
        have : -(Q.natDegree : ℤ) ≤ -(P.natDegree : ℤ) := by
          refine le_trans ?_ hmin
          refine le_min ?_ (by omega)
          omega
        omega
      have hsk : sq (k + 1) = (g * Q ^ (2 ^ n), g * P ^ (2 ^ n) + Q ^ (2 ^ n)) := by
        rw [hsucc]
      -- Degree bound for the new denominator.
      have hQdeg : (g * P ^ (2 ^ n) + Q ^ (2 ^ n)).natDegree ≤
          g.natDegree + 2 ^ n * Q.natDegree := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have := Polynomial.natDegree_pow_le (p := P) (n := 2 ^ n)
          have := Nat.mul_le_mul_left (2 ^ n) hPdeg
          omega
        · have := Polynomial.natDegree_pow_le (p := Q) (n := 2 ^ n)
          omega
      have hQdeg' : (((g * P ^ (2 ^ n) + Q ^ (2 ^ n)).natDegree : ℕ) : ℤ) ≤
          g.natDegree + ((2 ^ n : ℕ) : ℤ) * Q.natDegree := by exact_mod_cast hQdeg
      have hQ1 : g * P ^ (2 ^ n) + Q ^ (2 ^ n) ≠ 0 := by
        intro h0
        have hE1 : E (k + 1) = polyToLaurentInv g * polyToLaurentInv Q ^ (2 ^ n) := by
          simp only [E, hsk, h0, polyToLaurentInv_zero, zero_mul, zero_add,
            polyToLaurentInv_mul, polyToLaurentInv_pow']
        have ho := congrArg HahnSeries.order hE1
        rw [hEo, HahnSeries.order_mul hGne (pow_ne_zero _ hQne), HahnSeries.order_pow,
          nsmul_eq_mul, hGo, order_polyToLaurentInv] at ho
        nlinarith
      refine ⟨by rw [hsk]; exact hQ1, hEne, ?_⟩
      rw [hEo, hsk]
      have hs : 0 ≤ (E k).order - Q.natDegree := by omega
      have hmul : 4 * ((E k).order - Q.natDegree) ≤
          ((2 ^ n : ℕ) : ℤ) * ((E k).order - Q.natDegree) :=
        mul_le_mul_of_nonneg_right hq4' hs
      push_cast
      push_cast at hQdeg'
      nlinarith
  -- `f` is irrational.
  have hirr : LaurentIsIrrational f := by
    intro A C hC heq
    obtain ⟨hQ, hEk, hqual⟩ := hinv C.natDegree
    set P := (sq C.natDegree).1
    set Q := (sq C.natDegree).2
    have hCe := polyToLaurentInv_ne_zero C hC
    have hpoly : polyToLaurentInv C * E C.natDegree = polyToLaurentInv (Q * A + C * P) := by
      simp only [E, polyToLaurentInv_add, polyToLaurentInv_mul, ← heq]
      ring
    have hne : Q * A + C * P ≠ 0 := by
      intro h0
      rw [h0, polyToLaurentInv_zero] at hpoly
      exact mul_ne_zero hCe hEk hpoly
    have ho := congrArg HahnSeries.order hpoly
    rw [HahnSeries.order_mul hCe hEk, order_polyToLaurentInv, order_polyToLaurentInv] at ho
    have hm0 : (0 : ℤ) ≤ Q.natDegree := by positivity
    have h0 : (0 : ℤ) ≤ (Q * A + C * P).natDegree := by positivity
    nlinarith
  rintro ⟨B, hB⟩
  obtain ⟨hQ, _, hqual⟩ := hinv B.toNat
  have hbound := bounded_approximation' f hirr B hB (-(sq B.toNat).1) (sq B.toNat).2 hQ
  have hneg : polyToLaurentInv (-(sq B.toNat).1) = -polyToLaurentInv (sq B.toNat).1 := by
    rw [← zero_sub, polyToLaurentInv_sub, polyToLaurentInv_zero, zero_sub]
  rw [hneg, sub_neg_eq_add] at hbound
  have hBn := Int.self_le_toNat B
  have : ((B.toNat : ℕ) : ℤ) + 1 ≤ (g.natDegree : ℤ) * ((B.toNat : ℕ) + 1) := by
    nlinarith
  change (E B.toNat).order ≤ _ at hbound
  omega

end LaurentContinuedFraction

end

end MetaMathlibExt
