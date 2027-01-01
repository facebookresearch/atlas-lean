/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace MetaMathlibExt

/-! # Riordan array inverse -/

/-- **Inverse of a Riordan array from its A- and Z-sequences (one-sided form).** Let $K$ be a
field, let $g, f, A, Z, \bar f$ be formal power series over $K$, and let $d_{00} \in K$ with
$d_{00} \ne 0$. Suppose that $g(0) = d_{00}$, $f(0) = 0$, $A(0) \ne 0$, $\bar f(0) = 0$,
$f(\bar f(x)) = x$, $f(x) = x\, A(f(x))$ and $g(x) = d_{00} \bigl(1 - x\, Z(f(x))\bigr)^{-1}$.
Then
$$\left(\frac{1}{g(\bar f(x))},\ \bar f(x)\right) =
\left(\frac{A(x) - x\, Z(x)}{d_{00}\, A(x)},\ \frac{x}{A(x)}\right).$$

Here $A$ and $Z$ are the generating functions of the A- and Z-sequences of the Riordan array
$(g, f)$, and the pair on the left is its inverse. Only $f(\bar f(x)) = x$ is assumed, not also
$\bar f(f(x)) = x$. -/
theorem riordan_array_inverse_via_a_and_z_sequences_general
    {K : Type*} [Field K]
    (g f A Z fInv : PowerSeries K)
    (d₀₀ : K)
    (hd₀₀ : PowerSeries.constantCoeff g = d₀₀)
    (hd₀₀_ne : d₀₀ ≠ 0)
    (hf₀ : PowerSeries.constantCoeff f = 0)
    (hA₀ : PowerSeries.constantCoeff A ≠ 0)
    (hfInv₀ : PowerSeries.constantCoeff fInv = 0)
    (hA : f = (PowerSeries.X : PowerSeries K) * PowerSeries.subst f A)
    (hcomp_left : PowerSeries.subst fInv f = (PowerSeries.X : PowerSeries K))
    (hZ : g = PowerSeries.C (R := K) d₀₀ *
      ((1 - PowerSeries.X * PowerSeries.subst f Z : PowerSeries K)⁻¹)) :
    (((PowerSeries.subst fInv g)⁻¹, fInv) : PowerSeries K × PowerSeries K) =
      ((A - PowerSeries.X * Z) *
        ((PowerSeries.C (R := K) d₀₀ * A : PowerSeries K)⁻¹),
        (PowerSeries.X : PowerSeries K) * A⁻¹) := by
  have hfSubst := PowerSeries.HasSubst.of_constantCoeff_zero' hf₀
  have hfInvSubst := PowerSeries.HasSubst.of_constantCoeff_zero' hfInv₀
  have hsubst_X_mul (B : PowerSeries K) :
      PowerSeries.subst fInv (PowerSeries.X * PowerSeries.subst f B) = fInv * B := by
    rw [PowerSeries.subst_mul hfInvSubst, PowerSeries.subst_X hfInvSubst,
      PowerSeries.subst_comp_subst_apply hfSubst hfInvSubst, hcomp_left, PowerSeries.X_subst]
  have hX : fInv * A = PowerSeries.X := by rw [← hsubst_X_mul A, ← hA, hcomp_left]
  have hg₀ : PowerSeries.constantCoeff (PowerSeries.subst fInv g) ≠ 0 :=
    (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hfInv₀ g).trans_ne
      (hd₀₀.trans_ne hd₀₀_ne)
  have hgW : PowerSeries.subst fInv g * (1 - fInv * Z) = PowerSeries.C d₀₀ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)] at hZ
    have h := congrArg (PowerSeries.substAlgHom hfInvSubst) hZ
    rw [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom, hsubst_X_mul] at h
    exact h.trans (PowerSeries.subst_C d₀₀)
  refine Prod.ext ?_ ((PowerSeries.eq_mul_inv_iff_mul_eq hA₀).2 hX)
  refine (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [hd₀₀_ne, hA₀])).2 ?_
  linear_combination (1 - fInv * Z) * A * PowerSeries.inv_mul_cancel _ hg₀ -
    (PowerSeries.subst fInv g)⁻¹ * A * hgW - Z * hX

/-- **Inverse of a Riordan array from its A- and Z-sequences.** Let $K$ be a field, let
$g, f, A, Z, \bar f$ be formal power series over $K$, and let $d_{00} \in K$ with $d_{00} \ne 0$.
Suppose that $g(0) = d_{00}$, $f(0) = 0$, $A(0) \ne 0$ and $\bar f(0) = 0$; that
$f(\bar f(x)) = x$ and $\bar f(f(x)) = x$, so that $\bar f$ is the compositional inverse of $f$;
that $f(x) = x\, A(f(x))$, so that $A$ is the generating function of the A-sequence; and that
$g(x) = d_{00} \bigl(1 - x\, Z(f(x))\bigr)^{-1}$, so that $Z$ is the generating function of the
Z-sequence. Then
$$\left(\frac{1}{g(\bar f(x))},\ \bar f(x)\right) =
\left(\frac{A(x) - x\, Z(x)}{d_{00}\, A(x)},\ \frac{x}{A(x)}\right).$$

The pair on the left is the inverse of the Riordan array $(g, f)$. The hypothesis
$\bar f(f(x)) = x$ is not needed for the conclusion; it is kept to match the source.

Proves `Wanted` entry `riordan_array_inverse_via_a_and_z_sequences`.

Source: Paul Barry and Aoife Hennessy, "Meixner-Type Results for Riordan Arrays and
Associated Integer Sequences," Journal of Integer Sequences 13 (2010), Article 10.9.4,
Lemma (label `Lemma`), lines 280-283,
<https://cs.uwaterloo.ca/journals/JIS/VOL13/Barry5/barry96s.tex>.
The paper attributes this formula to Luzon.
-/
theorem riordan_array_inverse_via_a_and_z_sequences
  {K : Type*} [Field K]
  (g f A Z fInv : PowerSeries K)
  (d₀₀ : K)
  (hd₀₀ : PowerSeries.constantCoeff g = d₀₀)
  (hd₀₀_ne : d₀₀ ≠ 0)
  (hf₀ : PowerSeries.constantCoeff f = 0)
  (hA₀ : PowerSeries.constantCoeff A ≠ 0)
  (hfInv₀ : PowerSeries.constantCoeff fInv = 0)
  (hA : f = (PowerSeries.X : PowerSeries K) * PowerSeries.subst f A)
  (hcomp_left : PowerSeries.subst fInv f = (PowerSeries.X : PowerSeries K))
  (hcomp_right : PowerSeries.subst f fInv = (PowerSeries.X : PowerSeries K))
  (hZ : g = PowerSeries.C (R := K) d₀₀ *
    ((1 - PowerSeries.X * PowerSeries.subst f Z : PowerSeries K)⁻¹)) :
  (((PowerSeries.subst fInv g)⁻¹, fInv) : PowerSeries K × PowerSeries K) =
    ((A - PowerSeries.X * Z) *
      ((PowerSeries.C (R := K) d₀₀ * A : PowerSeries K)⁻¹),
      (PowerSeries.X : PowerSeries K) * A⁻¹) := by
  have _hcomp_right := hcomp_right
  exact riordan_array_inverse_via_a_and_z_sequences_general g f A Z fInv d₀₀ hd₀₀ hd₀₀_ne hf₀ hA₀
    hfInv₀ hA hcomp_left hZ

end MetaMathlibExt
