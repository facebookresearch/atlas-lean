/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MetaMathlibExt

/-- **Peart–Woodson triple factorization of Riordan arrays.** Let $b$ be an integer, let
$\varepsilon$, $\delta$ and $\lambda$ be real numbers, and let $g$ and $f$ be formal power series
over $\mathbb{R}$ with $g(0) = 1$ and $f(0) = 0$. Write $r_{n,k}$ for the coefficient of $x^n$
in $g f^k$, and suppose that for all natural numbers $n$ and $k$

$$r_{n+1,0} = (b + \varepsilon)\, r_{n,0} + (\lambda + \delta)\, r_{n,1},$$

$$r_{n+1,k+1} = r_{n,k} + b\, r_{n,k+1} + \lambda\, r_{n,k+2},$$

that is, the Riordan array $(g, f)$ has dot diagram
$[b + \varepsilon, \lambda + \delta; 1, b, \lambda]$. With the Riordan product
$(p_1, p_2) \ast (q_1, q_2) = (p_1 \cdot q_1(p_2),\, q_2(p_2))$, let
$P_b = \bigl(1/(1 - bx),\, x/(1 - bx)\bigr)$ and
$C_\lambda = \bigl(c(\lambda x^2),\, x\, c(\lambda x^2)\bigr)$, where
$c(x) = \sum_{m \ge 0} C_m x^m$ is the generating function of the Catalan numbers $C_m$, and let
$F_{\varepsilon,\delta} = \bigl(1/(1 - \varepsilon x - \delta x^2),\, x\bigr)$. Then
$(g, f) = (P_b \ast C_\lambda) \ast F_{\varepsilon,\delta}$.

Source: Cameron and Nkwanta, Riordan multiplication at lines 113–117 and the dot-diagram
recursions at lines 124–138.

Proves `Wanted` entry `triple_factorization_of_dot_diagram`.

Source: Naiomi T. Cameron and Asamoah Nkwanta, *On Some (Pseudo) Involutions
in the Riordan Group*, Journal of Integer Sequences 8 (2005), Article 05.3.7,
Triple Factorization theorem due to Peart and Woodson, line 339, reused in
the proof at line 373,
<https://cs.uwaterloo.ca/journals/JIS/VOL8/Cameron/cameron46.tex>.
-/
theorem triple_factorization_of_dot_diagram
    (b : ℤ) (ε δ lam : ℝ) (g f : PowerSeries ℝ)
    (hg : PowerSeries.constantCoeff g = 1)
    (hf : PowerSeries.constantCoeff f = 0) :
    let coeff := fun (p : PowerSeries ℝ) (n : ℕ) => PowerSeries.coeff n p
    let entry := fun (n k : ℕ) => coeff (g * f ^ k) n
    let hasDot :=
      (∀ n : ℕ, entry (n + 1) 0 = ((b : ℝ) + ε) * entry n 0 + (lam + δ) * entry n 1) ∧
      (∀ n k : ℕ, entry (n + 1) (k + 1) =
        entry n k + (b : ℝ) * entry n (k + 1) + lam * entry n (k + 2))
    let compose := fun (p q : PowerSeries ℝ) => PowerSeries.subst q p
    let mul := fun (p q : PowerSeries ℝ × PowerSeries ℝ) =>
      (p.1 * compose q.1 p.2, compose q.2 p.2)
    let X : PowerSeries ℝ := PowerSeries.X
    let cat : PowerSeries ℝ := PowerSeries.mk fun n => (catalan n : ℝ)
    let catLam := compose cat (PowerSeries.C lam * X ^ 2)
    let Pb : PowerSeries ℝ × PowerSeries ℝ :=
      ((1 - PowerSeries.C (b : ℝ) * X)⁻¹,
       X * (1 - PowerSeries.C (b : ℝ) * X)⁻¹)
    let CLam : PowerSeries ℝ × PowerSeries ℝ := (catLam, X * catLam)
    let Fεδ : PowerSeries ℝ × PowerSeries ℝ :=
      ((1 - PowerSeries.C ε * X - PowerSeries.C δ * X ^ 2)⁻¹, X)
    hasDot → (g, f) = mul (mul Pb CLam) Fεδ := by
  rintro coeff entry hasDot compose mul X cat catLam Pb CLam Fεδ ⟨hcol0, hcol⟩
  -- The first two column recursions, as equations of generating functions.
  have hG0 : g = 1 + PowerSeries.X * (PowerSeries.C ((b : ℝ) + ε) * g
      + PowerSeries.C (lam + δ) * (g * f)) := by
    ext (_ | n)
    · simp [hg]
    · simpa [entry, coeff, PowerSeries.coeff_succ_X_mul, -map_add, LinearMap.map_add]
        using hcol0 n
  have hG1 : g * f = PowerSeries.X * (g + PowerSeries.C (b : ℝ) * (g * f)
      + PowerSeries.C lam * (g * f ^ 2)) := by
    ext (_ | n)
    · simp [hf]
    · simpa [entry, coeff, PowerSeries.coeff_succ_X_mul] using hcol n 0
  -- Functional equations for g and f.
  have hE1 : g * (1 - PowerSeries.C ((b : ℝ) + ε) * PowerSeries.X
      - PowerSeries.C (lam + δ) * PowerSeries.X * f) = 1 := by
    linear_combination hG0
  have hE2 : f = PowerSeries.X * (1 + PowerSeries.C (b : ℝ) * f + PowerSeries.C lam * f ^ 2) :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hE1) (by linear_combination hG1)
  -- The two geometric-series inverses.
  have hU := PowerSeries.inv_mul_cancel (1 - PowerSeries.C (b : ℝ) * PowerSeries.X) (by simp)
  have hV := PowerSeries.inv_mul_cancel
    (1 - PowerSeries.C ε * PowerSeries.X - PowerSeries.C δ * PowerSeries.X ^ 2) (by simp)
  set U : PowerSeries ℝ := (1 - PowerSeries.C (b : ℝ) * PowerSeries.X)⁻¹
  set S : PowerSeries ℝ := PowerSeries.subst (PowerSeries.X * U) catLam
  -- The Catalan equation, pushed through the two substitutions.
  have hQsub : PowerSeries.HasSubst (PowerSeries.C lam * PowerSeries.X ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hPsub : PowerSeries.HasSubst (PowerSeries.X * U) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hcat : PowerSeries.map (Nat.castRingHom ℝ) PowerSeries.catalanSeries = cat := by
    ext n
    simp [cat]
  have hS : S ^ 2 * (PowerSeries.C lam * (PowerSeries.X * U) ^ 2) + 1 = S := by
    have h := congrArg (fun p => PowerSeries.substAlgHom hPsub (PowerSeries.substAlgHom hQsub
      (PowerSeries.map (Nat.castRingHom ℝ) p))) PowerSeries.catalanSeries_sq_mul_X_add_one
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, hcat,
      PowerSeries.substAlgHom_X] at h
    simp only [PowerSeries.coe_substAlgHom, PowerSeries.subst_C] at h
    exact h
  -- The second component of the middle product satisfies the same equation as f, so it is f.
  have hfS : PowerSeries.X * U * S = f := by
    have hne : 1 - PowerSeries.X * (PowerSeries.C (b : ℝ)
        + PowerSeries.C lam * (PowerSeries.X * U * S + f)) ≠ 0 := fun h => by
      simpa using congrArg PowerSeries.constantCoeff h
    refine mul_right_cancel₀ hne ?_
    linear_combination PowerSeries.X * S * hU - PowerSeries.X * hS - hE2
  have hF : PowerSeries.subst (PowerSeries.X * U) (PowerSeries.X * catLam) = f := by
    rw [PowerSeries.subst_mul hPsub, PowerSeries.subst_X hPsub, hfS]
  -- The last factor's first component, substituted at f, is the expected inverse.
  have hfsub : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  set V : PowerSeries ℝ :=
    (1 - PowerSeries.C ε * PowerSeries.X - PowerSeries.C δ * PowerSeries.X ^ 2)⁻¹
  have hW : PowerSeries.subst f V * (1 - PowerSeries.C ε * f - PowerSeries.C δ * f ^ 2) = 1 := by
    have h := congrArg (PowerSeries.substAlgHom hfsub) hV
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.substAlgHom_X] at h
    simp only [PowerSeries.coe_substAlgHom, PowerSeries.subst_C] at h
    exact h
  -- g and the first component of the triple product are inverse to the same series.
  have hg' : g = U * S * PowerSeries.subst f V := by
    subst hfS
    simp only [map_add] at hE1
    linear_combination U * S * PowerSeries.subst (PowerSeries.X * U * S) V * hE1
      - g * (PowerSeries.subst (PowerSeries.X * U * S) V * (S * hU - hS) + hW)
  change (g, f) = (U * S * PowerSeries.subst (PowerSeries.subst _ (PowerSeries.X * catLam)) V,
    PowerSeries.subst (PowerSeries.subst _ (PowerSeries.X * catLam)) PowerSeries.X)
  rw [hF, PowerSeries.subst_X hfsub, ← hg']

end MetaMathlibExt

end
