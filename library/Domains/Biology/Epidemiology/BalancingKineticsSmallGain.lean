/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# A small-gain dissipation inequality for balancing kinetics, and the SIR model

A network with balancing kinetics has states $x_1, \dots, x_n \ge 0$ on a ring (indices modulo
$n$) and inputs $w_i$, with

$$\dot x_i = -\eta_{i-1,i}(x) + \sigma_{i,i-1}(x) - \eta_{i+1,i}(x) + \sigma_{i,i+1}(x) -
  \theta_i(x_i) + \kappa_i(w_i),$$

where consuming $x_i$ at the nonnegative rate $\eta_{j,i}$ produces the neighbour $x_j$ at the rate
$\sigma_{j,i}$, and the conversion bounds $\sigma_{i,j} \le \ell_{i,j}\,\eta_{i,j}$ hold for
$j = i \pm 1$ with gains $\ell_{i,j} > 0$. When every two-cycle has gain
$\ell_{i,i+1}\ell_{i+1,i} \le 1$ and, for some $k$,
$\ell_{k,k+1}\ell_{k+1,k} \le \prod_i \ell_{i,i+1}/\ell_{i+1,i} \le 1/(\ell_{k,k+1}\ell_{k+1,k})$,
the linear function $V(x) = \sum_i \lambda_i x_i$ with the positive weights
$\lambda_i = \prod_{j=k+2}^{i} \sqrt{\ell_{j-1,j}/\ell_{j,j-1}}$ ($i = k+1, \dots, k+n$)
satisfies the dissipation inequality

$$\sum_i \lambda_i \dot x_i \le -\sum_i \lambda_i \theta_i(x_i) + \sum_i \lambda_i \kappa_i(w_i).$$

For the SIR model with recruitment $B(t)$ and death rate $\mu$, the total population $S + I + R$
satisfies $\tfrac{d}{dt}(S + I + R) = B - \mu(S + I + R)$. The integral input-to-state stability
conclusions that these dissipation inequalities give are not formalized here.

## Main results

* `balancingKinetics_dissipation`: the weights are positive and the dissipation inequality holds.
* `sir_hasDerivAt_totalPopulation`: the total population of the SIR model satisfies
  $\dot V = B - \mu V$.

## Conventions

The ring indices are `ZMod n`; the rates `η j i x` and `σ j i x` are indexed as $\eta_{j,i}(x)$ and
$\sigma_{j,i}(x)$; the weight $\lambda_i$ is the product over `Finset.range (i - (k + 1)).val`, so
that $\lambda_{k+1} = 1$.

## References

* [H. Ito, *Interpreting models of infectious diseases in terms of integral input-to-state
  stability* (Section "A Small-Gain Theorem for Generalized Balancing Kinetics", Section "SIR
  Model")][ito2020interpreting] (not read; unverified)
-/

public section

namespace Domains.Biology.Epidemiology.BalancingKineticsSmallGain

open Finset

variable {n : ℕ} [NeZero n]

/-- In `ZMod n`, the cast of `n - 1` is `-1`. -/
private theorem natCast_pred_eq_neg_one : ((n - 1 : ℕ) : ZMod n) = -1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨m, rfl⟩
  have h : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self _
  push_cast at h
  simp only [Nat.succ_sub_one]
  linear_combination h

/-- Counting from `k + 1` around the ring, `i + 1` comes one step after `i`, for `i ≠ k`. -/
private theorem val_sub_add_one (k i : ZMod n) (hik : i ≠ k) :
    (i + 1 - (k + 1)).val = (i - (k + 1)).val + 1 := by
  have h : i + 1 - (k + 1) = (i - (k + 1)) + 1 := by ring
  have hn1 : 1 < n := by
    rcases Nat.lt_or_ge 1 n with h | h
    · exact h
    · exfalso
      have hn : n = 1 := le_antisymm h (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))
      subst hn
      exact hik (Subsingleton.elim _ _)
  rw [h, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn1]
  apply Nat.mod_eq_of_lt
  have hlt : (i - (k + 1)).val < n := ZMod.val_lt _
  have hne : (i - (k + 1)).val ≠ n - 1 := by
    intro heq
    apply hik
    have : ((i - (k + 1)).val : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by rw [heq]
    rw [ZMod.natCast_zmod_val, natCast_pred_eq_neg_one] at this
    linear_combination this
  omega

/-- A product over the ring, starting from `k + 1`. -/
private theorem prod_range_add (k : ZMod n) (f : ZMod n → ℝ) :
    ∏ t ∈ range n, f (k + 1 + t) = ∏ j, f j := by
  refine Finset.prod_nbij' (fun t => k + 1 + (t : ZMod n)) (fun j => (j - (k + 1)).val)
    (fun t _ => mem_univ _) (fun j _ => mem_range.2 (ZMod.val_lt _)) (fun t ht => ?_)
    (fun j _ => by rw [ZMod.natCast_zmod_val, add_sub_cancel]) (fun t _ => rfl)
  simp only [add_sub_cancel_left]
  exact ZMod.val_cast_of_lt (mem_range.1 ht)

/-- The weights are positive and make every transfer coefficient nonpositive:
$\lambda_i \ell_{i,i+1} \le \lambda_{i+1}$ and $\lambda_{i+1} \ell_{i+1,i} \le \lambda_i$. -/
private theorem weights_spec (ℓ : ZMod n → ZMod n → ℝ)
    (hℓ : ∀ i, 0 < ℓ i (i + 1) ∧ 0 < ℓ (i + 1) i) (k : ZMod n)
    (h1 : ∀ i, ℓ i (i + 1) * ℓ (i + 1) i ≤ 1)
    (h2 : ℓ k (k + 1) * ℓ (k + 1) k ≤ ∏ i, ℓ i (i + 1) / ℓ (i + 1) i ∧
      ∏ i, ℓ i (i + 1) / ℓ (i + 1) i ≤ 1 / (ℓ k (k + 1) * ℓ (k + 1) k))
    (lam : ZMod n → ℝ)
    (hlam : ∀ i, lam i = ∏ t ∈ range (i - (k + 1)).val,
      √(ℓ (k + 1 + t) (k + 1 + t + 1) / ℓ (k + 1 + t + 1) (k + 1 + t))) :
    (∀ i, 0 < lam i) ∧ (∀ i, lam i * ℓ i (i + 1) ≤ lam (i + 1)) ∧
      ∀ i, lam (i + 1) * ℓ (i + 1) i ≤ lam i := by
  set r : ZMod n → ℝ := fun i => √(ℓ i (i + 1) / ℓ (i + 1) i) with hr
  have hrpos : ∀ i, 0 < r i := fun i => Real.sqrt_pos.2 (div_pos (hℓ i).1 (hℓ i).2)
  have hlam' : ∀ i, lam i = ∏ t ∈ range (i - (k + 1)).val, r (k + 1 + t) := hlam
  have hpos : ∀ i, 0 < lam i := fun i => by
    rw [hlam']
    exact prod_pos fun t _ => hrpos _
  have hstep : ∀ i, i ≠ k → lam (i + 1) = lam i * r i := by
    intro i hik
    rw [hlam', hlam', val_sub_add_one k i hik, prod_range_succ, ZMod.natCast_zmod_val,
      add_sub_cancel]
  have hk1 : lam (k + 1) = 1 := by
    rw [hlam', sub_self, ZMod.val_zero, prod_range_zero]
  have hkk : lam k * r k = ∏ j, r j := by
    have hv : (k - (k + 1)).val = n - 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      rw [show k - (k + 1) = -1 by ring, ZMod.val_neg_one, Nat.succ_sub_one]
    rw [hlam', hv, ← prod_range_add k r]
    have hn : range n = range ((n - 1) + 1) := by
      congr 1
      have := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    rw [hn, prod_range_succ]
    congr 2
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)), Nat.cast_one, ZMod.natCast_self]
    ring
  have hsq : (∏ j, r j) ^ 2 = ∏ i, ℓ i (i + 1) / ℓ (i + 1) i := by
    rw [← prod_pow]
    exact prod_congr rfl fun i _ => Real.sq_sqrt (div_pos (hℓ i).1 (hℓ i).2).le
  have hrsq : ∀ i, r i ^ 2 = ℓ i (i + 1) / ℓ (i + 1) i := fun i =>
    Real.sq_sqrt (div_pos (hℓ i).1 (hℓ i).2).le
  have hP : 0 < ∏ j, r j := prod_pos fun j _ => hrpos j
  have hlamk : lam k = (∏ j, r j) / r k := by
    rw [eq_div_iff (hrpos k).ne']
    exact hkk
  refine ⟨hpos, fun i => ?_, fun i => ?_⟩
  · have ha := (hℓ i).1
    have hb := (hℓ i).2
    by_cases hik : i = k
    · subst hik
      rw [hk1, hlamk, div_mul_eq_mul_div, div_le_one (hrpos i)]
      rw [← pow_le_pow_iff_left₀ (mul_pos hP ha).le (hrpos i).le two_ne_zero, mul_pow, hsq,
        hrsq, le_div_iff₀ hb]
      have h := h2.2
      rw [le_div_iff₀ (mul_pos ha hb)] at h
      nlinarith
    · rw [hstep i hik]
      have : ℓ i (i + 1) ≤ r i := by
        rw [← pow_le_pow_iff_left₀ ha.le (hrpos i).le two_ne_zero, hrsq, le_div_iff₀ hb]
        nlinarith [h1 i]
      exact mul_le_mul_of_nonneg_left this (hpos i).le
  · have ha := (hℓ i).1
    have hb := (hℓ i).2
    by_cases hik : i = k
    · subst hik
      rw [hk1, hlamk, one_mul, le_div_iff₀ (hrpos i)]
      rw [← pow_le_pow_iff_left₀ (mul_pos hb (hrpos i)).le hP.le two_ne_zero, mul_pow, hsq, hrsq]
      have : ℓ (i + 1) i ^ 2 * (ℓ i (i + 1) / ℓ (i + 1) i) = ℓ i (i + 1) * ℓ (i + 1) i := by
        field_simp
      rw [this]
      exact h2.1
    · rw [hstep i hik, mul_assoc]
      have : r i * ℓ (i + 1) i ≤ 1 := by
        rw [← pow_le_pow_iff_left₀ (mul_pos (hrpos i) hb).le zero_le_one two_ne_zero, mul_pow,
          hrsq, one_pow]
        have : ℓ i (i + 1) / ℓ (i + 1) i * ℓ (i + 1) i ^ 2 = ℓ i (i + 1) * ℓ (i + 1) i := by
          field_simp
        rw [this]
        exact h1 i
      calc lam i * (r i * ℓ (i + 1) i) ≤ lam i * 1 := mul_le_mul_of_nonneg_left this (hpos i).le
        _ = lam i := mul_one _

/-- **Dissipation inequality for balancing kinetics under the small-gain conditions.** On a ring
of $n \ge 1$ states $x_i \ge 0$ (indices modulo $n$) with inputs $w_i$, let consumption of $x_i$ at
the rate $\eta_{j,i}(x) \ge 0$ produce the neighbour $x_j$ at the rate $\sigma_{j,i}(x)$, for
$j = i \pm 1$, and let

$$\dot x_i = -\eta_{i-1,i}(x) + \sigma_{i,i-1}(x) - \eta_{i+1,i}(x) + \sigma_{i,i+1}(x) -
  \theta_i(x_i) + \kappa_i(w_i).$$

Assume the conversion bounds $\sigma_{i,j}(x) \le \ell_{i,j}\,\eta_{i,j}(x)$ for $j = i \pm 1$
and all $x \ge 0$, with gains $\ell_{i,i+1}, \ell_{i+1,i} > 0$, that every two-cycle has gain
$\ell_{i,i+1}\ell_{i+1,i} \le 1$, and that for some index $k$

$$\ell_{k,k+1}\ell_{k+1,k} \le \prod_{i} \frac{\ell_{i,i+1}}{\ell_{i+1,i}} \le
  \frac{1}{\ell_{k,k+1}\ell_{k+1,k}}.$$

Then the weights $\lambda_i = \prod_{j=k+2}^{i} \sqrt{\ell_{j-1,j}/\ell_{j,j-1}}$, for
$i = k+1, \dots, k+n$, are positive, and $V(x) = \sum_i \lambda_i x_i$ satisfies, for all $x \ge 0$
and all inputs $w$,

$$\sum_i \lambda_i \dot x_i \le -\sum_i \lambda_i \theta_i(x_i) + \sum_i \lambda_i \kappa_i(w_i).$$

The page states the conditions for gains $\ell_{i,j} \ge 0$; positive gains are assumed here.

Source: Derived here from the repository page
[Small-gain theorem for balancing kinetics and input-to-state stability of the SIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/stability-methods-for-epidemic-models/integral-input-to-state-stability-of-epidemic-models/small-gain-theorem-for-balancing-kinetics-and-iss-of-the-sir-model.md),
which credits [H. Ito, *Interpreting models of infectious diseases in terms of integral
input-to-state stability* (Section "A Small-Gain Theorem for Generalized Balancing Kinetics",
Section "SIR Model")][ito2020interpreting] (not read; unverified). -/
theorem balancingKinetics_dissipation (η σ : ZMod n → ZMod n → (ZMod n → ℝ) → ℝ)
    (θ κ : ZMod n → ℝ → ℝ) (ℓ : ZMod n → ZMod n → ℝ)
    (hℓ : ∀ i, 0 < ℓ i (i + 1) ∧ 0 < ℓ (i + 1) i)
    (hη : ∀ x : ZMod n → ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ η (i - 1) i x ∧ 0 ≤ η (i + 1) i x)
    (hσ : ∀ x : ZMod n → ℝ, (∀ i, 0 ≤ x i) → ∀ i,
      σ i (i - 1) x ≤ ℓ i (i - 1) * η i (i - 1) x ∧ σ i (i + 1) x ≤ ℓ i (i + 1) * η i (i + 1) x)
    (k : ZMod n) (h1 : ∀ i, ℓ i (i + 1) * ℓ (i + 1) i ≤ 1)
    (h2 : ℓ k (k + 1) * ℓ (k + 1) k ≤ ∏ i, ℓ i (i + 1) / ℓ (i + 1) i ∧
      ∏ i, ℓ i (i + 1) / ℓ (i + 1) i ≤ 1 / (ℓ k (k + 1) * ℓ (k + 1) k))
    (lam : ZMod n → ℝ)
    (hlam : ∀ i, lam i = ∏ t ∈ range (i - (k + 1)).val,
      √(ℓ (k + 1 + t) (k + 1 + t + 1) / ℓ (k + 1 + t + 1) (k + 1 + t))) :
    (∀ i, 0 < lam i) ∧ ∀ x w : ZMod n → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i, lam i * (-η (i - 1) i x + σ i (i - 1) x - η (i + 1) i x + σ i (i + 1) x -
          θ i (x i) + κ i (w i)) ≤
        -∑ i, lam i * θ i (x i) + ∑ i, lam i * κ i (w i) := by
  obtain ⟨hpos, hfwd, hbwd⟩ := weights_spec ℓ hℓ k h1 h2 lam hlam
  refine ⟨hpos, fun x w hx => ?_⟩
  -- production of `x i` from `x (i + 1)` is paid for by the consumption of `x (i + 1)`
  have hf : ∑ i, lam i * σ i (i + 1) x ≤ ∑ i, lam i * η (i - 1) i x := by
    calc ∑ i, lam i * σ i (i + 1) x ≤ ∑ i, lam (i + 1) * η i (i + 1) x := by
          refine sum_le_sum fun i _ => ?_
          have hη' : 0 ≤ η i (i + 1) x := by
            simpa using (hη x hx (i + 1)).1
          calc lam i * σ i (i + 1) x ≤ lam i * (ℓ i (i + 1) * η i (i + 1) x) :=
                mul_le_mul_of_nonneg_left (hσ x hx i).2 (hpos i).le
            _ = lam i * ℓ i (i + 1) * η i (i + 1) x := by ring
            _ ≤ lam (i + 1) * η i (i + 1) x := mul_le_mul_of_nonneg_right (hfwd i) hη'
      _ = ∑ i, lam i * η (i - 1) i x := by
          refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => ?_
          simp
  -- production of `x i` from `x (i - 1)` is paid for by the consumption of `x (i - 1)`
  have hb : ∑ i, lam i * σ i (i - 1) x ≤ ∑ i, lam i * η (i + 1) i x := by
    calc ∑ i, lam i * σ i (i - 1) x ≤ ∑ i, lam (i - 1) * η i (i - 1) x := by
          refine sum_le_sum fun i _ => ?_
          have hη' : 0 ≤ η i (i - 1) x := by
            simpa using (hη x hx (i - 1)).2
          have hb' : lam i * ℓ i (i - 1) ≤ lam (i - 1) := by
            simpa using hbwd (i - 1)
          calc lam i * σ i (i - 1) x ≤ lam i * (ℓ i (i - 1) * η i (i - 1) x) :=
                mul_le_mul_of_nonneg_left (hσ x hx i).1 (hpos i).le
            _ = lam i * ℓ i (i - 1) * η i (i - 1) x := by ring
            _ ≤ lam (i - 1) * η i (i - 1) x := mul_le_mul_of_nonneg_right hb' hη'
      _ = ∑ i, lam i * η (i + 1) i x := by
          refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun i => ?_
          simp
  have hsplit : ∑ i, lam i * (-η (i - 1) i x + σ i (i - 1) x - η (i + 1) i x + σ i (i + 1) x -
      θ i (x i) + κ i (w i)) = (∑ i, lam i * σ i (i - 1) x - ∑ i, lam i * η (i + 1) i x) +
      (∑ i, lam i * σ i (i + 1) x - ∑ i, lam i * η (i - 1) i x) - ∑ i, lam i * θ i (x i) +
      ∑ i, lam i * κ i (w i) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hsplit]
  linarith

/-- **Derivative of the total population of the SIR model with recruitment.** Let
$S, I, R$ solve the SIR model with time-varying recruitment $B(t)$, death rate $\mu$, transmission
rate $\beta$ and recovery rate $\gamma$:

$$\dot S = B - \mu S - \beta I S, \qquad \dot I = \beta I S - (\gamma + \mu) I, \qquad
  \dot R = \gamma I - \mu R.$$

Then the total population $V = S + I + R$ satisfies $\dot V = B - \mu V$: infection moves mass from
$S$ to $I$ and recovery from $I$ to $R$ with unit conversion, so these transfers cancel in $V$.

Source: Derived here from the repository page
[Small-gain theorem for balancing kinetics and input-to-state stability of the SIR model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/stability-methods-for-epidemic-models/integral-input-to-state-stability-of-epidemic-models/small-gain-theorem-for-balancing-kinetics-and-iss-of-the-sir-model.md),
which credits [H. Ito, *Interpreting models of infectious diseases in terms of integral
input-to-state stability* (Section "A Small-Gain Theorem for Generalized Balancing Kinetics",
Section "SIR Model")][ito2020interpreting] (not read; unverified). -/
theorem sir_hasDerivAt_totalPopulation {S I R B : ℝ → ℝ} {μ β γ t : ℝ}
    (hS : HasDerivAt S (B t - μ * S t - β * I t * S t) t)
    (hI : HasDerivAt I (β * I t * S t - (γ + μ) * I t) t)
    (hR : HasDerivAt R (γ * I t - μ * R t) t) :
    HasDerivAt (fun s => S s + I s + R s) (B t - μ * (S t + I t + R t)) t := by
  exact ((hS.add hI).add hR).congr_deriv (by ring)

end Domains.Biology.Epidemiology.BalancingKineticsSmallGain
