/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.ScaledNatExp
public import MathlibExt.Probability.Distributions.PoissonGamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-point upper bounds for Poisson tails

On natural numbers read at scale `2 ^ 30` (`MathlibExt.Analysis.Numerical.ScaledNat`), the
evaluator `ScaledNat.poisTailUb a i` bounds the upper tail `P(K ≥ i)` of a Poisson variable
`K` with mean `r` from above whenever `0 ≤ r ≤ toReal a`
(`ScaledNat.poissonMeasure_real_Ici_le_toReal_poisTailUb`). It takes the smaller of two
bounds: `1 - e^{-a} ∑_{j < i} a^j / j!` with the partial sum rounded down and the exponential
rounded up (for `i ≤ 35` and `a ≤ 15`), and the first five terms of the tail series plus a
geometric bound on the rest, divided by a lower bound of `e^a`. It computes on natural numbers
only, so concrete bounds follow by `decide +kernel`.
-/

@[expose] public section

open scoped NNReal

namespace ScaledNat

namespace Internal

/-- The Poisson upper tail `1 - e^{-λ} ∑_{j < i} λ^j / j!`, equal to `1` for `i = 0`. -/
private noncomputable def realTail (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => 1 - Real.exp (-lam) * ∑ k ∈ Finset.range (i + 1), lam ^ k / (k.factorial : ℝ)

/-- Rounded-down partial sums of `∑ λ ^ j / j!`, one term per step. -/
def poisCdfDnLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | n + 1, k, lam, term, acc =>
      letVal (mulDown term lam / k) fun t' =>
      poisCdfDnLoop n (k + 1) lam t' (acc + t')

/-- Rounded-up terms `λ ^ j / j!`, one factor per step. -/
def poisTermUp : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, term => term
  | n + 1, k, lam, term =>
      letVal ((mulUp term lam + k - 1) / k) fun t' =>
      poisTermUp n (k + 1) lam t'

/-- Poisson tail bound `1 - e^{-λ} ∑_{j ≤ i} λ^j / j!` for small `i` and `λ`, else `1`. -/
def poisTailUbSmall (a i' : ℕ) : ℕ :=
  match (i' + 1).ble 35 && a.ble (15 * scale) with
  | true =>
      letVal (poisCdfDnLoop i' 1 a scale scale) fun ps =>
      subDown scale (divDown ps (expUb a))
  | false => scale

/-- Rounded-up next Poisson term `tm λ / (m + 1)`. -/
def poisStepUp (a m tm : ℕ) : ℕ := (mulUp tm a + m) / (m + 1)

/-- Rounded-up sum of `n` terms `λ ^ j / j!` from `j = m`, plus a geometric bound on the rest. -/
def poisTailSumUp : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, m, a, term, acc => acc + divUp term (scale - (a + m - 1) / m)
  | n + 1, m, a, term, acc =>
      letVal term fun term =>
      poisTailSumUp n (m + 1) a (poisStepUp a m term) (acc + term)

/-- Poisson tail bound from the first terms of the tail and a geometric remainder, else `1`. -/
def poisTailUbLarge (a i' : ℕ) : ℕ :=
  if a < (i' + 6) * scale then
    if (a + i' + 5) / (i' + 6) < scale then
      divUp (poisTailSumUp 5 (i' + 1) a (poisTermUp (i' + 1) 1 a scale) 0) (expLb a)
    else scale
  else scale

end Internal

/-- An upper bound on `P(K ≥ i)` for `K ~ Poisson(r)` with `r ≤ toReal a`, on natural numbers. -/
def poisTailUb : ℕ → ℕ → ℕ
  | _, 0 => scale
  | 0, _ + 1 => 0
  | a' + 1, i' + 1 =>
      min (Internal.poisTailUbSmall (a' + 1) i') (Internal.poisTailUbLarge (a' + 1) i')

namespace Internal

private lemma hasDerivAt_realTail (i : ℕ) (x : ℝ) :
    HasDerivAt (fun t => realTail t (i + 1))
      (Real.exp (-x) * (x ^ i / (i.factorial : ℝ))) x := by
  have hS : HasDerivAt (fun t => ∑ k ∈ Finset.range (i + 1), t ^ k / (k.factorial : ℝ))
      (∑ k ∈ Finset.range i, x ^ k / (k.factorial : ℝ)) x := by
    induction i with
    | zero =>
        have hfun : (fun t : ℝ => ∑ k ∈ Finset.range 1, t ^ k / (k.factorial : ℝ)) =
            fun _ => (1 : ℝ) := by
          ext t; simp
        rw [hfun, Finset.range_zero, Finset.sum_empty]
        exact hasDerivAt_const x (1 : ℝ)
    | succ j ih =>
        have heq : (fun t => ∑ k ∈ Finset.range (j + 2), t ^ k / (k.factorial : ℝ)) =
            fun t => (∑ k ∈ Finset.range (j + 1), t ^ k / (k.factorial : ℝ)) +
              t ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          ext t; exact Finset.sum_range_succ _ _
        rw [heq, Finset.sum_range_succ]
        have hterm : HasDerivAt (fun t => t ^ (j + 1) / ((j + 1).factorial : ℝ))
            (x ^ j / (j.factorial : ℝ)) x := by
          have hp := (hasDerivAt_pow (j + 1) x).div_const (((j + 1).factorial : ℕ) : ℝ)
          convert hp using 1
          rw [Nat.factorial_succ]
          push_cast
          field_simp
        exact ih.add hterm
  have hE : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
    have h := (hasDerivAt_neg x).exp
    simpa using h
  have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hE.mul hS)
  have hEq : (fun t => realTail t (i + 1)) =
      fun t => 1 - Real.exp (-t) * ∑ k ∈ Finset.range (i + 1), t ^ k / (k.factorial : ℝ) := rfl
  rw [hEq]
  convert h1 using 1
  rw [Finset.sum_range_succ]
  ring

private lemma poisCdfDnLoop_sound : ∀ (n k a term acc : ℕ) {lam : ℝ},
    0 ≤ lam → toReal a ≤ lam → 0 < k →
    toReal term ≤ lam ^ (k - 1) / ((k - 1).factorial : ℝ) →
    toReal acc ≤ ∑ j ∈ Finset.range k, lam ^ j / (j.factorial : ℝ) →
    toReal (poisCdfDnLoop n k a term acc) ≤
      ∑ j ∈ Finset.range (k + n), lam ^ j / (j.factorial : ℝ)
  | 0, k, _, _, acc, _, _, _, _, _, hacc => by simpa [poisCdfDnLoop] using hacc
  | n + 1, k, a, term, acc, lam, hlam0, halam, hk, hterm, hacc => by
      unfold poisCdfDnLoop; rw [letVal_eq]
      have ht1 : toReal (mulDown term a) ≤
          (lam ^ (k - 1) / ((k - 1).factorial : ℝ)) * lam :=
        toReal_mulDown_le_mul hterm halam
      have ht2 : toReal (mulDown term a / k) ≤ lam ^ k / (k.factorial : ℝ) := by
        refine le_trans (toReal_div_floor_le ht1) ?_
        have hkm : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        have hkR : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hkm.symm
        conv_rhs => rw [hkm, pow_succ, Nat.factorial_succ]
        push_cast
        rw [hkR]
        ring_nf; rfl
      have hacc' : toReal (acc + mulDown term a / k) ≤
          ∑ j ∈ Finset.range (k + 1), lam ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_range_succ, toReal_add]
        linarith
      have ih := poisCdfDnLoop_sound n (k + 1) a (mulDown term a / k) (acc + mulDown term a / k)
        hlam0 halam (Nat.succ_pos k) (by simpa using ht2) hacc'
      rwa [show k + 1 + n = k + (n + 1) by omega] at ih

private lemma poisTermUp_sound : ∀ (n k a term : ℕ) {lam : ℝ},
    0 ≤ lam → lam ≤ toReal a → 0 < k →
    lam ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ toReal term →
    lam ^ (k - 1 + n) / ((k - 1 + n).factorial : ℝ) ≤ toReal (poisTermUp n k a term)
  | 0, k, _, _, _, _, _, _, hterm => by simpa [poisTermUp] using hterm
  | n + 1, k, a, term, lam, hlam0, hlma, hk, hterm => by
      unfold poisTermUp; rw [letVal_eq]
      have ht1 : (lam ^ (k - 1) / ((k - 1).factorial : ℝ)) * lam ≤ toReal (mulUp term a) :=
        mul_le_toReal_mulUp hterm hlam0 hlma
      have ht2 : lam ^ k / (k.factorial : ℝ) ≤ toReal ((mulUp term a + k - 1) / k) := by
        have heq : mulUp term a + (k - 1) = mulUp term a + k - 1 := by omega
        refine le_trans ?_ (heq ▸ toReal_div_ceil_le ht1)
        have hkm : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        have hkR : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hkm.symm
        conv_lhs => rw [hkm, pow_succ, Nat.factorial_succ]
        push_cast
        rw [hkR]
        ring_nf; rfl
      have ih := poisTermUp_sound n (k + 1) a ((mulUp term a + k - 1) / k)
        hlam0 hlma (Nat.succ_pos k) (by simpa using ht2)
      rwa [show k + 1 - 1 + n = k - 1 + (n + 1) by omega] at ih

private lemma realTail_le_direct (lam : ℝ) (i : ℕ) (hlam : 0 ≤ lam)
    (hr : lam < (i + 6 : ℝ)) :
    realTail lam (i + 1) ≤
      (∑ j ∈ Finset.range 5, lam ^ (i + 1 + j) / ((i + 1 + j).factorial : ℝ) +
        (lam ^ (i + 6) / ((i + 6).factorial : ℝ)) / (1 - lam / (i + 6 : ℝ))) / Real.exp lam := by
  set n : ℕ := i + 6
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1m_pos : 0 < 1 - lam / (n : ℝ) := by
    have : lam / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hr)
    linarith
  set c : ℝ := (1 - lam / (n : ℝ))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr h1m_pos
  -- Auxiliary function h(t) = 1 - realTail t n + c * exp(-t) * t^n / n! has h'(t) >= 0.
  let h : ℝ → ℝ := fun t =>
    (1 - realTail t n) + c * (Real.exp (-t) * (t ^ n / (n.factorial : ℝ)))
  have hderiv : ∀ t : ℝ, HasDerivAt h
      (Real.exp (-t) * (t ^ (n - 1) / ((n - 1).factorial : ℝ)) *
        (c * (1 - t / (n : ℝ)) - 1)) t := by
    intro t
    have h1 : HasDerivAt (fun s => 1 - realTail s n)
        (-(Real.exp (-t) * (t ^ (n - 1) / ((n - 1).factorial : ℝ)))) t := by
      have hd := hasDerivAt_realTail (i + 5) t
      have h1' := (hasDerivAt_const t (1 : ℝ)).sub hd
      convert h1' using 1
      simp [n]
    have hE : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hP : HasDerivAt (fun s => s ^ n / (n.factorial : ℝ))
        (t ^ (n - 1) / ((n - 1).factorial : ℝ)) t := by
      have hp := (hasDerivAt_pow n t).div_const (n.factorial : ℝ)
      convert hp using 1
      have hns : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hns, Nat.factorial_succ]
      push_cast
      have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hns.symm
      rw [hcast]; field_simp
    have h2 := (hE.mul hP).const_mul c
    have hsum := h1.add h2
    convert hsum using 1
    have hns : n = (n - 1) + 1 := by omega
    have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hns.symm
    have htn : t ^ n / (n.factorial : ℝ) =
        (t ^ (n - 1) / ((n - 1).factorial : ℝ)) * (t / (n : ℝ)) := by
      conv_lhs => rw [hns, pow_succ, Nat.factorial_succ]
      push_cast; rw [hcast]; field_simp
    rw [htn]; ring
  have hmono : MonotoneOn h (Set.Icc 0 lam) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 lam) ?_ ?_ ?_
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have htle : t ≤ lam := le_of_lt ht.2
      have hge1 : 1 ≤ c * (1 - t / (n : ℝ)) := by
        have h1 : 1 - lam / (n : ℝ) ≤ 1 - t / (n : ℝ) := by
          gcongr
        calc (1 : ℝ) = c * (1 - lam / (n : ℝ)) := (inv_mul_cancel₀ (ne_of_gt h1m_pos)).symm
          _ ≤ c * (1 - t / (n : ℝ)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)
      have hsub_nn : 0 ≤ c * (1 - t / (n : ℝ)) - 1 := by linarith
      positivity
  have h0_le : h 0 ≤ h lam := hmono (Set.left_mem_Icc.mpr hlam) (Set.right_mem_Icc.mpr hlam) hlam
  have hh0 : h 0 = 1 := by
    have hsum0 : ∑ k ∈ Finset.range n, (0 : ℝ) ^ k / (k.factorial : ℝ) = 1 := by
      rw [show n = (i + 5) + 1 by omega, Finset.sum_range_succ']
      simp
    simp [h, realTail, n, hsum0]
  have hhlam : h lam = Real.exp (-lam) * (∑ k ∈ Finset.range n, lam ^ k / (k.factorial : ℝ) +
      (lam ^ n / (n.factorial : ℝ)) / (1 - lam / (n : ℝ))) := by
    simp only [h, realTail, n, c, sub_sub_cancel, div_eq_mul_inv]
    ring
  rw [hh0, hhlam] at h0_le
  have hsplit : ∑ k ∈ Finset.range n, lam ^ k / (k.factorial : ℝ) =
      (∑ k ∈ Finset.range (i + 1), lam ^ k / (k.factorial : ℝ)) +
        ∑ j ∈ Finset.range 5, lam ^ (i + 1 + j) / ((i + 1 + j).factorial : ℝ) := by
    rw [show n = (i + 1) + 5 by omega, Finset.sum_range_add]
  rw [hsplit] at h0_le
  have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
  rw [le_div_iff₀ hexp_pos]
  unfold realTail
  have hmul := mul_le_mul_of_nonneg_right h0_le (le_of_lt hexp_pos)
  have hcancel : Real.exp (-lam) * Real.exp lam = 1 := by rw [← Real.exp_add]; simp
  have hlhs : (1 - Real.exp (-lam) * ∑ k ∈ Finset.range (i + 1), lam ^ k / (k.factorial : ℝ)) *
      Real.exp lam = Real.exp lam - ∑ k ∈ Finset.range (i + 1), lam ^ k / (k.factorial : ℝ) := by
    rw [sub_mul, one_mul, mul_comm (Real.exp (-lam)), mul_assoc, hcancel, mul_one]
  have hrhs : Real.exp (-lam) *
      ((∑ k ∈ Finset.range (i + 1), lam ^ k / (k.factorial : ℝ)) +
        (∑ j ∈ Finset.range 5, lam ^ (i + 1 + j) / ((i + 1 + j).factorial : ℝ)) +
        (lam ^ n / (n.factorial : ℝ)) / (1 - lam / (n : ℝ))) * Real.exp lam =
      (∑ k ∈ Finset.range (i + 1), lam ^ k / (k.factorial : ℝ)) +
        (∑ j ∈ Finset.range 5, lam ^ (i + 1 + j) / ((i + 1 + j).factorial : ℝ)) +
        (lam ^ n / (n.factorial : ℝ)) / (1 - lam / (n : ℝ)) := by
    rw [mul_right_comm, hcancel, one_mul]
  rw [one_mul, hrhs] at hmul
  rw [hlhs]
  simp only [n] at hmul ⊢
  push_cast at hmul
  linarith

private lemma poisTail_step_up {a m tm : ℕ}
    (htm : (toReal a) ^ m / (m.factorial : ℝ) ≤ toReal tm) :
    (toReal a) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
      toReal ((mulUp tm a + m) / (m + 1)) := by
  have hx0 : 0 ≤ toReal a := toReal_nonneg a
  have hmul : ((toReal a) ^ m / (m.factorial : ℝ)) * toReal a ≤ toReal (mulUp tm a) :=
    mul_le_toReal_mulUp htm hx0 le_rfl
  have hdiv : ((toReal a) ^ m / (m.factorial : ℝ)) * toReal a / ((m + 1 : ℕ) : ℝ) ≤
      toReal ((mulUp tm a + m) / (m + 1)) := toReal_div_ceil_le (d := m + 1) hmul
  refine le_trans ?_ hdiv
  rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp; exact le_rfl

private lemma poisTailSumUp_sound : ∀ (n m a term acc : ℕ) {S0 : ℝ},
    0 < m + n →
    toReal a < ((m + n : ℕ) : ℝ) →
    (a + (m + n) - 1) / (m + n) < scale →
    (toReal a) ^ m / (m.factorial : ℝ) ≤ toReal term →
    S0 ≤ toReal acc →
    S0 + (∑ j ∈ Finset.range n, (toReal a) ^ (m + j) / ((m + j).factorial : ℝ)) +
      ((toReal a) ^ (m + n) / ((m + n).factorial : ℝ)) / (1 - toReal a / ((m + n : ℕ) : ℝ)) ≤
      toReal (poisTailSumUp n m a term acc)
  | 0, m, a, term, acc, S0, hm, hlt, hrlts, hterm, hacc => by
      simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hm hlt hrlts ⊢
      unfold poisTailSumUp
      have hr_ub : toReal a / (m : ℝ) ≤ toReal ((a + m - 1) / m) := by
        have h := toReal_div_ceil_le (d := m) (le_rfl (a := toReal a))
        have heq : a + (m - 1) = a + m - 1 := by omega
        rwa [heq] at h
      have h1mr : toReal (scale - (a + m - 1) / m) ≤ 1 - toReal a / (m : ℝ) := by
        unfold toReal
        rw [Nat.cast_sub (le_of_lt hrlts), sub_div, div_self (ne_of_gt cast_scale_pos)]
        unfold toReal at hr_ub; linarith
      have htail : ((toReal a) ^ m / (m.factorial : ℝ)) / (1 - toReal a / (m : ℝ)) ≤
          toReal (divUp term (scale - (a + m - 1) / m)) :=
        div_le_toReal_divUp hterm (Nat.sub_pos_of_lt hrlts) h1mr
      exact add_le_toReal_addUp hacc htail
  | n + 1, m, a, term, acc, S0, hmn, hlt, hrlts, hterm, hacc => by
      unfold poisTailSumUp; rw [letVal_eq]
      have heq : m + (n + 1) = (m + 1) + n := by omega
      have hstep : (toReal a) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ toReal (poisStepUp a m term) :=
        poisTail_step_up hterm
      have hacc' : S0 + (toReal a) ^ m / (m.factorial : ℝ) ≤ toReal (acc + term) :=
        add_le_toReal_addUp hacc hterm
      have ih := poisTailSumUp_sound n (m + 1) a (poisStepUp a m term) (acc + term)
        (heq ▸ hmn) (heq ▸ hlt) (heq ▸ hrlts) hstep hacc'
      have hsum : ∑ j ∈ Finset.range (n + 1), (toReal a) ^ (m + j) / ((m + j).factorial : ℝ) =
          (toReal a) ^ m / (m.factorial : ℝ) +
            ∑ j ∈ Finset.range n, (toReal a) ^ (m + 1 + j) / ((m + 1 + j).factorial : ℝ) := by
        rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
        congr 1; apply Finset.sum_congr rfl; intro j _
        rw [show m + (j + 1) = m + 1 + j by omega]
      rw [hsum, heq]
      linarith

private lemma poisTailUbLarge_sound (a i' : ℕ)
    (halt : a < (i' + 6) * scale) (hrlts : (a + i' + 5) / (i' + 6) < scale) :
    realTail (toReal a) (i' + 1) ≤
      toReal (divUp (poisTailSumUp 5 (i' + 1) a (poisTermUp (i' + 1) 1 a scale) 0)
        (expLb a)) := by
  have hx0 : 0 ≤ toReal a := toReal_nonneg a
  have hxlt : toReal a < ((i' + 6 : ℕ) : ℝ) := by
    unfold toReal; rw [div_lt_iff₀ cast_scale_pos]; exact_mod_cast halt
  have hdir := realTail_le_direct (toReal a) i' hx0 (by push_cast at hxlt; exact hxlt)
  have ht0 : (toReal a) ^ (i' + 1) / ((i' + 1).factorial : ℝ) ≤
      toReal (poisTermUp (i' + 1) 1 a scale) := by
    have h := poisTermUp_sound (i' + 1) 1 a scale hx0 le_rfl (by decide) (by simp [toReal_scale])
    simpa only [Nat.sub_self, zero_add] using h
  have hsum := poisTailSumUp_sound 5 (i' + 1) a (poisTermUp (i' + 1) 1 a scale) 0 (S0 := 0)
    (by omega) (by simpa [show i' + 1 + 5 = i' + 6 by omega] using hxlt)
    (by
      simpa [show i' + 1 + 5 = i' + 6 by omega, show a + (i' + 6) - 1 = a + i' + 5 by omega]
        using hrlts)
    ht0 (by simp [toReal])
  rw [zero_add, show i' + 1 + 5 = i' + 6 by omega] at hsum
  push_cast at hsum
  have hlb_pos : 0 < expLb a := lt_of_lt_of_le scale_pos (scale_le_expLb a)
  exact le_trans hdir (div_le_toReal_divUp hsum hlb_pos (toReal_expLb_le_exp le_rfl))

private lemma realTail_succ (x : ℝ) (i' : ℕ) :
    realTail x (i' + 1) =
      1 - Real.exp (-x) * ∑ k ∈ Finset.range (i' + 1), x ^ k / (k.factorial : ℝ) := rfl

private lemma realTail_le_one (x : ℝ) (i' : ℕ) (hx0 : 0 ≤ x) :
    realTail x (i' + 1) ≤ 1 := by
  rw [realTail_succ]
  have hpos : 0 ≤ Real.exp (-x) * ∑ k ∈ Finset.range (i' + 1), x ^ k / (k.factorial : ℝ) :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.sum_nonneg fun _ _ => by positivity)
  linarith

private lemma poisTailUbSmall_le (a i' : ℕ) :
    realTail (toReal a) (i' + 1) ≤ toReal (poisTailUbSmall a i') := by
  set x := toReal a
  have hx0 : 0 ≤ x := toReal_nonneg a
  have hle1 : realTail x (i' + 1) ≤ 1 := realTail_le_one x i' hx0
  unfold poisTailUbSmall
  cases h : ((i' + 1).ble 35 && a.ble (15 * scale))
  · simp only [toReal_scale]; exact hle1
  · simp only [letVal_eq]
    have ha15 : a ≤ 15 * scale := by
      simp only [Bool.and_eq_true] at h
      exact Nat.le_of_ble_eq_true h.2
    have hx256 : x ≤ 256 := by
      have h15 : (a : ℝ) ≤ 15 * scale := by exact_mod_cast ha15
      have hxe : x = (a : ℝ) / scale := rfl
      rw [hxe, div_le_iff₀ cast_scale_pos]
      linarith [cast_scale_pos]
    have hps := poisCdfDnLoop_sound i' 1 a scale scale hx0 le_rfl (by decide)
      (by simp [toReal_scale]) (by simp [toReal_scale])
    rw [show 1 + i' = i' + 1 by omega] at hps
    have hexp : Real.exp x ≤ toReal (expUb a) := exp_le_toReal_expUb hx0 le_rfl hx256
    have hdiv := toReal_divDown_le_div hps (Real.exp_pos x) hexp
    have hEq : realTail x (i' + 1) =
        1 - (∑ k ∈ Finset.range (i' + 1), x ^ k / (k.factorial : ℝ)) / Real.exp x := by
      rw [realTail_succ, Real.exp_neg, inv_mul_eq_div]
    rw [hEq]
    by_cases hle : divDown (poisCdfDnLoop i' 1 a scale scale) (expUb a) ≤ scale
    · unfold subDown toReal
      rw [Nat.cast_sub hle, sub_div, div_self (ne_of_gt cast_scale_pos)]
      unfold toReal at hdiv; linarith
    · have hge : (1 : ℝ) ≤ toReal (divDown (poisCdfDnLoop i' 1 a scale scale) (expUb a)) := by
        unfold toReal; rw [one_le_div cast_scale_pos]
        exact_mod_cast (Nat.le_of_not_le hle)
      have h1 : 1 - (∑ k ∈ Finset.range (i' + 1), x ^ k / (k.factorial : ℝ)) / Real.exp x ≤ 0 := by
        linarith
      exact le_trans h1 (toReal_nonneg _)

private lemma poisTailUbLarge_le (a i' : ℕ) :
    realTail (toReal a) (i' + 1) ≤ toReal (poisTailUbLarge a i') := by
  have hle1 : realTail (toReal a) (i' + 1) ≤ 1 :=
    realTail_le_one (toReal a) i' (toReal_nonneg a)
  unfold poisTailUbLarge
  split_ifs with h1 h2
  · exact poisTailUbLarge_sound a i' h1 h2
  · rw [toReal_scale]; exact hle1
  · rw [toReal_scale]; exact hle1

/-- The Poisson tail of `poissonMeasure r` at `i` is `realTail r i`. -/
private lemma poissonMeasure_real_Ici_eq (r : ℝ≥0) (i : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real (Set.Ici i) = realTail r i := by
  rw [ProbabilityTheory.poissonMeasure_real_Ici]
  cases i with
  | zero => simp [realTail]
  | succ i => simp only [realTail, Finset.mul_sum, mul_div_assoc]

/-- `realTail (toReal a) i ≤ toReal (poisTailUb a i)`. -/
private lemma realTail_le (a i : ℕ) : realTail (toReal a) i ≤ toReal (poisTailUb a i) := by
  cases i with
  | zero => simp [realTail, poisTailUb, toReal_scale]
  | succ i' =>
    cases a with
    | zero =>
        simp [toReal, realTail, poisTailUb, Finset.sum_range_succ']
    | succ a' =>
        change realTail (toReal (a' + 1)) (i' + 1) ≤
          toReal (min (poisTailUbSmall (a' + 1) i') (poisTailUbLarge (a' + 1) i'))
        by_cases h : poisTailUbSmall (a' + 1) i' ≤ poisTailUbLarge (a' + 1) i'
        · rw [min_eq_left h]
          exact poisTailUbSmall_le (a' + 1) i'
        · rw [min_eq_right (Nat.le_of_not_le h)]
          exact poisTailUbLarge_le (a' + 1) i'

end Internal

/-- If `r ≤ toReal a`, then `P(K ≥ i) ≤ toReal (poisTailUb a i)` for `K ~ Poisson(r)`. -/
theorem poissonMeasure_real_Ici_le_toReal_poisTailUb {r : ℝ≥0} {a : ℕ} (i : ℕ)
    (hr : (r : ℝ) ≤ toReal a) :
    (ProbabilityTheory.poissonMeasure r).real (Set.Ici i) ≤ toReal (poisTailUb a i) := by
  have hmono := ProbabilityTheory.poissonMeasure_real_Ici_mono i
    (show r ≤ ⟨toReal a, toReal_nonneg a⟩ from hr)
  exact le_trans hmono
    ((Internal.poissonMeasure_real_Ici_eq _ i).trans_le (Internal.realTail_le a i))

end ScaledNat
