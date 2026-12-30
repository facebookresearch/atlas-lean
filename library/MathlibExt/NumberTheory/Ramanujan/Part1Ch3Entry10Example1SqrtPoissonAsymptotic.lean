/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Range
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 3

Statements and selected subresults from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.
-/

namespace MathlibExt.NumberTheory.Ramanujan.Part1Ch3

namespace Entry10Example1SqrtPoissonAsymptotic

namespace Aux

/-- Degree-5 Taylor polynomial of sqrt(1+u). -/
private noncomputable def P5 (u : ℝ) : ℝ :=
  1 + u/2 - u^2/8 + u^3/16 - 5*u^4/128 + 7*u^5/256

/-- Polynomial identity: P5(s^2-1) - s factors. -/
private lemma P5_identity (s : ℝ) :
    P5 (s^2 - 1) - s = (s-1)^6 * (7*s^4 + 42*s^3 + 102*s^2 + 122*s + 63) / 256 := by
  unfold P5; ring

/-- The quartic factor is small relative to (s+1)^6. -/
private lemma Q_le (s : ℝ) (hs : 0 ≤ s) :
    7*s^4 + 42*s^3 + 102*s^2 + 122*s + 63 ≤ 336*(s+1)^6 := by
  have e : (336:ℝ)*(s+1)^6
      = 336*s^6 + 2016*s^5 + 5040*s^4 + 6720*s^3 + 5040*s^2 + 2016*s + 336 := by ring
  have p2 := pow_nonneg hs 2
  have p3 := pow_nonneg hs 3
  have p4 := pow_nonneg hs 4
  have p5 := pow_nonneg hs 5
  have p6 := pow_nonneg hs 6
  linarith

/-- Taylor bound for sqrt via the polynomial identity. -/
private lemma P5_bound (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ P5 (s^2 - 1) - s ∧ P5 (s^2 - 1) - s ≤ (21/16) * (s^2 - 1)^6 := by
  have hQnn : (0:ℝ) ≤ 7*s^4 + 42*s^3 + 102*s^2 + 122*s + 63 := by positivity
  have h6nn : (0:ℝ) ≤ (s-1)^6 := by positivity
  have hQ := Q_le s hs
  have hid := P5_identity s
  have hsq : (s^2 - 1)^6 = (s-1)^6 * (s+1)^6 := by ring
  constructor
  · rw [hid]
    positivity
  · rw [hid, hsq]
    have h1 : (7*s^4 + 42*s^3 + 102*s^2 + 122*s + 63)/256
        ≤ (21/16) * (s+1)^6 := by
      have : 7*s^4 + 42*s^3 + 102*s^2 + 122*s + 63 ≤ 336 * (s+1)^6 := hQ
      linarith
    calc (s-1)^6 * (7*s^4 + 42*s^3 + 102*s^2 + 122*s + 63) / 256
        = (s-1)^6 * ((7*s^4 + 42*s^3 + 102*s^2 + 122*s + 63)/256) := by ring
      _ ≤ (s-1)^6 * ((21/16) * (s+1)^6) :=
          mul_le_mul_of_nonneg_left h1 h6nn
      _ = (21/16) * ((s-1)^6 * (s+1)^6) := by ring
/-- Poisson weights. -/
private noncomputable def pw (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-x) * x ^ n / (Nat.factorial n : ℝ)

private lemma poisson_base (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => pw x n) 1 := by
  have h := ProbabilityTheory.hasSum_one_poissonMeasure (⟨x, hx⟩ : NNReal)
  have heq : (fun n : ℕ => pw x n)
      = (fun n : ℕ => Real.exp (-↑(⟨x, hx⟩ : NNReal)) * (↑(⟨x, hx⟩ : NNReal)) ^ n /
          ↑n.factorial) := by
    funext n
    unfold pw
    simp
  rw [heq]
  exact h

/-- Termwise identity for the shift. -/
private lemma shift_term (x : ℝ) (g : ℕ → ℝ) (m : ℕ) :
    (((m+1 : ℕ) : ℝ)) * g (m+1) * pw x (m+1) = x * (g (m+1) * pw x m) := by
  unfold pw
  have hfact : ((Nat.factorial m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : (((m+1 : ℕ)) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Shift lemma: E[n g(n)] = x E[g(n+1)]. -/
private lemma shift_HasSum (x : ℝ) (g : ℕ → ℝ) (T : ℝ)
    (h : HasSum (fun m : ℕ => g (m+1) * pw x m) T) :
    HasSum (fun n : ℕ => (n : ℝ) * g n * pw x n) (x * T) := by
  have hmul := h.mul_left x
  have h2 : HasSum (fun m : ℕ => (((m+1 : ℕ) : ℝ)) * g (m+1) * pw x (m+1)) (x * T) := by
    refine hmul.congr_fun (fun m => ?_)
    exact shift_term x g m
  have h2' : HasSum (fun n : ℕ => (fun n : ℕ => (n:ℝ) * g n * pw x n) (n+1)) (x * T) := h2
  have hmain := (hasSum_nat_add_iff (f := fun n : ℕ => (n:ℝ) * g n * pw x n) 1).mp h2'
  simp only [Finset.sum_range_one] at hmain
  simpa using hmain

-- Moment 0
private lemma mu0 (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => ((n : ℝ)-x)^0 * pw x n) 1 := by
  have h := poisson_base x hx
  refine h.congr_fun (fun n => ?_)
  show ((n : ℝ)-x)^0 * pw x n = pw x n
  rw [pow_zero, one_mul]

/-- Recurrence for the central moments of the Poisson weights: if the `j`-th central
moment is `T j` for every `j ≤ k`, then the `(k+1)`-th central moment is
`x * ∑_{j ≤ k} (k choose j) * T j - x * T k`. -/
private lemma moment_succ (x : ℝ) (k : ℕ) (T : Fin (k+1) → ℝ)
    (hT : ∀ j : Fin (k+1), HasSum (fun n : ℕ => ((n : ℝ)-x)^(j : ℕ) * pw x n) (T j)) :
    HasSum (fun n : ℕ => ((n : ℝ)-x)^(k+1) * pw x n)
      (x * ∑ j : Fin (k+1), (k.choose j : ℝ) * T j - x * T (Fin.last k)) := by
  -- binomial expansion of `((m+1)-x)^k = ((m-x)+1)^k` in terms of lower moments
  have hinner : HasSum (fun m : ℕ => (((m+1 : ℕ) : ℝ)-x)^k * pw x m)
      (∑ j : Fin (k+1), (k.choose j : ℝ) * T j) := by
    refine (hasSum_sum fun j _ => (hT j).mul_left (k.choose j : ℝ)).congr_fun (fun m => ?_)
    rw [Fin.sum_univ_eq_sum_range (fun j => (k.choose j : ℝ) * (((m : ℝ)-x)^j * pw x m)),
      show (((m+1 : ℕ) : ℝ)-x) = ((m : ℝ)-x) + 1 by push_cast; ring, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hshift := shift_HasSum x (fun n => ((n : ℝ)-x)^k) _ hinner
  refine (hshift.sub ((hT (Fin.last k)).mul_left x)).congr_fun (fun n => ?_)
  show ((n : ℝ)-x)^(k+1) * pw x n
      = (n : ℝ) * (((n : ℝ)-x)^k) * pw x n - x * (((n : ℝ)-x)^k * pw x n)
  ring

-- Moment 1: mu_1 = 0
private lemma mu1 (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => ((n : ℝ)-x)^1 * pw x n) 0 := by
  convert moment_succ x 0 ![1] (fun j => by fin_cases j; exact mu0 x hx) using 1
  simp

-- Moment 2: mu_2 = x
private lemma mu2 (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => ((n : ℝ)-x)^2 * pw x n) x := by
  convert moment_succ x 1 ![1, 0]
    (fun j => by fin_cases j; exacts [mu0 x hx, mu1 x hx]) using 1
  simp [Fin.sum_univ_succ]

-- Moment 3: mu_3 = x
private lemma mu3 (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => ((n : ℝ)-x)^3 * pw x n) x := by
  convert moment_succ x 2 ![1, 0, x]
    (fun j => by fin_cases j; exacts [mu0 x hx, mu1 x hx, mu2 x hx]) using 1
  simp [Fin.sum_univ_succ]
  ring

-- Moment 4: mu_4 = 3x^2 + x
private lemma mu4 (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => ((n : ℝ)-x)^4 * pw x n) (3*x^2 + x) := by
  convert moment_succ x 3 ![1, 0, x, x]
    (fun j => by fin_cases j; exacts [mu0 x hx, mu1 x hx, mu2 x hx, mu3 x hx]) using 1
  simp [Fin.sum_univ_succ, Nat.choose]
  ring

-- Moment 5: mu_5 = 10x^2 + x
private lemma mu5 (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => ((n : ℝ)-x)^5 * pw x n) (10*x^2 + x) := by
  convert moment_succ x 4 ![1, 0, x, x, 3*x^2 + x]
    (fun j => by fin_cases j; exacts [mu0 x hx, mu1 x hx, mu2 x hx, mu3 x hx, mu4 x hx])
    using 1
  simp [Fin.sum_univ_succ, Nat.choose]
  ring

-- Moment 6: mu_6 = 15x^3 + 25x^2 + x
private lemma mu6 (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => ((n : ℝ)-x)^6 * pw x n) (15*x^3 + 25*x^2 + x) := by
  convert moment_succ x 5 ![1, 0, x, x, 3*x^2 + x, 10*x^2 + x]
    (fun j => by
      fin_cases j
      exacts [mu0 x hx, mu1 x hx, mu2 x hx, mu3 x hx, mu4 x hx, mu5 x hx])
    using 1
  simp [Fin.sum_univ_succ, Nat.choose]
  ring

-- Step 3: expectation of P5(u_n), for x > 0.
private lemma P5exp (x : ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ => P5 (((n : ℝ)-x)/x) * pw x n)
      (1 - 1/(8*x) - 7/(128*x^2) + 15/(64*x^3) + 7/(256*x^4)) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hxnn : (0:ℝ) ≤ x := le_of_lt hx
  have h0 := mu0 x hxnn
  have h1 := mu1 x hxnn
  have h2 := mu2 x hxnn
  have h3 := mu3 x hxnn
  have h4 := mu4 x hxnn
  have h5 := mu5 x hxnn
  have hcombo :=
    (((((h0.mul_left 1).add (h1.mul_left (1/2/x))).add
      (h2.mul_left (-1/8/x^2))).add (h3.mul_left (1/16/x^3))).add
      (h4.mul_left (-5/128/x^4))).add (h5.mul_left (7/256/x^5))
  have hval : ((((1*1 + (1/2/x)*0) + (-1/8/x^2)*x) + (1/16/x^3)*x)
      + (-5/128/x^4)*(3*x^2+x)) + (7/256/x^5)*(10*x^2+x)
      = 1 - 1/(8*x) - 7/(128*x^2) + 15/(64*x^3) + 7/(256*x^4) := by
    field_simp
    ring
  rw [hval] at hcombo
  refine hcombo.congr_fun (fun n => ?_)
  show P5 (((n:ℝ)-x)/x) * pw x n = (((((1 * (((n:ℝ)-x)^0 * pw x n)
      + (1/2/x) * (((n:ℝ)-x)^1 * pw x n))
      + (-1/8/x^2) * (((n:ℝ)-x)^2 * pw x n))
      + (1/16/x^3) * (((n:ℝ)-x)^3 * pw x n))
      + (-5/128/x^4) * (((n:ℝ)-x)^4 * pw x n))
      + (7/256/x^5) * (((n:ℝ)-x)^5 * pw x n))
  unfold P5
  field_simp
  ring

-- Step 4a: nonnegativity of Poisson weights.
private lemma pw_nn (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ pw x n := by
  unfold pw
  apply div_nonneg _ (by exact_mod_cast Nat.zero_le _)
  apply mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg hx _)

-- Error terms E_n = P5(u_n) - s_n.
private noncomputable def TErr (x : ℝ) (n : ℕ) : ℝ :=
  P5 (((n:ℝ)-x)/x) - Real.sqrt ((n:ℝ)/x)

-- Step 4b: pointwise Taylor error bound.
private lemma E_bound (x : ℝ) (hx : 0 < x) (n : ℕ) :
    0 ≤ TErr x n ∧ TErr x n ≤ (21/16) * ((((n:ℝ)-x)/x))^6 := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hnn : (0:ℝ) ≤ (n:ℝ)/x := by
    apply div_nonneg (by exact_mod_cast Nat.zero_le _) (le_of_lt hx)
  have hsq : (Real.sqrt ((n:ℝ)/x))^2 - 1 = ((n:ℝ)-x)/x := by
    rw [Real.sq_sqrt hnn]
    field_simp
  have hbd := P5_bound (Real.sqrt ((n:ℝ)/x)) (Real.sqrt_nonneg _)
  rw [hsq] at hbd
  unfold TErr
  exact hbd

-- Step 4c: the error series is summable with an explicit bound.
private lemma errExists (x : ℝ) (hx : 1 ≤ x) :
    ∃ errV : ℝ, HasSum (fun n => pw x n * TErr x n) errV ∧ 0 ≤ errV ∧
      errV ≤ (21/16/x^6)*(15*x^3+25*x^2+x) := by
  have hxp : 0 < x := by linarith
  have hxnn : (0:ℝ) ≤ x := le_of_lt hxp
  have hx0 : x ≠ 0 := ne_of_gt hxp
  have hBsum := (mu6 x hxnn).mul_left (21/16/x^6)
  have hle : ∀ n : ℕ, pw x n * TErr x n ≤ (21/16/x^6) * (((n:ℝ)-x)^6 * pw x n) := by
    intro n
    have hE := (E_bound x hxp n).2
    calc pw x n * TErr x n
        ≤ pw x n * ((21/16) * ((((n:ℝ)-x)/x))^6) :=
          mul_le_mul_of_nonneg_left hE (pw_nn x hxnn n)
      _ = (21/16/x^6) * (((n:ℝ)-x)^6 * pw x n) := by
          rw [div_pow]
          ring
  have hnn : ∀ n : ℕ, 0 ≤ pw x n * TErr x n := by
    intro n
    exact mul_nonneg (pw_nn x hxnn n) (E_bound x hxp n).1
  have hsum : Summable (fun n => pw x n * TErr x n) :=
    Summable.of_nonneg_of_le hnn hle hBsum.summable
  refine ⟨∑' n, pw x n * TErr x n, hsum.hasSum, ?_, ?_⟩
  · exact tsum_nonneg hnn
  · have h := hasSum_le hle hsum.hasSum hBsum
    simpa using h

-- Step 4d: A = sum p_n s_n equals P5-expectation minus error.
private lemma AHasSum (x : ℝ) (hx : 0 < x) (errV : ℝ)
    (herr : HasSum (fun n => pw x n * TErr x n) errV) :
    HasSum (fun n => pw x n * Real.sqrt ((n:ℝ)/x))
      ((1 - 1/(8*x) - 7/(128*x^2) + 15/(64*x^3) + 7/(256*x^4)) - errV) := by
  have hP := P5exp x hx
  have hsub := hP.sub herr
  refine hsub.congr_fun (fun n => ?_)
  change pw x n * Real.sqrt ((n:ℝ)/x)
      = P5 (((n:ℝ)-x)/x) * pw x n - pw x n * TErr x n
  unfold TErr
  ring

-- Step 4e: sqrt(n) = sqrt(x) * sqrt(n/x), summed.
private lemma sqrtHasSum (x : ℝ) (hx : 0 < x) (errV : ℝ)
    (herr : HasSum (fun n => pw x n * TErr x n) errV) :
    HasSum (fun n => pw x n * Real.sqrt (n:ℝ))
      (Real.sqrt x * ((1 - 1/(8*x) - 7/(128*x^2) + 15/(64*x^3) + 7/(256*x^4)) - errV)) := by
  have hxnn : (0:ℝ) ≤ x := le_of_lt hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hA := AHasSum x hx errV herr
  have hmul := hA.mul_left (Real.sqrt x)
  refine hmul.congr_fun (fun n => ?_)
  have hsq : Real.sqrt (n:ℝ) = Real.sqrt x * Real.sqrt ((n:ℝ)/x) := by
    have h1 : x * ((n:ℝ)/x) = (n:ℝ) := by field_simp
    calc Real.sqrt (n:ℝ) = Real.sqrt (x * ((n:ℝ)/x)) := by rw [h1]
      _ = Real.sqrt x * Real.sqrt ((n:ℝ)/x) := Real.sqrt_mul hxnn _
  change pw x n * Real.sqrt (n:ℝ)
      = Real.sqrt x * (pw x n * Real.sqrt ((n:ℝ)/x))
  rw [hsq]
  ring

-- Step 4f: multiply by e^x to get the S-series terms.
private lemma FHasSum (x : ℝ) (hx : 0 < x) (errV : ℝ)
    (herr : HasSum (fun n => pw x n * TErr x n) errV) :
    HasSum (fun n : ℕ => x^n * Real.sqrt (n:ℝ) / (Nat.factorial n : ℝ))
      (Real.exp x * (Real.sqrt x *
        ((1 - 1/(8*x) - 7/(128*x^2) + 15/(64*x^3) + 7/(256*x^4)) - errV))) := by
  have hS := sqrtHasSum x hx errV herr
  have hmul := hS.mul_left (Real.exp x)
  refine hmul.congr_fun (fun n => ?_)
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfact : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hcalc : Real.exp x * (pw x n * Real.sqrt (n:ℝ))
      = x^n * Real.sqrt (n:ℝ) / (Nat.factorial n : ℝ) := by
    calc Real.exp x * (pw x n * Real.sqrt (n:ℝ))
        = (Real.exp x * Real.exp (-x)) * (x^n * Real.sqrt (n:ℝ) / (Nat.factorial n : ℝ)) := by
          unfold pw
          field_simp
      _ = x^n * Real.sqrt (n:ℝ) / (Nat.factorial n : ℝ) := by
          rw [hexp, one_mul]
  change x^n * Real.sqrt (n:ℝ) / (Nat.factorial n : ℝ)
      = Real.exp x * (pw x n * Real.sqrt (n:ℝ))
  exact hcalc.symm

-- Step 4g: shift the index (n = j+1) to match the statement's sum.
private lemma SHasSum (x : ℝ) (hx : 0 < x) (errV : ℝ)
    (herr : HasSum (fun n => pw x n * TErr x n) errV) :
    HasSum (fun j : ℕ => x ^ (j + 1) * Real.sqrt (↑(j + 1) : ℝ) /
        (↑(Nat.factorial (j + 1)) : ℝ))
      (Real.exp x * (Real.sqrt x *
        ((1 - 1/(8*x) - 7/(128*x^2) + 15/(64*x^3) + 7/(256*x^4)) - errV))) := by
  have hF := FHasSum x hx errV herr
  have hshift := (hasSum_nat_add_iff'
    (f := fun n : ℕ => x^n * Real.sqrt (n:ℝ) / (Nat.factorial n : ℝ)) 1).mpr hF
  simp only [Finset.sum_range_one] at hshift
  have hF0' : x^(0:ℕ) * Real.sqrt (((0:ℕ)):ℝ) / (((Nat.factorial 0 : ℕ)):ℝ) = 0 := by
    simp
  rw [hF0'] at hshift
  simpa using hshift

-- Step 5a: the log-Taylor piece, with abstract center d.
private lemma logPiece (d L : ℝ) (hd : |d| ≤ 1 / 2) (hL : L = Real.log (1 + d)) :
    |L - d + d^2/2| ≤ 2*|d|^3 := by
  have hylt : |-d| < 1 := by
    rw [abs_neg]
    linarith
  have hlogbd := Real.abs_log_sub_add_sum_range_le (x := -d) hylt 2
  have e2 : Finset.range 2 = Finset.range (1 + 1) := rfl
  have e1 : Finset.range 1 = Finset.range (0 + 1) := rfl
  have hsum2 : (∑ i ∈ Finset.range 2, (-d)^(i+1)/((i:ℝ)+1)) = -d + d^2/2 := by
    rw [e2, Finset.sum_range_succ, e1, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  have h1d : (1:ℝ) - -d = 1 + d := by ring
  have e3 : (2:ℕ)+1 = 3 := rfl
  rw [hsum2, h1d, ← hL, abs_neg, e3] at hlogbd
  have hden : (1/2:ℝ) ≤ 1 - |d| := by linarith
  have hstep : |d|^3/(1-|d|) ≤ |d|^3/(1/2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have htwo : |d|^3/(1/2:ℝ) = 2*|d|^3 := by ring
  have hcong : (-d + d^2/2 + L) = (L - d + d^2/2) := by ring
  rw [hcong] at hlogbd
  linarith

/-- For `x ≥ 8`, if `|r| ≤ b / x^(k+1)` and `|a| + b / 8 ≤ c`, then adding `r` to
`a / x^k` gives a term of absolute value at most `c / x^k`. -/
private lemma abs_add_div_pow_le {x a b c r : ℝ} (k : ℕ) (hx : 8 ≤ x)
    (hr : |r| ≤ b / x ^ (k + 1)) (hc : |a| + b / 8 ≤ c) :
    |a / x ^ k + r| ≤ c / x ^ k := by
  have hxp : 0 < x := by linarith
  have hb : 0 ≤ b := by
    simpa using (le_div_iff₀ (pow_pos hxp (k + 1))).mp ((abs_nonneg r).trans hr)
  calc
    _ ≤ |a / x ^ k| + |r| := abs_add_le _ _
    _ ≤ |a| / x ^ k + b / x ^ (k + 1) := by
      rw [abs_div, abs_of_pos (pow_pos hxp k)]
      exact add_le_add le_rfl hr
    _ = (|a| + b / x) / x ^ k := by rw [add_div, div_div, pow_succ']
    _ ≤ c / x ^ k := by
      apply div_le_div_of_nonneg_right _ (pow_pos hxp k).le
      exact (add_le_add le_rfl (div_le_div_of_nonneg_left hb (by norm_num) hx)).trans hc

-- Step 5b: master explicit bound for one x >= 8.
private lemma finalBound (x errV : ℝ) (hx : 8 ≤ x)
    (herr_nn : 0 ≤ errV)
    (herr_le : errV ≤ (21 / 16 / x ^ 6) * (15 * x ^ 3 + 25 * x ^ 2 + x))
    (hStsum : (∑' (j : ℕ), x ^ (j + 1) * Real.sqrt (↑(j + 1) : ℝ) /
        (↑(Nat.factorial (j + 1)) : ℝ))
      = Real.exp x * (Real.sqrt x *
        ((1 - 1 / (8 * x) - 7 / (128 * x ^ 2) + 15 / (64 * x ^ 3) + 7 / (256 * x ^ 4)) - errV))) :
    ‖Real.log (∑' (j : ℕ), x ^ (j + 1) * Real.sqrt (↑(j + 1) : ℝ) /
        (↑(Nat.factorial (j + 1)) : ℝ))
      - (x + 1 / 2 * Real.log x - 1 / (8 * x) - 1 / (16 * x ^ 2))‖
      ≤ 1705 * ‖(1 : ℝ)/x^3‖ := by
  have hxp : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  -- Bound the Taylor error and the two highest-order terms separately.
  have herr : errV ≤ 56 / x ^ 3 := by
    have hmoment : 15 * x ^ 3 + 25 * x ^ 2 + x ≤ 41 * x ^ 3 := by
      linarith only [pow_le_pow_right₀ hx1 (show 2 ≤ 3 by decide),
        pow_le_pow_right₀ hx1 (show 1 ≤ 3 by decide)]
    calc
      _ ≤ (21 / 16 / x ^ 6) * (15 * x ^ 3 + 25 * x ^ 2 + x) := herr_le
      _ ≤ (21 / 16 / x ^ 6) * (41 * x ^ 3) := mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ ≤ 56 / x ^ 3 := by field_simp; norm_num
  let η := 15 / (64 * x ^ 3) + 7 / (256 * x ^ 4) - errV
  have heta : |η| ≤ 56 / x ^ 3 := by
    refine abs_sub_le_of_nonneg_of_le (by positivity) ?_ herr_nn herr
    refine (le_abs_self _).trans ?_
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    exact abs_add_div_pow_le 3 hx (b := 7 / 256) (abs_of_nonneg (by positivity)).le (by norm_num)
  -- Include the quadratic and linear terms in turn.
  let ρ := -7 / (128 * x ^ 2) + η
  have hrho : |ρ| ≤ 8 / x ^ 2 := by
    unfold ρ
    rw [div_mul_eq_div_div]
    exact abs_add_div_pow_le 2 hx heta (by norm_num)
  let d := -1 / (8 * x) + ρ
  have hd : |d| ≤ 2 / x := by
    simpa only [d, pow_one, div_div] using
      abs_add_div_pow_le (a := -1 / 8) (c := 2) 1 hx hrho (by norm_num)
  have hhalf : |d| ≤ 1 / 2 := hd.trans (by field_simp; linarith)
  have hpos : 0 < 1 + d := by linarith only [(abs_le.mp hhalf).1]
  -- The logarithmic remainder and the two corrections from expanding d².
  have hR : |Real.log (1 + d) - d + d ^ 2 / 2| ≤ 16 / x ^ 3 := by
    calc
      _ ≤ 2 * |d| ^ 3 := logPiece d _ hhalf rfl
      _ ≤ 2 * (2 / x) ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hd 3) (by norm_num)
      _ = 16 / x ^ 3 := by rw [div_pow]; ring
  have hQ : |ρ / (8 * x)| ≤ 1 / x ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * x)]
    calc
      _ ≤ (8 / x ^ 2) / (8 * x) := div_le_div_of_nonneg_right hrho (by positivity)
      _ = 1 / x ^ 3 := by field_simp
  have hS : |-(ρ ^ 2 / 2)| ≤ 32 / x ^ 3 := by
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ ρ ^ 2 / 2)]
    calc
      _ ≤ (8 / x ^ 2) ^ 2 / 2 := div_le_div_of_nonneg_right
        (sq_le_sq' (abs_le.mp hrho).1 (abs_le.mp hrho).2) (by norm_num)
      _ = 32 / x ^ 4 := by field_simp; ring
      _ ≤ 32 / x ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hx1 (by decide))
  have hcenter : (1 - 1 / (8 * x) - 7 / (128 * x ^ 2) + 15 / (64 * x ^ 3) +
      7 / (256 * x ^ 4)) - errV = 1 + d := by
    unfold d ρ η
    ring
  have hsqrt := (Real.sqrt_pos.2 hxp).ne'
  have hsplit : Real.log (Real.exp x * (Real.sqrt x * (1 + d))) -
      (x + 1 / 2 * Real.log x - 1 / (8 * x) - 1 / (16 * x ^ 2)) =
      (Real.log (1 + d) - d + d ^ 2 / 2) + (η + ρ / (8 * x) + -(ρ ^ 2 / 2)) := by
    rw [Real.log_mul (Real.exp_ne_zero x) (mul_ne_zero hsqrt hpos.ne'), Real.log_exp,
      Real.log_mul hsqrt hpos.ne', Real.log_sqrt hxp.le]
    unfold d ρ
    field_simp
    ring
  rw [hStsum, hcenter, hsplit, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / x ^ 3)]
  calc
    _ ≤ 16 / x ^ 3 + (56 / x ^ 3 + 1 / x ^ 3 + 32 / x ^ 3) := by
      apply (abs_add_le _ _).trans
      refine add_le_add hR ((abs_add_le _ _).trans (add_le_add ?_ hS))
      exact (abs_add_le _ _).trans (add_le_add heta hQ)
    _ ≤ 1705 * (1 / x ^ 3) := by field_simp; norm_num

end Aux

/-- **Logarithmic asymptotics of the square-root Poisson series.** For real $x$ let
$S(x) = \sum_{k=1}^{\infty} x^k \sqrt{k} / k!$. Then, as $x \to \infty$,
$$\log S(x) = x + \tfrac{1}{2} \log x - \frac{1}{8x} - \frac{1}{16 x^2} + O\left(x^{-3}\right).$$

Proves `Wanted` entry `ramanujan_part1_ch3_entry10_example1_sqrt_poisson_asymptotic`.

Source: Berndt, Ramanujan's Notebooks Part I, Chapter 3, Entry 10, Example 1, printed p.
    64 / PDF p. 74.
-/
theorem ramanujan_part1_ch3_entry10_example1_sqrt_poisson_asymptotic :
    (fun x : ℝ =>
        Real.log (∑' (j : ℕ), x ^ (j + 1) * Real.sqrt (↑(j + 1) : ℝ) /
            (↑(Nat.factorial (j + 1)) : ℝ)) - (x + (1 / 2 : ℝ) * Real.log x - 1 / (8 * x) - 1 /
                (16 * x ^ 2))) =O[Filter.atTop] (fun x : ℝ =>
            1 / x ^ 3) := by
  apply Asymptotics.IsBigO.of_bound 1705
  filter_upwards [Filter.eventually_ge_atTop 8] with x hx
  show ‖Real.log (∑' (j : ℕ), x ^ (j + 1) * Real.sqrt (↑(j + 1) : ℝ) /
      (↑(Nat.factorial (j + 1)) : ℝ))
    - (x + 1 / 2 * Real.log x - 1 / (8 * x) - 1 / (16 * x ^ 2))‖
    ≤ 1705 * ‖(1 : ℝ)/x^3‖
  obtain ⟨errV, herr, herr_nn, herr_le⟩ := Aux.errExists x (by linarith)
  have hxp : (0:ℝ) < x := by linarith
  have hS := Aux.SHasSum x hxp errV herr
  have hStsum := hS.tsum_eq
  exact Aux.finalBound x errV hx herr_nn herr_le hStsum

end Entry10Example1SqrtPoissonAsymptotic
end MathlibExt.NumberTheory.Ramanujan.Part1Ch3
end
