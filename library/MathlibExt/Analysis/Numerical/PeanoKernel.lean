/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Peano kernel of a linear functional

Let $a < b$ and let $n$ be a natural number. This file considers the linear functionals

$$L f = \sum_i c_i f^{(k_i)}(x_i) + \int_a^b w(x) f(x)\,dx$$

on the functions $f$ with $n$ continuous derivatives on $[a, b]$, with finitely many nodes
$x_i \in [a, b]$, orders $k_i \le n$, real coefficients $c_i$ and a weight $w$ integrable on
$[a, b]$. If $L$ vanishes on every real polynomial of degree at most $n$, then
$L f$ depends on $f$ only through $f^{(n+1)}$: for every $f$ with $n + 1$ continuous derivatives on
$[a, b]$,

$$L f = \int_a^b K(t) f^{(n+1)}(t)\,dt,$$

where $K(t)$ is, for all but finitely many $t$, the evaluator `QuadratureFunctional.eval` of $L$
applied to $x \mapsto (x - t)_+^n / n!$. For $a < t < b$ this function does not have $n$ continuous
derivatives on $[a, b]$; the evaluator is defined for every function, as explained below.
This is usually called the Peano kernel theorem (not read; unverified).

For example, the difference between $\int_a^b f(x)\,dx$ and a weighted sum of finitely many values
of $f$ at points of $[a, b]$ is a functional of this kind. Integrals against finite sums of signed
point masses in $[a, b]$ are covered by the nodes with $k_i = 0$. Integrals against general measures
that are singular with respect to Lebesgue measure, and derivatives of order greater than $n$, are
not covered.

## Main definitions

* `MetaMathlibExt.truncatedPower`: the normalized truncated power $(x - t)_+^m / m!$.
* `MetaMathlibExt.QuadratureFunctional`: the data $x_i$, $k_i$, $c_i$ and $w$.
* `MetaMathlibExt.QuadratureFunctional.eval`: the value $L f$.
* `MetaMathlibExt.QuadratureFunctional.peanoKernel`: the kernel $K$, by an explicit formula.

## Main results

* `MetaMathlibExt.QuadratureFunctional.peanoKernel_eq_eval`: if $a < b$, then $K(t)$ is
  `QuadratureFunctional.eval` applied to $x \mapsto (x - t)_+^n / n!$ for every $t$ that is not a
  node carrying a derivative of order exactly $n$.
* `MetaMathlibExt.QuadratureFunctional.eval_eq_integral_peanoKernel_mul`: if $a < b$ and $L p = 0$
  for every real polynomial $p$ of degree at most $n$, then
  $L f = \int_a^b K(t) f^{(n+1)}(t)\,dt$ for every $f$ with $n + 1$ continuous derivatives on
  $[a, b]$.
* `MetaMathlibExt.QuadratureFunctional.exists_eval_eq_iteratedDeriv_mul_integral_peanoKernel`: if
  $a < b$, $L p = 0$ for every real polynomial $p$ of degree at most $n$, and $K \ge 0$ on $(a, b)$
  or $K \le 0$ on $(a, b)$, then for every $f$ with $n + 1$ continuous derivatives on $[a, b]$,
  $L f = f^{(n+1)}(\xi) \int_a^b K$ for some $\xi \in (a, b)$.
* `MetaMathlibExt.QuadratureFunctional.eval_pow_succ_eq`: if $a < b$ and $L p = 0$ for every real
  polynomial $p$ of degree at most $n$, then $L$ applied to $x \mapsto x^{n+1}$ is
  $(n + 1)! \int_a^b K$, which gives the constant in the previous formula.

## Implementation notes

Derivatives of $f$ are taken within $[a, b]$ (`iteratedDerivWithin`). For $a < b$, and where they
exist, they are one-sided at $a$ and $b$. The values of `f` outside $[a, b]$ play no role. In the
mean value form the derivative is taken at an interior point and is the ordinary one
(`iteratedDeriv`).

`QuadratureFunctional.eval` accepts every function `ℝ → ℝ`. For $a < b$, `iteratedDerivWithin`
differentiates one order at a time, and each step takes the value $0$ at a point where the function
it differentiates has no derivative within $[a, b]$; the interval integral is $0$ when its integrand
is not integrable between $a$ and $b$. Where $f$ lacks the derivatives or the integrability that the
formula needs, `eval` therefore takes values that need not be classical derivatives or integrals,
and it need not be linear on all functions. For $a < b$ it is linear on the functions with $n$
continuous derivatives on $[a, b]$.

The value of `truncatedPower m t x` at `x = t` is `0` for every `m`, including `m = 0`, where the
function is the indicator of $x > t$. For a node $x_i$ with $k_i = n$ this fixes the value of the
corresponding summand of $K$ at the single point $t = x_i$, which has no influence on the integrals.
At such a point $K(t)$ can differ from the evaluator applied to $x \mapsto (x - t)_+^n / n!$ when
$n \ge 1$: for $L f = f(1) - f(0) - f'(0)$ on $[0, 1]$ and $n = 1$, one has $K(0) = 1$, whereas the
evaluator applied to $x \mapsto x_+$ is $0$.

The proof writes $f^{(k)}$, for $k \le n$, as the $k$-th derivative of the Taylor polynomial of
$f$ at $a$ truncated at order $n$ plus
$\int_a^b \frac{(x - t)_+^{n - k}}{(n - k)!} f^{(n+1)}(t)\,dt$, applies $L$, and
exchanges the two integrals in the weighted term.
-/

@[expose] public section

open MeasureTheory Set Polynomial
open scoped Nat

namespace MetaMathlibExt

/-- The normalized truncated power $(x - t)_+^m / m!$, as a function of $t$ and $x$: it is
$(x - t)^m / m!$ if $t < x$ and $0$ if $x \le t$. In particular its value at $x = t$ is $0$ also for
$m = 0$. -/
noncomputable def truncatedPower (m : ℕ) (t x : ℝ) : ℝ :=
  if t < x then (x - t) ^ m / m ! else 0

/-- To the right of $t$ the normalized truncated power is $(x - t)^m / m!$. -/
lemma truncatedPower_of_lt {m : ℕ} {t x : ℝ} (h : t < x) :
    truncatedPower m t x = (x - t) ^ m / m ! := ite_eq_left h

/-- At $t$ and to the left of $t$ the normalized truncated power is $0$. -/
lemma truncatedPower_of_le {m : ℕ} {t x : ℝ} (h : x ≤ t) : truncatedPower m t x = 0 :=
  ite_eq_right h.not_gt

/-- The normalized truncated power is nonnegative. -/
lemma truncatedPower_nonneg (m : ℕ) (t x : ℝ) : 0 ≤ truncatedPower m t x := by
  unfold truncatedPower
  split_ifs with h
  · have := sub_pos.2 h
    positivity
  · exact le_rfl

/-- The normalized truncated power is jointly measurable in $t$ and $x$. -/
lemma measurable_truncatedPower (m : ℕ) :
    Measurable fun p : ℝ × ℝ => truncatedPower m p.1 p.2 :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const

/-- For $a \le b$, $a \le t$ and $x \le b$ the absolute value of $(x - t)_+^m / m!$ is at most
$(b - a)^m / m!$. -/
lemma norm_truncatedPower_le (m : ℕ) {a b t x : ℝ} (ht : a ≤ t) (hx : x ≤ b) (hab : a ≤ b) :
    ‖truncatedPower m t x‖ ≤ (b - a) ^ m / m ! := by
  rw [Real.norm_of_nonneg (truncatedPower_nonneg m t x)]
  rcases lt_or_ge t x with h | h
  · rw [truncatedPower_of_lt h]
    have := sub_pos.2 h
    gcongr
  · rw [truncatedPower_of_le h]
    have := sub_nonneg.2 hab
    positivity

/-- The derivative in $x$ of $(x - t)_+^{m+1} / (m+1)!$ is $(x - t)_+^m / m!$, at every $x$ if
$m > 0$ and at every $x \ne t$ if $m = 0$. -/
lemma hasDerivAt_truncatedPower_succ {m : ℕ} {t x : ℝ} (h : 0 < m ∨ x ≠ t) :
    HasDerivAt (truncatedPower (m + 1) t) (truncatedPower m t x) x := by
  have hpow (y : ℝ) :
      HasDerivAt (fun y : ℝ => (y - t) ^ (m + 1) / (m + 1)!) ((y - t) ^ m / m !) y := by
    have := (((hasDerivAt_id y).sub_const t).pow (m + 1)).div_const ((m + 1)! : ℝ)
    refine this.congr_deriv ?_
    have h1 : (m ! : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_succ, Nat.cast_mul, id, Nat.add_sub_cancel]
    field_simp
  rcases lt_trichotomy x t with hx | rfl | hx
  · rw [truncatedPower_of_le hx.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using truncatedPower_of_le (le_of_lt hy)
  · have hm : 0 < m := h.resolve_right (by simp)
    rw [truncatedPower_of_le le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivWithinAt_const x _ (0 : ℝ)).congr (fun y hy => truncatedPower_of_le hy)
        (truncatedPower_of_le le_rfl)
    · have h0 := (hpow x).hasDerivWithinAt (s := Ici x)
      rw [sub_self, zero_pow hm.ne', zero_div] at h0
      have key : ∀ y ∈ Ici x, truncatedPower (m + 1) x y = (y - x) ^ (m + 1) / (m + 1)! := by
        intro y hy
        rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | hy
        · simp [truncatedPower_of_le le_rfl]
        · exact truncatedPower_of_lt hy
      exact h0.congr key (key x self_mem_Ici)
  · rw [truncatedPower_of_lt hx]
    refine (hpow x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy using truncatedPower_of_lt hy

/-- For $k \le n$, the $k$-th derivative of $x \mapsto (x - t)_+^n / n!$ within a set of unique
differentiability is $(x - t)_+^{n-k} / (n-k)!$, at every point of the set if $k < n$ and at every
point other than $t$ if $k = n$. -/
lemma iteratedDerivWithin_truncatedPower {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {n k : ℕ}
    (hk : k ≤ n) {t x : ℝ} (hx : x ∈ s) (h : k < n ∨ x ≠ t) :
    iteratedDerivWithin k (truncatedPower n t) s x = truncatedPower (n - k) t x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hkn : n - k = n - (k + 1) + 1 := by omega
    have hEq : EqOn (iteratedDerivWithin k (truncatedPower n t) s)
        (truncatedPower (n - (k + 1) + 1) t) s := fun y hy => by
      rw [ih (by omega) hy (Or.inl (by omega)), hkn]
    rw [iteratedDerivWithin_succ, derivWithin_congr hEq (hEq hx)]
    have hd : HasDerivAt (truncatedPower (n - (k + 1) + 1) t)
        (truncatedPower (n - (k + 1)) t x) x :=
      hasDerivAt_truncatedPower_succ (h.imp_left fun h => by omega)
    exact hd.hasDerivWithinAt.derivWithin (hs x hx)

section Taylor

variable {a b : ℝ}

/-- If $a \le b$, $x \le b$ and $g$ is integrable on $[a, b]$, then
$t \mapsto \frac{(x - t)_+^m}{m!} g(t)$ is integrable on $[a, b]$. -/
private lemma intervalIntegrable_truncatedPower_mul (hab : a ≤ b) (m : ℕ) {x : ℝ} (hx : x ≤ b)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => truncatedPower m t x * g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  refine Integrable.bdd_mul (c := (b - a) ^ m / m !) hg ?_ ?_
  · exact ((measurable_truncatedPower m).comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      norm_truncatedPower_le m ht.1.le hx hab

/-- Taylor's formula at the left endpoint, with the remainder written as an integral over the whole
interval against a truncated power. Let $a < b$, let $g$ have $m + 1$ continuous derivatives on
$[a, b]$, taken within $[a, b]$, and let $x \in [a, b]$. Then $g(x)$ is the value at $x$ of the
Taylor polynomial of $g$ at $a$ of order $m$ plus
$\int_a^b \frac{(x - t)_+^m}{m!} g^{(m+1)}(t)\,dt$. -/
private lemma eq_taylorWithinEval_add_integral (hab : a < b) {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (m + 1) g (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    g x = taylorWithinEval g m (Icc a b) a x +
      ∫ t in a..b, truncatedPower m t x * iteratedDerivWithin (m + 1) g (Icc a b) t := by
  have hu := uniqueDiffOn_Icc hab
  have hG : IntervalIntegrable (iteratedDerivWithin (m + 1) g (Icc a b)) volume a b :=
    (hg.continuousOn_iteratedDerivWithin (by norm_cast) hu).intervalIntegrable_of_Icc hab.le
  have hI := intervalIntegrable_truncatedPower_mul hab.le m hx.2 hG
  have hI1 := hI.mono_set (c := a) (d := x) (by
    rw [uIcc_of_le hab.le, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  have hI2 := hI.mono_set (c := x) (d := b) (by
    rw [uIcc_of_le hab.le, uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1)
  have h2 : ∫ t in x..b, truncatedPower m t x * iteratedDerivWithin (m + 1) g (Icc a b) t = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := b) (μ := volume)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.2] at ht
    simp [truncatedPower_of_le ht.1]
  have hg' : ContDiffOn ℝ m g (Icc a b) := hg.of_succ
  have hd : DifferentiableOn ℝ (iteratedDerivWithin m g (Icc a b)) (Icc a b) :=
    hg.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hu
  have h1 : ∫ t in a..x, truncatedPower m t x * iteratedDerivWithin (m + 1) g (Icc a b) t =
      taylorWithinEval g m (Icc a b) x x - taylorWithinEval g m (Icc a b) a x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t => taylorWithinEval g m (Icc a b) t x) hx.1
      ((continuousOn_taylorWithinEval hu hg').mono (Icc_subset_Icc_right hx.2))
      (fun t ht => ?_) hI1
    refine (taylorWithinEval_hasDerivAt_Ioo x ⟨ht.1, ht.2.trans_le hx.2⟩ hg'
      (hd.mono Ioo_subset_Icc_self)).congr_deriv ?_
    rw [truncatedPower_of_lt ht.2, smul_eq_mul, div_eq_inv_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, h1, h2, taylorWithinEval_self]
  ring

/-- The Taylor polynomial of `f` at `a` within `s`, truncated at order `n`, as an ordinary
polynomial. Its degree is at most `n`. -/
private noncomputable def taylorPoly (f : ℝ → ℝ) (n : ℕ) (s : Set ℝ) (a : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (iteratedDerivWithin j f s a / j !) * (X - C a) ^ j

private lemma natDegree_taylorPoly_le (f : ℝ → ℝ) (n : ℕ) (s : Set ℝ) (a : ℝ) :
    (taylorPoly f n s a).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  rw [natDegree_X_sub_C, mul_one]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)

private lemma eval_taylorPoly (f : ℝ → ℝ) (n : ℕ) (s : Set ℝ) (a x : ℝ) :
    (taylorPoly f n s a).eval x = taylorWithinEval f n s a x := by
  rw [taylor_within_apply, taylorPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]
  ring

private lemma derivative_taylorPoly_succ (f : ℝ → ℝ) (n : ℕ) (s : Set ℝ) (a : ℝ) :
    derivative (taylorPoly f (n + 1) s a) = taylorPoly (derivWithin f s) n s a := by
  rw [taylorPoly, Finset.sum_range_succ', derivative_add, derivative_sum, taylorPoly]
  simp only [pow_zero, mul_one, derivative_C, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (iteratedDerivWithin (j + 1) f s a / ((j + 1)! : ℝ)) * ((j : ℝ) + 1) =
      iteratedDerivWithin j (derivWithin f s) s a / (j ! : ℝ) := by
    have h1 : (j ! : ℝ) ≠ 0 := by positivity
    rw [iteratedDerivWithin_succ', Nat.factorial_succ]
    push_cast
    field_simp
  rw [derivative_C_mul, derivative_X_sub_C_pow, ← hj, C_mul]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, C_add, C_1, map_natCast]
  ring

private lemma iterate_derivative_taylorPoly (f : ℝ → ℝ) {n k : ℕ} (hk : k ≤ n) (s : Set ℝ)
    (a : ℝ) :
    derivative^[k] (taylorPoly f n s a) = taylorPoly (iteratedDerivWithin k f s) (n - k) s a := by
  induction k generalizing f n with
  | zero => simp
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, derivative_taylorPoly_succ, ih _ (by omega),
      iteratedDerivWithin_succ', Nat.add_sub_add_right]

private lemma iteratedDerivWithin_polynomial_eval {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (p : ℝ[X])
    (k : ℕ) {x : ℝ} (hx : x ∈ s) :
    iteratedDerivWithin k (fun y => p.eval y) s x = (derivative^[k] p).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy => ih hy) (ih hx),
      Function.iterate_succ_apply']
    exact (Polynomial.hasDerivAt _ x).hasDerivWithinAt.derivWithin (hs x hx)

private lemma iteratedDerivWithin_iteratedDerivWithin (f : ℝ → ℝ) (s : Set ℝ) (j k : ℕ) :
    iteratedDerivWithin j (iteratedDerivWithin k f s) s = iteratedDerivWithin (j + k) f s := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDerivWithin_succ, ih, Nat.add_right_comm, iteratedDerivWithin_succ]

/-- Let $a < b$ and $k \le n$, let $f$ have $n + 1$ continuous derivatives on $[a, b]$, and let
$x \in [a, b]$; all derivatives are taken within $[a, b]$. Then the $k$-th derivative of $f$ at $x$
is that of its Taylor polynomial at the left endpoint, truncated at order $n$, plus
$\int_a^b \frac{(x - t)_+^{n - k}}{(n - k)!} f^{(n+1)}(t)\,dt$. -/
private lemma iteratedDerivWithin_eq_add_integral (hab : a < b) {n k : ℕ} (hk : k ≤ n) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin k f (Icc a b) x =
      iteratedDerivWithin k (fun y => (taylorPoly f n (Icc a b) a).eval y) (Icc a b) x +
        ∫ t in a..b, truncatedPower (n - k) t x * iteratedDerivWithin (n + 1) f (Icc a b) t := by
  have hu := uniqueDiffOn_Icc hab
  have hcomp : iteratedDerivWithin (n - k + 1) (iteratedDerivWithin k f (Icc a b)) (Icc a b) =
      iteratedDerivWithin (n + 1) f (Icc a b) := by
    rw [iteratedDerivWithin_iteratedDerivWithin, show n - k + 1 + k = n + 1 by omega]
  have hg : ContDiffOn ℝ ((n - k : ℕ) + 1) (iteratedDerivWithin k f (Icc a b)) (Icc a b) := by
    have hf' := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := n + 1) hu).1
      (by exact_mod_cast hf)
    have h := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := n - k + 1)
      (f := iteratedDerivWithin k f (Icc a b)) hu).2
      ⟨fun m hm => by
        rw [iteratedDerivWithin_iteratedDerivWithin]; exact hf'.1 _ (by omega),
      fun m hm => by
        rw [iteratedDerivWithin_iteratedDerivWithin]; exact hf'.2 _ (by omega)⟩
    exact_mod_cast h
  rw [iteratedDerivWithin_polynomial_eval hu _ _ hx, iterate_derivative_taylorPoly f hk,
    eval_taylorPoly, ← hcomp]
  exact eq_taylorWithinEval_add_integral hab hg hx

end Taylor

/-- The data of a linear functional
$L f = \sum_i c_i f^{(k_i)}(x_i) + \int_a^b w(x) f(x)\,dx$ on functions on $[a, b]$: a family of
nodes $x_i \in [a, b]$, orders $k_i \le n$ and real coefficients $c_i$, indexed by `ι`, and a weight
$w$ integrable on $[a, b]$. Nodes may be repeated, the coefficients and the weight may have any
sign, and the weight need not be continuous. For finite `ι` the value $L f$ is
`QuadratureFunctional.eval`; if $a < b$, it is linear in $f$ on the functions with $n$ continuous
derivatives on $[a, b]$. -/
structure QuadratureFunctional (a b : ℝ) (n : ℕ) (ι : Type*) where
  /-- The nodes $x_i$. -/
  node : ι → ℝ
  /-- Every node lies in $[a, b]$. -/
  node_mem (i : ι) : node i ∈ Icc a b
  /-- The order $k_i$ of the derivative taken at the node $x_i$. -/
  order : ι → ℕ
  /-- The orders are at most $n$. -/
  order_le (i : ι) : order i ≤ n
  /-- The coefficients $c_i$. -/
  coeff : ι → ℝ
  /-- The weight $w$. -/
  weight : ℝ → ℝ
  /-- The weight is integrable between $a$ and $b$. -/
  intervalIntegrable_weight : IntervalIntegrable weight volume a b

namespace QuadratureFunctional

variable {a b : ℝ} {n : ℕ} {ι : Type*} (L : QuadratureFunctional a b n ι)

/-- The value $L f = \sum_i c_i f^{(k_i)}(x_i) + \int_a^b w(x) f(x)\,dx$. The derivatives are taken
within $[a, b]$: for $a < b$, and where they exist, they are one-sided at $a$ and $b$.

For $a < b$ this is linear in $f$ on the functions with $n$ continuous derivatives on $[a, b]$. The
definition accepts every function `ℝ → ℝ`. For $a < b$, `iteratedDerivWithin` differentiates one
order at a time, each step taking the value $0$ at a point where the function it differentiates has
no derivative within $[a, b]$, and the interval integral is $0$ when its integrand is not integrable
between $a$ and $b$. So where $f$ lacks the derivatives or the integrability that the formula needs,
the value need not come from classical derivatives or integrals, and it need not be linear there. -/
noncomputable def eval [Fintype ι] (f : ℝ → ℝ) : ℝ :=
  ∑ i, L.coeff i * iteratedDerivWithin (L.order i) f (Icc a b) (L.node i) +
    ∫ x in a..b, L.weight x * f x

/-- The Peano kernel of $L$,
$$K(t) = \sum_i c_i \frac{(x_i - t)_+^{n - k_i}}{(n - k_i)!} +
  \int_a^b w(x) \frac{(x - t)_+^n}{n!}\,dx,$$
where $(x - t)_+^m$ is read as $0$ for $x \le t$, also for $m = 0$. If $a < b$, then by
`peanoKernel_eq_eval` this is `L.eval` applied to $x \mapsto (x - t)_+^n / n!$ for every $t$ that is
not a node $x_i$ with $k_i = n$; at such a node the two values can differ. -/
noncomputable def peanoKernel [Fintype ι] (t : ℝ) : ℝ :=
  ∑ i, L.coeff i * truncatedPower (n - L.order i) t (L.node i) +
    ∫ x in a..b, L.weight x * truncatedPower n t x

/-- Let $a < b$. If $t$ is not a node $x_i$ with $k_i = n$, then the Peano kernel of $L$ at $t$ is
the value of `L.eval` at the function $x \mapsto (x - t)_+^n / n!$. -/
theorem peanoKernel_eq_eval [Fintype ι] (hab : a < b) {t : ℝ}
    (ht : ∀ i, L.order i = n → L.node i ≠ t) :
    L.peanoKernel t = L.eval (truncatedPower n t) := by
  unfold peanoKernel eval
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDerivWithin_truncatedPower (uniqueDiffOn_Icc hab) (L.order_le i) (L.node_mem i)]
  rcases (L.order_le i).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr (ht i h)

/-- If $a \le b$ and $g$ is integrable on $[a, b]$, then the integrand
$(x, t) \mapsto w(x) \frac{(x - t)_+^n}{n!} g(t)$ of the double integral in the weighted term is
integrable on $(a, b] \times (a, b]$. -/
private lemma integrable_weight_mul_truncatedPower_mul (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    Integrable (Function.uncurry fun x t => L.weight x * (truncatedPower n t x * g t))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
  have hw := L.intervalIntegrable_weight
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg hw
  have h := (Integrable.mul_prod hw hg).bdd_mul (c := (b - a) ^ n / n !)
    (f := fun p : ℝ × ℝ => truncatedPower n p.2 p.1)
    ((measurable_truncatedPower n).comp measurable_swap).aestronglyMeasurable ?_
  · refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    ring
  · rw [Measure.prod_restrict]
    exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp =>
      norm_truncatedPower_le n hp.2.1.le hp.1.2 hab

/-- If $a \le b$ and $g$ is integrable on $[a, b]$, then the weighted term of the kernel times $g$
is integrable on $[a, b]$. -/
private lemma intervalIntegrable_integral_mul (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => (∫ x in a..b, L.weight x * truncatedPower n t x) * g t)
      volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (L.integrable_weight_mul_truncatedPower_mul hab hg).integral_prod_right.congr
    (ae_of_all _ fun t => ?_)
  simp only [Function.uncurry]
  rw [intervalIntegral.integral_of_le hab, ← integral_mul_const]
  simp only [mul_assoc]

variable [Fintype ι]

/-- If $a \le b$ and $g$ is integrable on $[a, b]$, then so is the product of the Peano kernel
and $g$. -/
lemma intervalIntegrable_peanoKernel_mul (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => L.peanoKernel t * g t) volume a b := by
  simp only [peanoKernel, add_mul, Finset.sum_mul, mul_assoc]
  refine IntervalIntegrable.add ?_ (L.intervalIntegrable_integral_mul hab hg)
  have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) Finset.univ
    (f := fun i t => L.coeff i * (truncatedPower (n - L.order i) t (L.node i) * g t))
    fun i _ => (intervalIntegrable_truncatedPower_mul hab _ (L.node_mem i).2 hg).const_mul _
  simpa only [Finset.sum_fn] using this

/-- If $a \le b$, then the Peano kernel is integrable on $[a, b]$. -/
lemma intervalIntegrable_peanoKernel (hab : a ≤ b) :
    IntervalIntegrable L.peanoKernel volume a b := by
  simpa using L.intervalIntegrable_peanoKernel_mul hab
    (g := fun _ => 1) intervalIntegrable_const

/-- **Integral representation by the Peano kernel.** Let $a < b$ and let
$L f = \sum_i c_i f^{(k_i)}(x_i) + \int_a^b w(x) f(x)\,dx$, with finitely many nodes
$x_i \in [a, b]$, orders $k_i \le n$ and $w$ integrable on $[a, b]$. Suppose that $L p = 0$ for
every real polynomial $p$ of degree at most $n$. Then for every $f$ with $n + 1$ continuous
derivatives on $[a, b]$,
$$L f = \int_a^b K(t) f^{(n+1)}(t)\,dt,$$
where $K$ is the Peano kernel of $L$. -/
theorem eval_eq_integral_peanoKernel_mul (hab : a < b)
    (hL : ∀ p : ℝ[X], p.natDegree ≤ n → L.eval (fun x => p.eval x) = 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f (Icc a b)) :
    L.eval f = ∫ t in a..b, L.peanoKernel t * iteratedDerivWithin (n + 1) f (Icc a b) t := by
  have hu := uniqueDiffOn_Icc hab
  set F := iteratedDerivWithin (n + 1) f (Icc a b) with hF
  have hFi : IntervalIntegrable F volume a b :=
    (hf.continuousOn_iteratedDerivWithin (by norm_cast) hu).intervalIntegrable_of_Icc hab.le
  set P := taylorPoly f n (Icc a b) a with hP
  have hnode (i : ι) := iteratedDerivWithin_eq_add_integral hab (L.order_le i) hf (L.node_mem i)
  have hw := L.intervalIntegrable_weight
  -- The weighted term.
  have hint : ∫ x in a..b, L.weight x * f x = (∫ x in a..b, L.weight x * P.eval x) +
      ∫ t in a..b, (∫ x in a..b, L.weight x * truncatedPower n t x) * F t := by
    have hprod := L.integrable_weight_mul_truncatedPower_mul hab.le hFi
    have hswap : ∫ t in a..b, (∫ x in a..b, L.weight x * truncatedPower n t x) * F t =
        ∫ x in a..b, L.weight x * ∫ t in a..b, truncatedPower n t x * F t := by
      simp only [intervalIntegral.integral_of_le hab.le, ← integral_mul_const,
        ← integral_const_mul, mul_assoc]
      exact (integral_integral_swap hprod).symm
    have h1 : IntervalIntegrable (fun x => L.weight x * P.eval x) volume a b :=
      hw.mul_continuousOn (Polynomial.differentiable P).continuous.continuousOn
    have h2 : IntervalIntegrable
        (fun x => L.weight x * ∫ t in a..b, truncatedPower n t x * F t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      refine hprod.integral_prod_left.congr (ae_of_all _ fun x => ?_)
      simp only [Function.uncurry]
      rw [intervalIntegral.integral_of_le hab.le, ← integral_const_mul]
    rw [hswap, ← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab.le] at hx
    have := iteratedDerivWithin_eq_add_integral hab (Nat.zero_le n) hf hx
    simp only [iteratedDerivWithin_zero, Nat.sub_zero] at this
    rw [this, mul_add]
  have hPL := hL P (natDegree_taylorPoly_le _ _ _ _)
  unfold eval at hPL ⊢
  have hsum : ∫ t in a..b, L.peanoKernel t * F t =
      ∑ i, L.coeff i * (∫ t in a..b, truncatedPower (n - L.order i) t (L.node i) * F t) +
        ∫ t in a..b, (∫ x in a..b, L.weight x * truncatedPower n t x) * F t := by
    have hi (i : ι) : IntervalIntegrable
        (fun t => L.coeff i * (truncatedPower (n - L.order i) t (L.node i) * F t)) volume a b :=
      (intervalIntegrable_truncatedPower_mul hab.le _ (L.node_mem i).2 hFi).const_mul _
    simp only [peanoKernel, add_mul, Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_add _ (L.intervalIntegrable_integral_mul hab.le hFi),
      intervalIntegral.integral_finsetSum fun i _ => hi i]
    · simp only [intervalIntegral.integral_const_mul]
    · simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => hi i
  rw [hsum, hint]
  simp only [hnode, mul_add, Finset.sum_add_distrib]
  linarith

/-- **Mean value form.** Let $a < b$ and let $L$ be as in `eval_eq_integral_peanoKernel_mul`, with
$L p = 0$ for every real polynomial $p$ of degree at most $n$. Suppose that the Peano kernel $K$ of
$L$ satisfies $K \ge 0$ on $(a, b)$ or $K \le 0$ on $(a, b)$. Then for every $f$ with $n + 1$
continuous derivatives on $[a, b]$ there is $\xi$ with $a < \xi < b$ and
$$L f = f^{(n+1)}(\xi) \int_a^b K(t)\,dt.$$ -/
theorem exists_eval_eq_iteratedDeriv_mul_integral_peanoKernel (hab : a < b)
    (hL : ∀ p : ℝ[X], p.natDegree ≤ n → L.eval (fun x => p.eval x) = 0)
    (hK : (∀ t ∈ Ioo a b, 0 ≤ L.peanoKernel t) ∨ ∀ t ∈ Ioo a b, L.peanoKernel t ≤ 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, L.eval f = iteratedDeriv (n + 1) f ξ * ∫ t in a..b, L.peanoKernel t := by
  have hu := uniqueDiffOn_Icc hab
  set F := iteratedDerivWithin (n + 1) f (Icc a b) with hF
  have hFc : ContinuousOn F (Icc a b) := hf.continuousOn_iteratedDerivWithin (by norm_cast) hu
  have hFi : IntervalIntegrable F volume a b := hFc.intervalIntegrable_of_Icc hab.le
  have hKi := L.intervalIntegrable_peanoKernel hab.le
  have hKF := L.intervalIntegrable_peanoKernel_mul hab.le hFi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hKi hKF
  -- The mean value theorem for integrals, for a kernel of either sign.
  have key : ∃ ξ ∈ Ioo a b,
      ∫ t in Ioo a b, F t * L.peanoKernel t = F ξ * ∫ t in Ioo a b, L.peanoKernel t := by
    have hFK : IntegrableOn (fun t => F t * L.peanoKernel t) (Ioo a b) := by
      simpa only [mul_comm] using hKF
    have hc := hFc.mono Ioo_subset_Icc_self
    rcases hK with hK | hK
    · exact exists_eq_const_mul_setIntegral_of_ae_nonneg (isConnected_Ioo hab) measurableSet_Ioo hc
        hKi hFK (ae_restrict_of_forall_mem measurableSet_Ioo hK)
    · obtain ⟨ξ, hξ, h⟩ := exists_eq_const_mul_setIntegral_of_ae_nonneg
        (g := fun t => -L.peanoKernel t) (isConnected_Ioo hab) measurableSet_Ioo hc
        hKi.neg (hFK.neg.congr_fun (fun t _ => (mul_neg _ _).symm) measurableSet_Ioo)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => neg_nonneg.2 (hK t ht))
      refine ⟨ξ, hξ, ?_⟩
      simpa only [mul_neg, integral_neg, neg_inj] using h
  obtain ⟨ξ, hξ, h⟩ := key
  refine ⟨ξ, hξ, ?_⟩
  have hFξ : F ξ = iteratedDeriv (n + 1) f ξ :=
    iteratedDerivWithin_eq_iteratedDeriv hu
      ((hf.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)).of_le (by norm_cast)) (Ioo_subset_Icc_self hξ)
  rw [L.eval_eq_integral_peanoKernel_mul hab hL hf, ← hFξ, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, ← h, ← hF]
  simp only [mul_comm]

/-- Let $a < b$ and let $L$ be as in `eval_eq_integral_peanoKernel_mul`, with $L p = 0$ for every
real polynomial $p$ of degree at most $n$. Then the value of $L$ at $x \mapsto x^{n+1}$ is
$(n + 1)!$ times the integral over $[a, b]$ of the Peano kernel of $L$. -/
theorem eval_pow_succ_eq (hab : a < b)
    (hL : ∀ p : ℝ[X], p.natDegree ≤ n → L.eval (fun x => p.eval x) = 0) :
    L.eval (fun x => x ^ (n + 1)) = (n + 1)! * ∫ t in a..b, L.peanoKernel t := by
  rw [L.eval_eq_integral_peanoKernel_mul hab hL (by fun_prop),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab.le] at ht
  have h := iteratedDerivWithin_pow ht (uniqueDiffOn_Icc hab) (n + 1) (n + 1)
  rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one] at h
  simp only [h, mul_comm]

end QuadratureFunctional

end MetaMathlibExt
