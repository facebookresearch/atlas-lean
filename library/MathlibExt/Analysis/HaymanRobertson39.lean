/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Function theory problem 6.39 (Robertson)
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.Analysis.Complex.MilinInequality.Bounded

@[expose] public section

namespace MathlibExt.Analysis.HaymanRobertson39Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-6039`), CC BY 4.0. -/

open scoped BigOperators

/-!
# Robertson's conjecture — Hayman Problem 6.39

Source: [AMR-022-6039] Hayman, Research Problems in Function Theory (2018),
Problem 6.39 (arXiv:1809.07200).

Clause list from the source; each item is realized in the formal text below:
(a) `f` in `S`: analytic, univalent, normalized on the unit disc.
(b) Quantifier domain for `z`: the open unit disc `{z : ℂ | ‖z‖ < 1}`.
(c) `h(z) = {f (z ^ 2)} ^ (1 / 2)`: analytic odd square root on the disc,
  `h z ^ 2 = f (z ^ 2)`, `h (-z) = -h z`, `h 0 = 0`, `h'(0) = 1`.
(d) Coefficients `c_{2k+1}`: Taylor coefficients of `h` at `0`,
  `(deriv^[2k+1] h 0) / (2k+1)!`, with `c_1 = 1` and even coefficients `0`.
(e) Robertson bound: `1 + |c_3|^2 + … + |c_{2n-1}|^2 ≤ n` for every `n ≥ 1`.
(f) Starlike side condition: `Re (z f'(z) / f z) > 0` (the bound was
  first known in this case; de Branges 1985 proved it for all of `S`).
(g) Real-coefficient side condition: all Taylor coefficients of `f` are real.
(h) Close-to-convex side condition: one shared starlike `g` and angle
  `α` with `Re (exp (iα) * z * f'(z) / g(z)) > 0` on the punctured disc
  (standard close-to-convex criterion with starlike comparison function).
(i) Resolved claims: (e) holds assuming (g), and assuming (h)
  (both follow from de Branges 1985, which proved the bound for all of `S`).
  `n` ranges over `ℕ` with `1 ≤ n`.
-/

/-- **Open unit disc.** The open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ in the
complex plane.

Source: AMR-022-6039, Hayman Problem 6.39, arXiv:1809.07200. -/
def haymanUnitDisc : Set ℂ := {z | ‖z‖ < 1}

/-- **Normalized univalent functions (class $S$).** A function $f : \mathbb{C} \to \mathbb{C}$
belongs to the class $S$ when it is analytic at every point of the open unit disc
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, injective on $\mathbb{D}$, and satisfies $f(0) = 0$
and $f'(0) = 1$.

Source: AMR-022-6039, Hayman Problem 6.39, arXiv:1809.07200. -/
def haymanIsSchlicht (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f haymanUnitDisc ∧ Set.InjOn f haymanUnitDisc ∧
    f 0 = 0 ∧ HasDerivAt f 1 0

/-- **Starlike univalent functions.** A function $f : \mathbb{C} \to \mathbb{C}$ is starlike when it
belongs to the class $S$ (analytic at every point of the open unit disc
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, injective on $\mathbb{D}$, $f(0) = 0$ and
$f'(0) = 1$) and $\operatorname{Re}\bigl(z f'(z) / f(z)\bigr) > 0$ for every $z \in \mathbb{D}$
with $z \ne 0$.

Source: AMR-022-6039, Hayman Problem 6.39, arXiv:1809.07200. -/
noncomputable def haymanIsStarlike (f : ℂ → ℂ) : Prop :=
  haymanIsSchlicht f ∧
    ∀ z ∈ haymanUnitDisc, z ≠ 0 → 0 < (z * deriv f z / f z).re

/-- **Real Taylor coefficients at the origin.** A function $f : \mathbb{C} \to \mathbb{C}$ has real
Taylor coefficients at $0$ when, for every natural number $n$, the value $f^{(n)}(0)$ of its $n$-th
iterated derivative at $0$ is real (equivalently, every Taylor coefficient $f^{(n)}(0)/n!$ is real).

Source: AMR-022-6039, Hayman Problem 6.39, arXiv:1809.07200. -/
noncomputable def haymanHasRealCoeffs (f : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, (Nat.iterate deriv n f 0).im = 0

/-- **Close-to-convex functions.** A function $f : \mathbb{C} \to \mathbb{C}$ is close-to-convex
when it belongs to the class $S$ (analytic at every point of the open unit disc
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, injective on $\mathbb{D}$, $f(0) = 0$ and
$f'(0) = 1$) and there are a starlike function $g$ and a real number $\alpha$ such that
$\operatorname{Re}\bigl(e^{i\alpha} z f'(z) / g(z)\bigr) > 0$ for every $z \in \mathbb{D}$ with
$z \ne 0$. Here $g$ is starlike when it belongs to $S$ and
$\operatorname{Re}\bigl(z g'(z) / g(z)\bigr) > 0$ for every $z \in \mathbb{D}$ with $z \ne 0$.

Source: AMR-022-6039, Hayman Problem 6.39, arXiv:1809.07200. -/
noncomputable def haymanIsCloseToConvex (f : ℂ → ℂ) : Prop :=
  haymanIsSchlicht f ∧
    ∃ g : ℂ → ℂ, ∃ alpha : ℝ, haymanIsStarlike g ∧
      ∀ z ∈ haymanUnitDisc, z ≠ 0 →
        0 < (Complex.exp ((alpha : ℂ) * Complex.I) * z * deriv f z / g z).re

/-- **Normalized odd square roots.** Given $f : \mathbb{C} \to \mathbb{C}$, a function
$h : \mathbb{C} \to \mathbb{C}$ is a normalized odd square root $h(z) = f(z^2)^{1/2}$ when, on the
open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, $h$ is analytic at every point and
satisfies $h(z)^2 = f(z^2)$ and $h(-z) = -h(z)$ for all $z \in \mathbb{D}$, and moreover $h(0) = 0$
and $h'(0) = 1$.

Source: AMR-022-6039, Hayman Problem 6.39, arXiv:1809.07200. -/
def haymanIsOddSqrt (h f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ h haymanUnitDisc ∧
    (∀ z ∈ haymanUnitDisc, h z ^ 2 = f (z ^ 2)) ∧
    (∀ z ∈ haymanUnitDisc, h (-z) = -h z) ∧ h 0 = 0 ∧ HasDerivAt h 1 0

/-- **Taylor coefficients at the origin.** For a function $h : \mathbb{C} \to \mathbb{C}$ and a
natural number $n$, $c_n(h) = h^{(n)}(0) / n!$, where $h^{(n)}$ is the $n$-th iterated derivative
of $h$. For $h$ analytic near $0$ this is the $n$-th Taylor coefficient of $h$ at $0$; Robertson's
problem uses it at odd $n$.

Source: AMR-022-6039, Hayman Problem 6.39, arXiv:1809.07200. -/
noncomputable def haymanOddSqrtCoeff (h : ℂ → ℂ) (n : ℕ) : ℂ :=
  Nat.iterate deriv n h 0 / (Nat.factorial n : ℂ)

/-- **Robertson's bound.** For a function $h : \mathbb{C} \to \mathbb{C}$ with Taylor coefficients
$c_k = h^{(k)}(0)/k!$ at $0$ and a natural number $n$, the Robertson bound for $h$ at $n$ is the
inequality $|c_1|^2 + |c_3|^2 + \dots + |c_{2n-1}|^2 \le n$ (for $n = 0$ the sum is empty).

Source: AMR-022-6039, Hayman Problem 6.39, arXiv:1809.07200. -/
noncomputable def haymanRobertsonBound (h : ℂ → ℂ) (n : ℕ) : Prop :=
  ∑ k ∈ Finset.range n, ‖haymanOddSqrtCoeff h (2 * k + 1)‖ ^ 2 ≤ (n : ℝ)

/-- **Robertson's conjecture for real-coefficient and close-to-convex functions.** Let
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$. The statement that for all functions
$f, h : \mathbb{C} \to \mathbb{C}$ such that $f$ belongs to the class $S$ (analytic at every point
of $\mathbb{D}$, injective on $\mathbb{D}$, $f(0) = 0$ and $f'(0) = 1$), $h$ is a normalized odd
square root of $f(z^2)$ (analytic at every point of $\mathbb{D}$, with $h(z)^2 = f(z^2)$ and
$h(-z) = -h(z)$ for all $z \in \mathbb{D}$, $h(0) = 0$ and $h'(0) = 1$), and $f$ has real Taylor
coefficients at $0$ or is close-to-convex, the Taylor coefficients $c_k = h^{(k)}(0)/k!$ of $h$ at
$0$ satisfy $|c_1|^2 + |c_3|^2 + \dots + |c_{2n-1}|^2 \le n$ for every integer $n \ge 1$.

Resolved true: de Branges (1985) proved the bound for every function in $S$ via the Milin
conjecture.

Source: AMR-022-6039, Hayman Problem 6.39, arXiv:1809.07200. -/
noncomputable def conjecture : Prop :=
  (∀ f h : ℂ → ℂ, haymanIsSchlicht f → haymanHasRealCoeffs f →
    haymanIsOddSqrt h f → ∀ n : ℕ, 1 ≤ n → haymanRobertsonBound h n) ∧
  (∀ f h : ℂ → ℂ, haymanIsSchlicht f → haymanIsCloseToConvex f →
    haymanIsOddSqrt h f → ∀ n : ℕ, 1 ≤ n → haymanRobertsonBound h n)

/-!
## Proof

We prove the bound for every `f` in `S`; neither extra hypothesis on `f` is used. Write
`f z = z * exp (L z)`. Then `h z = z * exp (L (z ^ 2) / 2)`, so the odd Taylor coefficients of `h`
are the coefficients of `exp (L / 2)`. For `0 < ρ < 1` the dilate `f (ρ z)` is bounded, and
`MathlibExt.Analysis.Complex.MilinInequality.IsUnivalentSelfMap.sum_logCoeff_nonpos` bounds the
coefficients of `L (ρ z)`. A form of the second Lebedev–Milin inequality turns this into the bound
for the coefficients of `exp (L (ρ z) / 2)`, and `ρ → 1` gives the theorem. No source was read for
the proof.
-/

open Filter Topology Finset Metric MathlibExt.Analysis.Complex
  MathlibExt.Analysis.Complex.MilinInequality

/-! ### Exponentiating a quadratic inequality -/

private theorem sum_Icc_one (F : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Icc 1 N, F k = ∑ k ∈ range N, F (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- A form of the second Lebedev–Milin inequality. Let `β` be the coefficients of
`exp (∑ A k z ^ k)`, that is `β 0 = 1` and
`(n + 1) β (n + 1) = ∑_{k=0}^{n} (k + 1) A (k + 1) β (n - k)`. If
`∑_{k=1}^{N} (N + 1 - k) (k ‖A k‖ ^ 2 - 1 / k) ≤ 0`, then `∑_{k=0}^{N} ‖β k‖ ^ 2 ≤ N + 1`. -/
private theorem lebedev_milin (N : ℕ) (A β : ℕ → ℂ) (h0 : β 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℂ) + 1) * β (n + 1) =
      ∑ k ∈ range (n + 1), ((k : ℂ) + 1) * A (k + 1) * β (n - k))
    (hA : ∑ k ∈ Icc 1 N, ((N : ℝ) + 1 - k) * (k * ‖A k‖ ^ 2 - 1 / k) ≤ 0) :
    ∑ k ∈ range (N + 1), ‖β k‖ ^ 2 ≤ N + 1 := by
  -- partial sums
  set S : ℕ → ℝ := fun n => ∑ k ∈ range (n + 1), ‖β k‖ ^ 2 with hS
  set a : ℕ → ℝ := fun n => ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 * ‖A (k + 1)‖ ^ 2 with ha
  set E : ℕ → ℝ := fun n => ∑ m ∈ range n, (a (m + 1) - (m + 1)) / (((m : ℝ) + 1) * (m + 2)) with hE
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun k _ => by positivity
  -- the Cauchy-Schwarz step
  have hcs : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * ‖β (n + 1)‖ ^ 2 ≤ a (n + 1) * S n := by
    intro n
    have h1 : ((n : ℝ) + 1) * ‖β (n + 1)‖ ≤
        ∑ k ∈ range (n + 1), (((k : ℝ) + 1) * ‖A (k + 1)‖) * ‖β (n - k)‖ := by
      have h2 := congrArg norm (hrec n)
      have h3 : ‖((n : ℂ) + 1) * β (n + 1)‖ = ((n : ℝ) + 1) * ‖β (n + 1)‖ := by
        rw [norm_mul]; congr 1; exact_mod_cast Complex.norm_natCast (n + 1)
      rw [← h3, h2]
      refine norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_mul, norm_mul]
      have : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
      rw [this]
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq (range (n + 1))
      (fun k => ((k : ℝ) + 1) * ‖A (k + 1)‖) fun k => ‖β (n - k)‖
    have h5 : ∑ k ∈ range (n + 1), ‖β (n - k)‖ ^ 2 = S n := by
      simp only [hS]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [show n - (n + 1 - 1 - k) = k by omega]
    rw [h5] at h4
    calc ((n : ℝ) + 1) ^ 2 * ‖β (n + 1)‖ ^ 2 = (((n : ℝ) + 1) * ‖β (n + 1)‖) ^ 2 := by ring
      _ ≤ (∑ k ∈ range (n + 1), (((k : ℝ) + 1) * ‖A (k + 1)‖) * ‖β (n - k)‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ _ := h4
      _ = a (n + 1) * S n := by
          simp only [ha, mul_pow]
  -- the exponential bound
  have hexp : ∀ n : ℕ, S n ≤ ((n : ℝ) + 1) * Real.exp (E n) := by
    intro n
    induction n with
    | zero => simp [hS, hE, h0]
    | succ n ih =>
      have h1 : S (n + 1) = S n + ‖β (n + 1)‖ ^ 2 := by simp only [hS]; rw [Finset.sum_range_succ]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : ‖β (n + 1)‖ ^ 2 ≤ a (n + 1) / ((n : ℝ) + 1) ^ 2 * S n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith [hcs n]
      set e : ℝ := (a (n + 1) - (n + 1)) / (((n : ℝ) + 1) * (n + 2)) with he
      have h3 : 1 + a (n + 1) / ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 2) / (n + 1) * (1 + e) := by
        rw [he]; field_simp; ring
      have h4 : 1 + e ≤ Real.exp e := by linarith [Real.add_one_le_exp e]
      have hEs : E (n + 1) = E n + e := by simp only [hE]; rw [Finset.sum_range_succ]
      have ha0 : 0 ≤ a (n + 1) := Finset.sum_nonneg fun k _ => by positivity
      have h5 : 0 ≤ 1 + e := by
        have : 0 ≤ ((n : ℝ) + 2) / (n + 1) * (1 + e) := by rw [← h3]; positivity
        exact nonneg_of_mul_nonneg_right this (by positivity)
      calc S (n + 1) ≤ (1 + a (n + 1) / ((n : ℝ) + 1) ^ 2) * S n := by rw [h1]; linarith
        _ = ((n : ℝ) + 2) / (n + 1) * (1 + e) * S n := by rw [h3]
        _ ≤ ((n : ℝ) + 2) / (n + 1) * Real.exp e * (((n : ℝ) + 1) * Real.exp (E n)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) ih (hS0 n)
              (by positivity)
        _ = (((n + 1 : ℕ) : ℝ) + 1) * Real.exp (E (n + 1)) := by
            rw [hEs, Real.exp_add]; push_cast; field_simp; ring
  -- the exponent
  have hE1 : ∀ n : ℕ, E n + a (n + 1) / ((n : ℝ) + 1) - 1 =
      ∑ k ∈ range (n + 1), (((k : ℝ) + 1) * ‖A (k + 1)‖ ^ 2 - 1 / ((k : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => simp [hE, ha]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : E (n + 1) = E n + (a (n + 1) - (n + 1)) / (((n : ℝ) + 1) * (n + 2)) := by
        simp only [hE]; rw [Finset.sum_range_succ]
      have h2 : a (n + 1 + 1) = a (n + 1) + (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * ‖A (n + 1 + 1)‖ ^ 2 := by
        simp only [ha]; rw [Finset.sum_range_succ]
      rw [h1, h2]; push_cast; field_simp; ring
  have hE2 : ∀ n : ℕ, ((n : ℝ) + 1) * E n = ∑ k ∈ range n, ((n : ℝ) - k) *
      (((k : ℝ) + 1) * ‖A (k + 1)‖ ^ 2 - 1 / ((k : ℝ) + 1)) := by
    intro n
    induction n with
    | zero => simp [hE]
    | succ n ih =>
      have h1 : E (n + 1) = E n + (a (n + 1) - (n + 1)) / (((n : ℝ) + 1) * (n + 2)) := by
        simp only [hE]; rw [Finset.sum_range_succ]
      have h2 := hE1 n
      have h3 : ∑ k ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - k) *
          (((k : ℝ) + 1) * ‖A (k + 1)‖ ^ 2 - 1 / ((k : ℝ) + 1)) =
          ∑ k ∈ range (n + 1), (((k : ℝ) + 1) * ‖A (k + 1)‖ ^ 2 - 1 / ((k : ℝ) + 1)) +
          ∑ k ∈ range (n + 1), ((n : ℝ) - k) *
            (((k : ℝ) + 1) * ‖A (k + 1)‖ ^ 2 - 1 / ((k : ℝ) + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [h3, ← h2, Finset.sum_range_succ (fun k => ((n : ℝ) - k) *
            (((k : ℝ) + 1) * ‖A (k + 1)‖ ^ 2 - 1 / ((k : ℝ) + 1))), ← ih, h1]
      push_cast; field_simp; ring
  have hEN : E N ≤ 0 := by
    have h1 : ∑ k ∈ range N, ((N : ℝ) - k) *
        (((k : ℝ) + 1) * ‖A (k + 1)‖ ^ 2 - 1 / ((k : ℝ) + 1)) ≤ 0 := by
      refine le_of_eq_of_le ?_ hA
      rw [sum_Icc_one]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [← hE2 N] at h1
    have : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos this hcon]
  calc S N ≤ ((N : ℝ) + 1) * Real.exp (E N) := hexp N
    _ ≤ ((N : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hEN) (by positivity)
    _ = N + 1 := mul_one _

/-! ### Coefficients of the odd square root -/

/-- The recursion for the Taylor coefficients of `exp (L / 2)`. -/
private theorem exp_half_rec {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (ball 0 1)) (n : ℕ) :
    ((n : ℂ) + 1) * (iteratedDeriv (n + 1) (fun z => Complex.exp (L z / 2)) 0 /
        ((n + 1).factorial : ℂ)) =
      ∑ k ∈ range (n + 1), ((k : ℂ) + 1) *
        (iteratedDeriv (k + 1) L 0 / ((k + 1).factorial : ℂ) / 2) *
          (iteratedDeriv (n - k) (fun z => Complex.exp (L z / 2)) 0 / ((n - k).factorial : ℂ)) := by
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hLa : AnalyticAt ℂ L 0 := hL.analyticAt hball
  have hga : AnalyticAt ℂ (fun z => Complex.exp (L z / 2)) 0 := by
    have : AnalyticAt ℂ (fun z => L z / 2) 0 := hLa.div analyticAt_const (by norm_num)
    exact this.cexp
  have hd : deriv (fun z => Complex.exp (L z / 2)) =ᶠ[𝓝 0]
      fun z => (deriv L z / 2) * Complex.exp (L z / 2) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (one_pos : (0 : ℝ) < 1))] with z hz
    have h1 : HasDerivAt L (deriv L z) z :=
      (hL.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [((h1.div_const 2).cexp).deriv]; ring
  have hD : ∀ i, iteratedDeriv i (fun z => deriv L z / 2) 0 = iteratedDeriv (i + 1) L 0 / 2 := by
    intro i
    have e : (fun z => deriv L z / 2) = fun z => (1 / 2 : ℂ) * deriv L z := by ext z; ring
    rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_succ']; ring
  have h1 : iteratedDeriv (n + 1) (fun z => Complex.exp (L z / 2)) 0 =
      ∑ i ∈ range (n + 1), (n.choose i : ℂ) * (iteratedDeriv (i + 1) L 0 / 2) *
        iteratedDeriv (n - i) (fun z => Complex.exp (L z / 2)) 0 := by
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n, iteratedDeriv_fun_mul]
    · simp only [hD]
    · exact (hLa.deriv.div analyticAt_const (by norm_num)).contDiffAt
    · exact hga.contDiffAt
  rw [h1, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have hc : (n.choose k : ℂ) * (k.factorial * (n - k).factorial) = n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hk'
    rw [← mul_assoc]; exact_mod_cast this
  have f1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have f2 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have f3 : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
  have f4 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have f5 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  rw [← hc]; ring

/-- If `h z = z * g (z ^ 2)` near `0`, the odd Taylor coefficients of `h` are those of `g`. -/
private theorem iteratedDeriv_odd_div_factorial {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (heq : ∀ᶠ z in 𝓝 0, h z = z * g (z ^ 2)) (k : ℕ) :
    iteratedDeriv (2 * k + 1) h 0 / ((2 * k + 1).factorial : ℂ) =
      iteratedDeriv k g 0 / (k.factorial : ℂ) := by
  set β : ℕ → ℂ := fun n => iteratedDeriv n g 0 / (n.factorial : ℂ) with hβ
  set d : ℕ → ℂ := fun j => if j % 2 = 1 then β (j / 2) else 0 with hd
  have hsq : Tendsto (fun z : ℂ => z ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℂ)
  have hsum : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun j => z ^ j * d j) (h z) := by
    have h1 := hasFPowerSeriesAt_iff.mp hg.hasFPowerSeriesAt
    filter_upwards [hsq.eventually h1, heq] with z hz hz'
    have h2 := hz.mul_left z
    rw [zero_add, ← hz'] at h2
    have hinj : Function.Injective fun n : ℕ => 2 * n + 1 := fun m n hmn => by
      simp only at hmn; omega
    refine (hinj.hasSum_iff fun j hj => ?_).mp ?_
    · have h3 : ¬ j % 2 = 1 := fun h3 => hj ⟨j / 2, by simp only; omega⟩
      simp only [hd, h3, ite_false, mul_zero]
    · convert h2 using 2 with n
      have e1 : (2 * n + 1) % 2 = 1 := by omega
      have e2 : (2 * n + 1) / 2 = n := by omega
      simp only [Function.comp, hd, e1, e2, ite_true, FormalMultilinearSeries.coeff_ofScalars,
        smul_eq_mul, hβ]
      ring
  have h3 : HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℂ d) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hsum] with z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars] using hz
  have h4 := hh.hasFPowerSeriesAt.eq_formalMultilinearSeries h3
  have h5 := congrArg (fun p => FormalMultilinearSeries.coeff p (2 * k + 1)) h4
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h5
  rw [h5]
  have e1 : (2 * k + 1) % 2 = 1 := by omega
  have e2 : (2 * k + 1) / 2 = k := by omega
  simp only [hd, e1, e2, ite_true, hβ]

/-! ### Dilation -/

/-- The Taylor coefficients of a dilate. -/
private theorem iteratedDeriv_comp_mul_zero (L : ℂ → ℂ) (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z => L (c * z)) 0 = c ^ k * iteratedDeriv k L 0 := by
  induction k generalizing L with
  | zero => simp
  | succ k ih =>
    have h1 : deriv (fun z => L (c * z)) = fun z => c * deriv L (c * z) := by
      ext z; rw [deriv_comp_mul_left, smul_eq_mul]
    rw [iteratedDeriv_succ', iteratedDeriv_succ', h1, iteratedDeriv_const_mul_field, ih]
    ring

/-! ### The bound for the whole class -/

/-- The bound for the coefficients of `exp (L / 2)`, where `f z = z * exp (L z)` is univalent. It is
proved for the dilates of `f`, which are bounded, and then follows by continuity. -/
private theorem sum_sq_coeff_exp_half_le {f L : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : Set.InjOn f (ball 0 1)) (hf0 : f 0 = 0) (hf1 : HasDerivAt f 1 0)
    (hL : DifferentiableOn ℂ L (ball 0 1)) (hL0 : L 0 = 0)
    (hfL : ∀ z ∈ ball (0 : ℂ) 1, f z = z * Complex.exp (L z)) (N : ℕ) :
    ∑ k ∈ range (N + 1), ‖iteratedDeriv k (fun z => Complex.exp (L z / 2)) 0 /
      (k.factorial : ℂ)‖ ^ 2 ≤ N + 1 := by
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hrec := exp_half_rec hL
  generalize hβ : (fun k : ℕ => iteratedDeriv k (fun z => Complex.exp (L z / 2)) 0 /
    (k.factorial : ℂ)) = β at *
  have hβk : ∀ k : ℕ, iteratedDeriv k (fun z => Complex.exp (L z / 2)) 0 / (k.factorial : ℂ) =
      β k := fun k => congrFun hβ k
  have hβ0 : β 0 = 1 := by rw [← hβk]; simp [hL0]
  simp only [hβk] at hrec ⊢
  have hρ : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∑ k ∈ range (N + 1), ‖(ρ : ℂ) ^ k * β k‖ ^ 2 ≤ N + 1 := by
    intro ρ hρ0 hρ1
    obtain ⟨R, -, hω⟩ := exists_isUnivalentSelfMap_dilate hf hinj hf0 hf1 hρ0 hρ1
    have hmul : Tendsto (fun z : ℂ => (ρ : ℂ) * z) (𝓝 0) (𝓝 0) := by
      have : ContinuousAt (fun z : ℂ => (ρ : ℂ) * z) 0 := by fun_prop
      simpa using this.tendsto
    have h1 := hω.sum_logCoeff_nonpos (ℓ := fun z => L (ρ * z))
      (AnalyticAt.fun_comp_of_eq (g := L) (f := fun z : ℂ => (ρ : ℂ) * z) (y := 0)
        (hL.analyticAt hball) (by fun_prop) (by simp)) (by simp [hL0])
      (by
        filter_upwards [hmul.eventually hball] with z hz
        rw [hfL _ hz]; push_cast; ring) N
    simp only [iteratedDeriv_comp_mul_zero] at h1
    refine lebedev_milin N
      (fun k => (ρ : ℂ) ^ k * iteratedDeriv k L 0 / (k.factorial : ℂ) / 2)
      (fun k => (ρ : ℂ) ^ k * β k) (by simp [hβ0]) (fun n => ?_) ?_
    · have h2 := congrArg (fun w => (ρ : ℂ) ^ (n + 1) * w) (hrec n)
      simp only [Finset.mul_sum] at h2
      calc ((n : ℂ) + 1) * ((ρ : ℂ) ^ (n + 1) * β (n + 1))
          = (ρ : ℂ) ^ (n + 1) * (((n : ℂ) + 1) * β (n + 1)) := by ring
        _ = _ := h2
        _ = _ := Finset.sum_congr rfl fun k hk => by
          have hk' : n + 1 = (k + 1) + (n - k) := by have := Finset.mem_range.mp hk; omega
          nth_rw 1 [hk']
          rw [pow_add]; ring
    · have e : ∑ k ∈ Icc 1 N, ((N : ℝ) + 1 - k) *
          (k * ‖(ρ : ℂ) ^ k * iteratedDeriv k L 0 / (k.factorial : ℂ) / 2‖ ^ 2 - 1 / k) =
          (1 / 4) * ∑ k ∈ Icc 1 N, ((N : ℝ) + 1 - k) *
          (k * ‖(ρ : ℂ) ^ k * iteratedDeriv k L 0 / (k.factorial : ℂ)‖ ^ 2 - 4 / k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_div (_ / _) (2 : ℂ), Complex.norm_ofNat]; ring
      rw [e]; linarith
  have hcont : Continuous fun ρ : ℝ => ∑ k ∈ range (N + 1), ‖(ρ : ℂ) ^ k * β k‖ ^ 2 := by
    refine continuous_finsetSum _ fun k _ => ?_
    have h1 : Continuous fun ρ : ℝ => (ρ : ℂ) ^ k * β k :=
      (Complex.continuous_ofReal.pow k).mul continuous_const
    exact h1.norm.pow 2
  have hlim := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simp only [Complex.ofReal_one, one_pow, one_mul] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with ρ hρ'
  exact hρ ρ hρ'.1 hρ'.2

/-- Robertson's bound for every normalized univalent function: the hypotheses that the coefficients
are real or that `f` is close-to-convex are not needed. -/
private theorem haymanRobertsonBound_of_isSchlicht {f h : ℂ → ℂ} (hf : haymanIsSchlicht f)
    (hh : haymanIsOddSqrt h f) {n : ℕ} (hn : 1 ≤ n) : haymanRobertsonBound h n := by
  have hdisc : haymanUnitDisc = ball (0 : ℂ) 1 := by ext z; simp [haymanUnitDisc]
  obtain ⟨hfa, hinj, hf0, hf1⟩ := hf
  obtain ⟨hha, hhf, -, hh0, hh1⟩ := hh
  rw [hdisc] at hfa hinj hha hhf
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  -- a holomorphic logarithm `L` of `f z / z`
  have hψ : ∀ z : ℂ, f z = z * dslope f 0 z := by
    intro z
    have h1 := sub_smul_dslope f 0 z
    rw [hf0, sub_zero, sub_zero, smul_eq_mul] at h1
    exact h1.symm
  have hψ0 : dslope f 0 0 = 1 := by rw [dslope_same, hf1.deriv]
  have hψne : ∀ z ∈ ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    intro z hz h1
    by_cases hz0 : z = 0
    · rw [hz0, hψ0] at h1; exact one_ne_zero h1
    · have h2 := hψ z
      rw [h1, mul_zero] at h2
      exact hz0 (hinj hz h0 (h2.trans hf0.symm))
  obtain ⟨L, hLd, hL0, hL⟩ := exists_log_of_ne_zero_on_ball 0 1 (dslope f 0)
    ((Complex.differentiableOn_dslope hball).mpr hfa.differentiableOn) hψne 0
    (by rw [hψ0, Complex.exp_zero]) h0
  have hfL : ∀ z ∈ ball (0 : ℂ) 1, f z = z * Complex.exp (L z) := by
    intro z hz; rw [hL z hz]; exact hψ z
  have hga : AnalyticAt ℂ (fun z => Complex.exp (L z / 2)) 0 :=
    ((hLd.analyticAt hball).div analyticAt_const (by norm_num)).cexp
  -- `h z = z * exp (L (z ^ 2) / 2)` near `0`: the two sides have the same square and derivative
  have hhg : ∀ᶠ z in 𝓝 0, h z = z * Complex.exp (L (z ^ 2) / 2) := by
    have h1 : HasDerivAt (fun z => h z + z * Complex.exp (L (z ^ 2) / 2)) 2 0 := by
      have h2 : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
      have h3 : HasDerivAt (fun z => Complex.exp (L z / 2))
          (deriv (fun z => Complex.exp (L z / 2)) 0) ((fun z : ℂ => z ^ 2) 0) := by
        simpa using hga.differentiableAt.hasDerivAt
      have h4 := HasDerivAt.comp (0 : ℂ) (h := fun z : ℂ => z ^ 2) h3 h2
      refine (hh1.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul h4)).congr_deriv ?_
      simp [hL0]; norm_num
    have h2 := h1.eventually_ne (c := 0) (by norm_num)
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2, hball] with z hz hz1
    by_cases hz0 : z = 0
    · rw [hz0, hh0]; simp
    · have hz2 : z ^ 2 ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hz1 ⊢
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz1 two_ne_zero
      have h4 : h z ^ 2 = (z * Complex.exp (L (z ^ 2) / 2)) ^ 2 := by
        rw [hhf z hz1, hfL _ hz2, mul_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      have h5 : (h z - z * Complex.exp (L (z ^ 2) / 2)) *
          (h z + z * Complex.exp (L (z ^ 2) / 2)) = 0 := by linear_combination h4
      exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right (hz hz0))
  have h1 := sum_sq_coeff_exp_half_le hfa.differentiableOn hinj hf0 hf1 hLd hL0 hfL N
  simp only [haymanRobertsonBound, haymanOddSqrtCoeff, ← iteratedDeriv_eq_iterate,
    iteratedDeriv_odd_div_factorial hga (hha 0 h0) hhg]
  exact_mod_cast h1

/--
**Robertson's conjecture holds for real-coefficient and close-to-convex functions.** Let
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$. For all functions $f, h : \mathbb{C} \to \mathbb{C}$
such that $f$ belongs to the class $S$ (analytic at every point of $\mathbb{D}$, injective on
$\mathbb{D}$, $f(0) = 0$ and $f'(0) = 1$), $h$ is a normalized odd square root of $f(z^2)$ (analytic
at every point of $\mathbb{D}$, with $h(z)^2 = f(z^2)$ and $h(-z) = -h(z)$ for all
$z \in \mathbb{D}$, $h(0) = 0$ and $h'(0) = 1$), and $f$ has real Taylor coefficients at $0$ or is
close-to-convex, the Taylor coefficients $c_k = h^{(k)}(0)/k!$ of $h$ at $0$ satisfy
$|c_1|^2 + |c_3|^2 + \dots + |c_{2n-1}|^2 \le n$ for every integer $n \ge 1$.

De Branges' 1985 proof of the Milin conjecture implies the Robertson bound for every normalized
univalent function, hence for the real-coefficient and close-to-convex subclasses formalized here.

Source: de Branges, L., A proof of the Bieberbach
conjecture, Acta Math. 154 (1985), 137-152, https://doi.org/10.1007/BF02392821. Moved from
`OpenConjectures/Analysis/HaymanRobertson39`.
-/
public theorem conjecture_holds : conjecture :=
  ⟨fun _ _ hf _ hh _ hn => haymanRobertsonBound_of_isSchlicht hf hh hn,
    fun _ _ hf _ hh _ hn => haymanRobertsonBound_of_isSchlicht hf hh hn⟩

end MathlibExt.Analysis.HaymanRobertson39Wanted
