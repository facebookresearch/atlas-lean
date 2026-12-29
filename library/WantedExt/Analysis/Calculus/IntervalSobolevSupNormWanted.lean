/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Supremum and endpoint traces from the two interval Sobolev norms: wanted result

A target statement about a function `f` in `H¹(I; ℂ)` on a nonempty interval `I = (a, b)`, possibly
unbounded: the supremum bound `‖f‖∞² ≤ ‖f‖₂² / L + 2 ‖f‖₂ ‖f'‖₂` with `1 / L = 0` for an infinite
length `L = b - a`, the bound `‖f‖∞² ≤ 2 ‖f‖₂ ‖f'‖₂` for zero endpoint traces, the endpoint values
`f(a)`, `f(b)` as one-sided limits, with limit `0` at an infinite end, the continuity and linearity
of the endpoint map `f ↦ (f(a), f(b))`, and the closedness of its kernel.

The theorem `sSup_norm_sq_le_half_integral_sq_add_deriv_sq` of namespace
`MathlibExt.Analysis.Calculus.SupNormSqLeHalfH1NormWanted` is a variant: for a real-valued
function continuously differentiable on a closed bounded interval and vanishing at both ends, it
bounds the square of the supremum by half the integral of `f² + f'²`, an additive bound, where
this statement concerns complex-valued `H¹` functions on a possibly unbounded open interval and
bounds by products of the two norms.

## Conventions

* `I = (a, b)` has ends `a < b` in `EReal`; `f ∈ H¹(I; ℂ)` is `IsH1 f`, and `f'` is `deriv f`.
* `IsH1 f`: `AbsolutelyContinuousOnInterval f c d` for `c, d ∈ I`; `f`, `f'` in `MemLp · 2` on `I`.
* `‖·‖₂` is `n2`, the `H¹` norm is `nH1`, `1 / L` is `invL`; `‖f‖∞²` is bounded at each `x ∈ I`.
* `(f(a), f(b))` is `trace f`: the one-sided limit at a finite end, asked to exist; `0` otherwise.
* `ZeroTraces f` is one-sided limits `0` at the finite ends; at an infinite end `f → 0` is asked.
* Continuity of the endpoint map is `‖trace f‖ ≤ C * nH1 f`; kernel closedness uses `nH1` limits.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics*
  (§2.7, Problem 2.33, p. 96) (not read; unverified)][teschl2014mathematical]
-/

@[expose] public section

namespace MathlibExt.Analysis.Calculus.IntervalSobolevSupNormWanted

open MeasureTheory Filter Topology

/-- **Supremum and endpoint traces from the two interval Sobolev norms.** Let $I = (a, b)$ be a
nonempty real interval, possibly unbounded, and let $f \in H^1(I; \mathbb C)$. Use its locally
absolutely continuous representative and Lebesgue $L^2(I)$ norms. Write $L = b - a$ for the
interval length, with $1/L = 0$ if the length is infinite. The endpoint traces of $f$ are its
one-sided limits at the finite endpoints, an infinite endpoint having trace zero.
G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., §2.7, Problem 2.33,
(2.124)–(2.126), p. 96) (not read; unverified) poses as an exercise that

$$\|f\|_\infty^2 \le \frac{\|f\|_2^2}{L} + 2\|f\|_2\|f'\|_2,$$

that $\|f\|_\infty^2 \le 2\|f\|_2\|f'\|_2$ if $f$ has zero endpoint traces, with no length term even
on a bounded interval, that the one-sided endpoint values define a continuous linear map
$H^1(I; \mathbb C) \to \mathbb C^2$, $f \mapsto (f(a), f(b))$, and that its kernel, the zero-trace
space $H^1_0(I)$, is closed; it gives the interval representatives and their one-sided limits in
(2.120)–(2.121) and Lemma 2.31 (p. 95) (not read; unverified) and the zero-trace convention in
(2.122) (p. 96) (not read; unverified).

The target statement takes the ends in the extended reals and asks for these claims for every
function on the reals, of which only the values on $I$ matter, that is absolutely continuous on
every compact subinterval of $I$ and square integrable on $I$ together with its derivative, which
exists almost everywhere and stands for $f'$. The $H^1$ norm is
$(\|f\|_2^2 + \|f'\|_2^2)^{1/2}$. The supremum bounds are asked at every point of $I$. The
endpoint map takes the one-sided limit at a finite end, which the statement asks to exist, and
$0$ at an infinite end, where the statement asks that $f$ tend to $0$; its continuity is a bound
by a constant times the $H^1$ norm, and the closedness of its kernel is asked for limits of
sequences in the $H^1$ norm.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§2.7, Problem 2.33,
(2.124)–(2.126), p. 96; (2.120)–(2.122) and Lemma 2.31,
pp. 95–96) (not read; unverified)][teschl2014mathematical]. -/
theorem_wanted interval_sup_norm_and_endpoint_traces (a b : EReal) (hab : a < b) :
    let I : Set ℝ := {x | a < (x : EReal) ∧ (x : EReal) < b}
    let IsH1 : (ℝ → ℂ) → Prop := fun g =>
      (∀ c ∈ I, ∀ d ∈ I, AbsolutelyContinuousOnInterval g c d) ∧
        MemLp g 2 (volume.restrict I) ∧ MemLp (deriv g) 2 (volume.restrict I)
    let n2 : (ℝ → ℂ) → ℝ := fun g => (eLpNorm g 2 (volume.restrict I)).toReal
    let nH1 : (ℝ → ℂ) → ℝ := fun g => Real.sqrt (n2 g ^ 2 + n2 (deriv g) ^ 2)
    let invL : ℝ := if a = ⊥ ∨ b = ⊤ then 0 else (b.toReal - a.toReal)⁻¹
    let trace : (ℝ → ℂ) → ℂ × ℂ := fun g =>
      (if a = ⊥ then 0 else limUnder (𝓝[>] a.toReal) g,
        if b = ⊤ then 0 else limUnder (𝓝[<] b.toReal) g)
    let ZeroTraces : (ℝ → ℂ) → Prop := fun g =>
      (a ≠ ⊥ → Tendsto g (𝓝[>] a.toReal) (𝓝 0)) ∧ (b ≠ ⊤ → Tendsto g (𝓝[<] b.toReal) (𝓝 0))
    (∀ f, IsH1 f → ∀ x ∈ I, ‖f x‖ ^ 2 ≤ invL * n2 f ^ 2 + 2 * n2 f * n2 (deriv f)) ∧
      (∀ f, IsH1 f → ZeroTraces f → ∀ x ∈ I, ‖f x‖ ^ 2 ≤ 2 * n2 f * n2 (deriv f)) ∧
      (∀ f, IsH1 f → (a ≠ ⊥ → Tendsto f (𝓝[>] a.toReal) (𝓝 (trace f).1)) ∧
        (b ≠ ⊤ → Tendsto f (𝓝[<] b.toReal) (𝓝 (trace f).2)) ∧
        (a = ⊥ → Tendsto f atBot (𝓝 0)) ∧ (b = ⊤ → Tendsto f atTop (𝓝 0))) ∧
      (∀ f g, IsH1 f → IsH1 g → ∀ c : ℂ, trace (f + c • g) = trace f + c • trace g) ∧
      (∃ C : ℝ, ∀ f, IsH1 f → ‖trace f‖ ≤ C * nH1 f) ∧
      (∀ (u : ℕ → ℝ → ℂ) (f : ℝ → ℂ), (∀ n, IsH1 (u n)) → (∀ n, ZeroTraces (u n)) → IsH1 f →
        Tendsto (fun n => nH1 (u n - f)) atTop (𝓝 0) → ZeroTraces f)

end MathlibExt.Analysis.Calculus.IntervalSobolevSupNormWanted
