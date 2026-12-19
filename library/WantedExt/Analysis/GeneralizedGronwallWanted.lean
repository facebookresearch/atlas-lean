/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Defs

public section

namespace WantedExt.Analysis.GeneralizedGronwallWanted

open MeasureTheory

/-- **Generalized Gronwall inequality.** Let `T ≥ 0` and let `ψ`, `α`, and `β` be
real-valued functions on `[0, T]`, with `β ≥ 0`. If
`ψ(t) ≤ α(t) + ∫₀ᵗ β(s) ψ(s) ds`, then
`ψ(t) ≤ α(t) + ∫₀ᵗ α(s) β(s) exp (∫ₛᵗ β(r) dr) ds` for every `t ∈ [0, T]`.
If moreover `α` is nondecreasing on `[0, T]`, then
`ψ(t) ≤ α(t) exp (∫₀ᵗ β(s) ds)` throughout that interval.

The functions are represented by maps `ℝ → ℝ` restricted to `Set.Icc 0 T`.
All integrals are oriented Lebesgue integrals. Finiteness is expressed by
interval integrability of `β` and `β * ψ` on `0..T` and of the weighted outer
integrand on `0..t` for every `t ∈ [0, T]`.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
AMS Graduate Studies in Mathematics 140, author's preliminary version,
§2.4, Lemma 2.7, equations (2.34)–(2.36), p. 42; proof on p. 43 and
Problem 2.11, p. 48 (https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf). -/
theorem_wanted generalized_gronwall
    (T : ℝ) (hT : 0 ≤ T) (ψ α β : ℝ → ℝ)
    (hβ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ β t)
    (hβ_integrable : IntervalIntegrable β volume 0 T)
    (hβψ_integrable : IntervalIntegrable (fun s => β s * ψ s) volume 0 T)
    (hweighted_integrable : ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable
        (fun s => α s * β s * Real.exp (∫ r in s..t, β r)) volume 0 t)
    (hψ : ∀ t ∈ Set.Icc 0 T, ψ t ≤ α t + ∫ s in (0 : ℝ)..t, β s * ψ s) :
    (∀ t ∈ Set.Icc 0 T,
      ψ t ≤ α t + ∫ s in (0 : ℝ)..t,
        α s * β s * Real.exp (∫ r in s..t, β r)) ∧
    (MonotoneOn α (Set.Icc 0 T) →
      ∀ t ∈ Set.Icc 0 T, ψ t ≤ α t * Real.exp (∫ s in (0 : ℝ)..t, β s))

end WantedExt.Analysis.GeneralizedGronwallWanted
