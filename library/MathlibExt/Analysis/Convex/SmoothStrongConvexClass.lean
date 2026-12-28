/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic

/-! # Smooth strongly convex function classes -/

@[expose] public section

namespace MathlibExt.Analysis.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **The class of smooth strongly convex functions.** On a real Hilbert space `H`, membership
in the class with moduli `μ` and `L` requires `0 ≤ μ < L`, where `μ` is real and `L` is real or
`+∞`. The function `f : H → WithTop ℝ` is finite at some point (proper), its real-height
epigraph is closed (lower semicontinuity), and the real-height epigraph of
`f(x) - (μ / 2) * ‖x‖ ^ 2` is convex. Subtracting the finite quadratic leaves `+∞` unchanged.
If `L` is finite, `f` must be finite everywhere and its real representative must be Fréchet
differentiable with an `L`-Lipschitz gradient. `untopD 0` reads the real value in this branch;
its value at `+∞` is not used. If `L = +∞`, no differentiability or smoothness is required.

Source: A. B. Taylor, J. M. Hendrickx and F. Glineur, *Smooth strongly convex interpolation and
exact worst-case performance of first-order methods*, Math. Program. 161 (2017), 307–345,
<https://doi.org/10.1007/s10107-016-1009-3>, Definition 1 and the following discussion
(arXiv:1502.05666v6, p. 5). The source defines the class on `ℝ^d`; here the ambient space is
any real Hilbert space, and the finite branch uses the everywhere differentiable formulation. -/
def IsSmoothStronglyConvex (μ : ℝ) (L : WithTop ℝ) (f : H → WithTop ℝ) : Prop :=
  0 ≤ μ ∧ (μ : WithTop ℝ) < L ∧
    (∃ x, f x < ⊤) ∧
    IsClosed {p : H × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} ∧
    Convex ℝ {p : H × ℝ | f p.1 ≤ ((p.2 + μ / 2 * ‖p.1‖ ^ 2 : ℝ) : WithTop ℝ)} ∧
    (L = ⊤ ∨ ∃ l : NNReal, L = ((l : ℝ) : WithTop ℝ) ∧
      (∀ x, f x < ⊤) ∧ Differentiable ℝ (fun x => (f x).untopD 0) ∧
      LipschitzWith l (gradient fun x => (f x).untopD 0))

end MathlibExt.Analysis.Convex
