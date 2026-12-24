/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.SmoothStrongConvexClass

/-! # Quadratic shifts of smooth function classes -/

namespace WantedExt.Analysis.SmoothStrongConvexClass

open MathlibExt.Analysis.Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Let `0 < μ < L` be real constants. On a real Hilbert space, subtracting
`(μ / 2) * ‖x‖ ^ 2` is a bijection from the `(μ, L)` class to the `(0, L - μ)` class. The
shifted real representative has gradient `∇f(x) - μ • x`, where `f` denotes the real
representative of the original function. Both classes have finite smoothness constants, so
these representatives are defined everywhere and never use the default of `untopD 0` at `+∞`.

Source: A. B. Taylor, J. M. Hendrickx and F. Glineur, *Smooth strongly convex interpolation and
exact worst-case performance of first-order methods*, Math. Program. 161 (2017), 307–345,
<https://doi.org/10.1007/s10107-016-1009-3>, Theorem 3 and Lemma 1
(arXiv:1502.05666v6, pp. 8–9). The source does not prove the extension to arbitrary real Hilbert
spaces. -/
public theorem_wanted sub_quadratic_bijOn {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    let C := {f : H → WithTop ℝ | IsSmoothStronglyConvex μ (L : WithTop ℝ) f}
    let shift (f : H → WithTop ℝ) (x : H) :=
      f x + ((-(μ / 2 * ‖x‖ ^ 2) : ℝ) : WithTop ℝ)
    Set.BijOn shift C
      {f : H → WithTop ℝ | IsSmoothStronglyConvex 0 ((L - μ : ℝ) : WithTop ℝ) f} ∧
      ∀ f ∈ C, ∀ x,
        gradient (fun y => (shift f y).untopD 0) x =
          gradient (fun y => (f y).untopD 0) x - μ • x

/-- Let `L > 0` be finite and let `f : H → ℝ` on a real Hilbert space. Membership in the
smooth nonconvex class `F_{-L,L}` means that `f` is Fréchet differentiable everywhere and its
gradient is `L`-Lipschitz, with no convexity assumption. This is equivalent to the function
`x ↦ f(x) + (L / 2) * ‖x‖ ^ 2`, viewed as everywhere finite in `WithTop ℝ`, belonging to the
convex `(0, 2L)` class.

Source: A. B. Taylor, J. M. Hendrickx and F. Glineur, *Exact worst-case performance of
first-order methods for composite convex optimization*, SIAM J. Optim. 27 (2017), 1283–1313,
<https://doi.org/10.1137/16M108104X>, arXiv:1512.07516v4, §3.4, Definition 3.8 and Lemma 3.9,
p. 17. The source does not prove this exact equivalence formulated with a Lipschitz gradient
on an arbitrary real Hilbert space; its shift comparison is expressed in first-order
quadratic inequalities. -/
public theorem_wanted smooth_iff_add_quadratic {L : ℝ} (hL : 0 < L) (f : H → ℝ) :
    (Differentiable ℝ f ∧ LipschitzWith ⟨L, hL.le⟩ (gradient f)) ↔
      IsSmoothStronglyConvex 0 ((2 * L : ℝ) : WithTop ℝ)
        (fun x => ((f x + L / 2 * ‖x‖ ^ 2 : ℝ) : WithTop ℝ))

end WantedExt.Analysis.SmoothStrongConvexClass
