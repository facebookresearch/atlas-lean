/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The global holomorphic square-root property

A plane domain `U` has the square-root property if every holomorphic function on `U` without
zeros has a holomorphic square root on all of `U`, chosen once for the whole domain.

## Main definitions

* `Complex.HasSqrtProperty U`: every holomorphic `F` on `U` with no zero in `U` is the square of
  some holomorphic `g` on `U`.

## Implementation notes

Holomorphic on `U` is `DifferentiableOn ℂ`: complex differentiability within `U` at each point of
`U` (for open `U`, complex differentiability at each point of `U`), for functions `ℂ → ℂ` whose
values off `U` are not used. The definition applies the same clause to every set `U`; for a plane
domain, an open connected set, it is exactly the square-root property of the domain.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis* (§6.3, Remark 6.3.4; §4.3, Corollary 4.3.5)
  (not read; unverified)][lebl2026gcca]
-/

@[expose] public section

namespace Complex

/-- **The global holomorphic square-root property.** A set $U \subseteq \mathbb{C}$ has the
square-root property if for every holomorphic $F : U \to \mathbb{C}$ with $F(z) \ne 0$ for every
$z \in U$ there exists a holomorphic $g : U \to \mathbb{C}$ with $g(z)^2 = F(z)$ for every
$z \in U$; the square root $g$ is chosen once for the whole of $U$, not just near one point.
Here $F$ and $g$ are functions on $\mathbb{C}$, and holomorphic on $U$ means complex differentiable
within $U$ at every point $z \in U$: for some $c \in \mathbb{C}$,
$F(w) - F(z) - c\,(w - z) = o(|w - z|)$ as $w \to z$ through $U$. For open $U$ this is complex
differentiability at every point of $U$. Their values off $U$ are not used. For a plane domain $U$
(an open connected set) this is exactly the square-root property of the domain; the definition
applies the same clause to every set $U$ (the empty set has it vacuously).

Source: [J. Lebl, *Guide to Cultivating Complex Analysis* (§6.3, Remark 6.3.4, p. 158, referring
to the square roots used on p. 157; §4.3, Corollary 4.3.5, p. 101) (not read;
unverified)][lebl2026gcca]. -/
def HasSqrtProperty (U : Set ℂ) : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F U → (∀ z ∈ U, F z ≠ 0) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, g z ^ 2 = F z

end Complex
