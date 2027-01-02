/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Plurisubharmonicity on an open set by restriction to complex lines

A function on an open set `U ⊆ ℂⁿ` with values in `ℝ ∪ {-∞}` is plurisubharmonic when it is
upper semicontinuous and its restriction to every complex line is subharmonic where it is defined.

## Main definitions

* `MathlibExt.Analysis.Complex.SeveralVariables.IsPlurisubharmonicOn`: plurisubharmonicity on an
  open set `U ⊆ ℂⁿ`.

## Implementation notes

The values `ℝ ∪ {-∞}` are `WithBot ℝ`, and `ℂⁿ` is `Fin n → ℂ`, where `ζ • b` multiplies every
coordinate of `b` by `ζ`. The open set `U` is an element of `TopologicalSpace.Opens`. The function
`u` and its slices are functions on `ℂⁿ` and `ℂ`; only their values on `U` and on the slice domain
`{ζ | a + ζ • b ∈ U}` enter. Upper semicontinuity is the openness of `U ∩ {x | u x < s}` for every
real `s`, which is its openness in `U` since `U` is open.

The slices are tested with `IsSliceSubharmonicOn`, the plane notion of subharmonicity for functions
with values in `ℝ ∪ {-∞}`. Its discs are `Metric.ball c R` with `0 < R`, their closures
`Metric.closedBall c R` and their boundaries `Metric.sphere c R`; a comparison function is
continuous on the closed disc (`ContinuousOn`) and harmonic on the open disc
(`InnerProductSpace.HarmonicOnNhd`). The predicate `IsPlurisubharmonic` of
`MathlibExt.AlgebraicGeometry.HermitianLocalChernModels` is a different notion: it is stated for
finite continuous functions through a submean inequality on complex lines.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.4, Definitions 2.4.1 and 2.4.8,
  p. 78 and pp. 83–84) (not read; unverified)][lebl2026scv]
-/

@[expose] public section

open Metric InnerProductSpace

namespace MathlibExt.Analysis.Complex.SeveralVariables

-- Subharmonicity in the plane for a function `v` with values in `ℝ ∪ {-∞}` on a set `Ω ⊆ ℂ`:
-- `Ω ∩ {ζ | v ζ < s}` is open for every real `s`, and for every open disc `ball c R`, `0 < R`,
-- whose closure lies in `Ω`, every real function `g` continuous on the closed disc and harmonic on
-- the open disc with `v ≤ g` on the circle `sphere c R` satisfies `v ≤ g` on the open disc.
@[nolint docBlame]
def IsSliceSubharmonicOn (Ω : Set ℂ) (v : ℂ → WithBot ℝ) : Prop :=
  (∀ s : ℝ, IsOpen (Ω ∩ {ζ | v ζ < (s : WithBot ℝ)})) ∧
    ∀ (c : ℂ) (R : ℝ), 0 < R → closedBall c R ⊆ Ω → ∀ g : ℂ → ℝ,
      ContinuousOn g (closedBall c R) → HarmonicOnNhd g (ball c R) →
      (∀ ζ ∈ sphere c R, v ζ ≤ (g ζ : WithBot ℝ)) → ∀ ζ ∈ ball c R, v ζ ≤ (g ζ : WithBot ℝ)

/-- **Plurisubharmonicity on an open set by restriction to complex lines.** Let
$U \subseteq \mathbb C^n$ be open. A function $u : U \to \mathbb R \cup \{-\infty\}$ is
plurisubharmonic if it is upper semicontinuous and, for every $a, b \in \mathbb C^n$, its slice
$v(\zeta) = u(a + \zeta b)$ is subharmonic on the open set
$\Omega = \{\zeta \in \mathbb C : a + \zeta b \in U\}$. Here $v$ is subharmonic on $\Omega$ if it
is upper semicontinuous and, for every open disc $D$ whose closure lies in $\Omega$ and every real
function $g$ continuous on $\overline D$ and harmonic on $D$ with $v \le g$ on $\partial D$, also
$v \le g$ on $D$. Upper semicontinuity means that $\{u < s\}$ is open in $U$ for each real $s$.
The slice need not be defined on all of $\mathbb C$. Here $u$ and its slices are functions on
$\mathbb C^n$ and on $\mathbb C$ of which only the values on $U$ and on $\Omega$ enter; an open
disc is $\{\zeta : |\zeta - c| < R\}$ with $R > 0$, whose closure is the closed disc and whose
boundary is the circle $|\zeta - c| = R$; and harmonic means twice continuously differentiable
with vanishing Laplacian near each point.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.4, Definitions 2.4.1 and
2.4.8, p. 78 and pp. 83–84) (not read; unverified)][lebl2026scv]. -/
def IsPlurisubharmonicOn {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℂ))
    (u : (Fin n → ℂ) → WithBot ℝ) : Prop :=
  (∀ s : ℝ, IsOpen ((U : Set (Fin n → ℂ)) ∩ {x | u x < (s : WithBot ℝ)})) ∧
    ∀ a b : Fin n → ℂ, IsSliceSubharmonicOn {ζ : ℂ | a + ζ • b ∈ U} (fun ζ => u (a + ζ • b))

end MathlibExt.Analysis.Complex.SeveralVariables
