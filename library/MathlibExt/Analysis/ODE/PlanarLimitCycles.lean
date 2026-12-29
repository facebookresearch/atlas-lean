/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Limit cycles of planar vector fields

For an autonomous vector field `F` on `ℝ × ℝ` and a domain `D`, with periodic orbits as in
`MathlibExt.Analysis.ODE.PlanarFlowStability.IsPeriodicOrbit`:

* `IsLimitCycle F D γ`: `γ` is a periodic orbit of `F` in `D` isolated from the other periodic
  orbits of `F` in `D`;
* `IsAlgebraicLimitCycle F D γ`: a limit cycle whose range lies in the zero set of a nonzero real
  polynomial in two variables;
* `IsComponentAlgebraicLimitCycle F D γ`: a limit cycle whose range is a connected component of
  the zero set of a real polynomial in two variables;
* `IsStableLimitCycle F D γ`: a limit cycle with an open neighbourhood `U` of its range such that
  from every point of `U` some forward solution in `D` exists for all `t ≥ 0`, and every forward
  solution in `D` starting in `U` converges to the cycle;
* `IsOval Z C`: `C` is a connected component of a set `Z ⊆ ℝ × ℝ` that is a smooth simple closed
  curve.

## Main results

* `IsComponentAlgebraicLimitCycle.isAlgebraicLimitCycle`: a limit cycle whose range is a connected
  component of the zero set of a polynomial is an algebraic limit cycle.

## Implementation notes

* Isolation is tested against periodic orbits whose ranges lie in an open set around the range of
  the cycle, as in the negation of `PlanarFlowStability.HasNoIsolatedPeriodicOrbits`.
* `IsAlgebraicLimitCycle` is the notion of the ATLAS roadmap page *Algebraic limit cycles in
  planar mass-action systems*, with the zero polynomial excluded.
  `IsComponentAlgebraicLimitCycle` is the source's variant: Craciun and Erban call a limit cycle
  algebraic when it is, in addition, a closed component of the curve on which some real polynomial
  vanishes (§1, p. 2; §4, p. 8), here a connected component of the zero set of that polynomial.
* For the source, a limit cycle counts as stable when every solution starting in a
  forward-invariant annulus around it approaches it as time increases (proof of Theorem 2, p. 16).
  `IsStableLimitCycle` asks, for an open set `U` around the cycle, that from every point of `U`
  some forward solution in `D` exists for all `t ≥ 0`, the existence clause of
  `PlanarFlowStability.IsGloballyAsymptoticallyStable`, and that every forward solution in `D`
  starting in `U` has distance to the range of the cycle tending to `0`. Forward solutions are
  integral curves on `[0, ∞)`.
* The source describes an oval as a connected component that is a diffeomorphic image of a
  circle (§1, p. 2). `IsOval` expresses this as the range of a smooth `1`-periodic immersion of
  `ℝ` that is injective on `[0, 1)`.

## References

* G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
  limit cycles*, arXiv:2406.05057v2 (2025).
-/

public section

namespace MathlibExt.Analysis.ODE.PlanarLimitCycles

open Set Filter Metric MathlibExt.Analysis.ODE.PlanarFlowStability
open scoped Topology ContDiff

/-- **Limit cycles of a planar vector field.** Let $F : \mathbb{R}^2 \to \mathbb{R}^2$ be an
autonomous vector field and $D \subseteq \mathbb{R}^2$. A curve $\gamma : \mathbb{R} \to
\mathbb{R}^2$ is a limit cycle of $F$ in $D$ if it is a periodic orbit of $F$ in $D$, that is, it
satisfies $\gamma'(t) = F(\gamma(t))$ for every real $t$, takes its values in $D$, is periodic
with some period $T > 0$ and is not constant, and if it is isolated: there is an open set
$U \subseteq \mathbb{R}^2$ containing the range $\gamma(\mathbb{R})$ such that every periodic
orbit $\eta$ of $F$ in $D$ with $\eta(\mathbb{R}) \subseteq U$ has
$\eta(\mathbb{R}) = \gamma(\mathbb{R})$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and
non-algebraic limit cycles*, arXiv:2406.05057v2 (2025), §1, p. 2 and §5, p. 16, where a limit
cycle is a closed orbit isolated from the other closed orbits. -/
def IsLimitCycle (F : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsPeriodicOrbit F D γ ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    ∀ η : ℝ → ℝ × ℝ, IsPeriodicOrbit F D η → range η ⊆ U → range η = range γ

/-- **Algebraic limit cycles of a planar vector field.** Let $F : \mathbb{R}^2 \to \mathbb{R}^2$
be an autonomous vector field and $D \subseteq \mathbb{R}^2$. A limit cycle $\gamma$ of $F$ in $D$
(a nonconstant periodic solution $\gamma : \mathbb{R} \to D$ of $\gamma' = F(\gamma)$ with an
open set containing $\gamma(\mathbb{R})$ such that every nonconstant periodic solution with values
in $D$ whose range lies in that set has range $\gamma(\mathbb{R})$) is algebraic if its range
$\gamma(\mathbb{R})$ is contained in the zero set $\{(x, y) \in \mathbb{R}^2 : h(x, y) = 0\}$ of
some nonzero real polynomial $h$ in the two variables $x, y$. The zero polynomial is excluded,
since every set lies in its zero set.

Source: the ATLAS roadmap page *Algebraic limit cycles in planar mass-action systems*, which
credits G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and
non-algebraic limit cycles*, Journal of Mathematical Biology 90(6) (2025), 64,
Theorems 1–3 (not read; unverified). -/
def IsAlgebraicLimitCycle (F : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsLimitCycle F D γ ∧ ∃ h : MvPolynomial (Fin 2) ℝ, h ≠ 0 ∧
    range γ ⊆ {q : ℝ × ℝ | MvPolynomial.eval ![q.1, q.2] h = 0}

/-- **Algebraic limit cycles in the sense of Craciun and Erban.** Let
$F : \mathbb{R}^2 \to \mathbb{R}^2$ be an autonomous vector field and $D \subseteq \mathbb{R}^2$.
A limit cycle $\gamma$ of $F$ in $D$ (a nonconstant periodic solution
$\gamma : \mathbb{R} \to D$ of $\gamma' = F(\gamma)$ with an open set containing
$\gamma(\mathbb{R})$ such that every nonconstant periodic solution with values in $D$ whose range
lies in that set has range $\gamma(\mathbb{R})$) is algebraic in the sense of Craciun and Erban if
its range $\gamma(\mathbb{R})$ is a connected component of the zero set
$\{(x, y) \in \mathbb{R}^2 : h(x, y) = 0\}$ of some real polynomial $h$ in the two variables
$x, y$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and
non-algebraic limit cycles*, arXiv:2406.05057v2 (2025), §1, p. 2 and §4, p. 8. -/
def IsComponentAlgebraicLimitCycle (F : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) :
    Prop :=
  IsLimitCycle F D γ ∧ ∃ (h : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ),
    connectedComponentIn {q : ℝ × ℝ | MvPolynomial.eval ![q.1, q.2] h = 0} p = range γ

/-- **Stable limit cycles of a planar vector field.** Let $F : \mathbb{R}^2 \to \mathbb{R}^2$ be
an autonomous vector field and $D \subseteq \mathbb{R}^2$, and call a forward solution in $D$ a
curve $\eta : \mathbb{R} \to \mathbb{R}^2$ with $\eta'(t) = F(\eta(t))$ and $\eta(t) \in D$ for
every $t \ge 0$ (the derivative at $t = 0$ taken from the right). A limit cycle $\gamma$ of $F$ in
$D$ (a nonconstant periodic solution $\gamma : \mathbb{R} \to D$ of $\gamma' = F(\gamma)$ with an
open set containing $\gamma(\mathbb{R})$ such that every nonconstant periodic solution with values
in $D$ whose range lies in that set has range $\gamma(\mathbb{R})$) is stable if there is an open
set $U \subseteq \mathbb{R}^2$ containing $\gamma(\mathbb{R})$ such that every point of $U$ is the
value $\eta(0)$ of some forward solution $\eta$ in $D$, and every forward solution $\eta$ in $D$
with $\eta(0) \in U$ satisfies $\operatorname{dist}(\eta(t), \gamma(\mathbb{R})) \to 0$ as
$t \to \infty$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and
non-algebraic limit cycles*, arXiv:2406.05057v2 (2025), proof of Theorem 2, §5, p. 16, where a
limit cycle counts as stable when every solution starting in a forward-invariant annulus around it
approaches it as time increases. -/
def IsStableLimitCycle (F : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsLimitCycle F D γ ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
    (∀ q ∈ U, ∃ η : ℝ → ℝ × ℝ, η 0 = q ∧ IsIntegralCurveOn η (fun _ => F) (Ici 0) ∧
      MapsTo η (Ici 0) D) ∧
    ∀ η : ℝ → ℝ × ℝ, IsIntegralCurveOn η (fun _ => F) (Ici 0) → MapsTo η (Ici 0) D →
      η 0 ∈ U → Tendsto (fun t => infDist (η t) (range γ)) atTop (𝓝 0)

/-- **Ovals of a planar set.** A set $C \subseteq \mathbb{R}^2$ is an oval of a set
$Z \subseteq \mathbb{R}^2$ if $C$ is a connected component of $Z$ and a smooth simple closed
curve: $C$ is the range of a map $\varphi : \mathbb{R} \to \mathbb{R}^2$ that is infinitely
differentiable, is injective on $[0, 1)$, and satisfies $\varphi(s + 1) = \varphi(s)$ and
$\varphi'(s) \ne 0$ for every real $s$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and
non-algebraic limit cycles*, arXiv:2406.05057v2 (2025), §1, p. 2, where the ovals of an algebraic
curve are those of its connected components that are diffeomorphic images of the circle
$S^1$. -/
def IsOval (Z C : Set (ℝ × ℝ)) : Prop :=
  (∃ p : ℝ × ℝ, connectedComponentIn Z p = C) ∧ ∃ φ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ φ ∧
    Function.Periodic φ 1 ∧ InjOn φ (Ico 0 1) ∧ (∀ s, deriv φ s ≠ 0) ∧ range φ = C

-- Unfolds `IsLimitCycle`.
theorem isLimitCycle_def {F : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} :
    IsLimitCycle F D γ ↔ IsPeriodicOrbit F D γ ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
      ∀ η : ℝ → ℝ × ℝ, IsPeriodicOrbit F D η → range η ⊆ U → range η = range γ := by
  rw [IsLimitCycle]

-- Unfolds `IsAlgebraicLimitCycle`.
theorem isAlgebraicLimitCycle_def {F : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} :
    IsAlgebraicLimitCycle F D γ ↔ IsLimitCycle F D γ ∧ ∃ h : MvPolynomial (Fin 2) ℝ, h ≠ 0 ∧
      range γ ⊆ {q : ℝ × ℝ | MvPolynomial.eval ![q.1, q.2] h = 0} := by
  rw [IsAlgebraicLimitCycle]

-- Unfolds `IsComponentAlgebraicLimitCycle`.
theorem isComponentAlgebraicLimitCycle_def {F : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)}
    {γ : ℝ → ℝ × ℝ} :
    IsComponentAlgebraicLimitCycle F D γ ↔ IsLimitCycle F D γ ∧
      ∃ (h : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ),
        connectedComponentIn {q : ℝ × ℝ | MvPolynomial.eval ![q.1, q.2] h = 0} p = range γ := by
  rw [IsComponentAlgebraicLimitCycle]

-- Unfolds `IsStableLimitCycle`.
theorem isStableLimitCycle_def {F : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} :
    IsStableLimitCycle F D γ ↔ IsLimitCycle F D γ ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ ⊆ U ∧
      (∀ q ∈ U, ∃ η : ℝ → ℝ × ℝ, η 0 = q ∧ IsIntegralCurveOn η (fun _ => F) (Ici 0) ∧
        MapsTo η (Ici 0) D) ∧
      ∀ η : ℝ → ℝ × ℝ, IsIntegralCurveOn η (fun _ => F) (Ici 0) → MapsTo η (Ici 0) D →
        η 0 ∈ U → Tendsto (fun t => infDist (η t) (range γ)) atTop (𝓝 0) := by
  rw [IsStableLimitCycle]

-- Unfolds `IsOval`.
theorem isOval_def {Z C : Set (ℝ × ℝ)} :
    IsOval Z C ↔ (∃ p : ℝ × ℝ, connectedComponentIn Z p = C) ∧ ∃ φ : ℝ → ℝ × ℝ,
      ContDiff ℝ ∞ φ ∧ Function.Periodic φ 1 ∧ InjOn φ (Ico 0 1) ∧ (∀ s, deriv φ s ≠ 0) ∧
        range φ = C := by
  rw [IsOval]

/-- **Algebraic limit cycles in the sense of Craciun and Erban are algebraic.** Let
$F : \mathbb{R}^2 \to \mathbb{R}^2$ be an autonomous vector field, $D \subseteq \mathbb{R}^2$, and
$\gamma$ a limit cycle of $F$ in $D$ (a nonconstant periodic solution
$\gamma : \mathbb{R} \to D$ of $\gamma' = F(\gamma)$ with an open set containing
$\gamma(\mathbb{R})$ such that every nonconstant periodic solution with values in $D$ whose range
lies in that set has range $\gamma(\mathbb{R})$). If $\gamma(\mathbb{R})$ is a connected component
of the zero set of some real polynomial in $x, y$, then $\gamma(\mathbb{R})$ is contained in the
zero set of some nonzero real polynomial in $x, y$.

Source: derived here. -/
theorem IsComponentAlgebraicLimitCycle.isAlgebraicLimitCycle {F : ℝ × ℝ → ℝ × ℝ}
    {D : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} (hγ : IsComponentAlgebraicLimitCycle F D γ) :
    IsAlgebraicLimitCycle F D γ := by
  obtain ⟨hlc, h, p, hp⟩ := hγ
  refine ⟨hlc, h, ?_, hp ▸ connectedComponentIn_subset _ _⟩
  rintro rfl
  obtain ⟨⟨hcurve, -, ⟨T, hT, hper⟩, -⟩, -⟩ := hlc
  have hcomp : IsCompact (range γ) := hper.compact_of_continuous hT.ne' hcurve.continuous
  have huniv : range γ = univ := by
    rw [← hp]
    simp only [map_zero, ofPred_true, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  rw [huniv] at hcomp
  exact noncompact_univ (ℝ × ℝ) hcomp

end MathlibExt.Analysis.ODE.PlanarLimitCycles
