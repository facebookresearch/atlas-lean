/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.Defs

/-!
# Nonadditive model with a monotone unobservable

In the nonadditive model $Y = m(X, \varepsilon)$, the regressors $X$ have support
$A \subseteq \mathbb{R}^L$ and a continuous density, the unobservable $\varepsilon$ has support
$E \subseteq \mathbb{R}$ and is independent of $X$, and $m : A \times E \to \mathbb{R}$ is
continuous and strictly increasing in $\varepsilon$; only $(Y, X)$ is observed. A function strictly
increasing in $\varepsilon$ has an inverse given $X$, which recovers $\varepsilon$ from $(X, Y)$.
Given a distribution of $X$ on $A$, each pair of a continuous function on $A \times E$ and a
distribution on $E$ generates a distribution of $(Y, X)$; a pair is identified in a product of a
set of such functions and a set of such distributions when every pair there generating the same
distribution of $(Y, X)$ equals it, and two such functions are observationally equivalent when
some distributions in the set make them generate the same distribution of $(Y, X)$.

## Conventions

- Functions on $A \times E$ are functions on pairs of points of $A$ and of $E$.
- Distributions of $X$ and of $\varepsilon$ are probability measures on $A$ and on $E$, and the
  support of the distribution of $X$ is that of its density.
- Observational equivalence of the inverse functions of two functions is read as that of the two
  functions.
-/

public section

open MeasureTheory

namespace Domains.Economics.NonadditiveModel

variable {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}

/-- **Nonadditive function.** For a natural number $L$ and sets $A \subseteq \mathbb{R}^L$ and
$E \subseteq \mathbb{R}$, a nonadditive function is a continuous function
$m : A \times E \to \mathbb{R}$ that is strictly increasing in $\varepsilon \in E$ for each
$x \in A$, as in the model $Y = m(X, \varepsilon)$.

The encoding of a function on $A \times E$ as a function on pairs of points of $A$ and of $E$ is
introduced here.

Source: as defined on the repository page
[Nonadditive model with a monotone unobservable](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonadditive-random-functions/nonadditive-model.md),
which credits [R. L. Matzkin, *Nonparametric estimation of nonadditive random functions*
(Section 2, model (2.1), the two definitions of identification and observational equivalence, and
the construction of the inverse function $v$)][matzkin2003nonparametric] (not read;
unverified). -/
structure NonadditiveFunction (A : Set (Fin L → ℝ)) (E : Set ℝ) extends C(A × E, ℝ) where
  /-- $m(x, \cdot)$ is strictly increasing for each $x \in A$. -/
  strictMono : ∀ x, StrictMono fun e => toFun (x, e)

/-- **Inverse function given $X$.** For a natural number $L$, sets $A \subseteq \mathbb{R}^L$ and
$E \subseteq \mathbb{R}$, and a function $m : A \times E \to \mathbb{R}$ that is strictly increasing
in $\varepsilon$, the inverse of $m$ given $X$ is the function $v$ with $v(x, y) = \varepsilon$ if
and only if $y = m(x, \varepsilon)$, for $x \in A$, $\varepsilon \in E$ and $y$ a value of
$m(x, \cdot)$. It does not require $m$ to be continuous.

The domain of $v(x, \cdot)$, the set of values of $m(x, \cdot)$, on which $v$ takes its values in
$E$, is introduced here.

Source: as defined on the repository page
[Nonadditive model with a monotone unobservable](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonadditive-random-functions/nonadditive-model.md),
which credits [R. L. Matzkin, *Nonparametric estimation of nonadditive random functions*
(Section 2, model (2.1), the two definitions of identification and observational equivalence, and
the construction of the inverse function $v$)][matzkin2003nonparametric] (not read;
unverified). -/
noncomputable def inverse (m : A × E → ℝ) (hm : ∀ x, StrictMono fun e => m (x, e)) (x : A)
    (y : Set.range fun e => m (x, e)) : E :=
  (Equiv.ofInjective _ (hm x).injective).symm y

/-- **Distribution of the regressors.** For a natural number $L$ and a set
$A \subseteq \mathbb{R}^L$, the regressors $X$ have support $A$ and a continuous density $f_X$.

The encoding of the distribution of $X$ as a probability measure on $A$ whose image in
$\mathbb{R}^L$ has the density $f_X$, with the support of $f_X$ equal to $A$, is introduced here.

Source: as defined on the repository page
[Nonadditive model with a monotone unobservable](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonadditive-random-functions/nonadditive-model.md),
which credits [R. L. Matzkin, *Nonparametric estimation of nonadditive random functions*
(Section 2, model (2.1), the two definitions of identification and observational equivalence, and
the construction of the inverse function $v$)][matzkin2003nonparametric] (not read;
unverified). -/
structure RegressorDistribution (A : Set (Fin L → ℝ)) where
  /-- The distribution of $X$. -/
  law : ProbabilityMeasure A
  /-- The density $f_X$. -/
  density : (Fin L → ℝ) → ℝ
  /-- $f_X$ is continuous. -/
  continuous_density : Continuous density
  /-- $f_X$ is nonnegative. -/
  density_nonneg : ∀ x, 0 ≤ density x
  /-- The distribution of $X$ has the density $f_X$. -/
  map_law :
    (law : Measure A).map Subtype.val = volume.withDensity fun x => ENNReal.ofReal (density x)
  /-- The support of $f_X$ is $A$. -/
  tsupport_density : tsupport density = A

/-- **Generated distribution of the observables.** For a natural number $L$, sets
$A \subseteq \mathbb{R}^L$ and $E \subseteq \mathbb{R}$, a distribution of the regressors $X$ on
$A$, a continuous function $m' : A \times E \to \mathbb{R}$, and a distribution $F'_\varepsilon$ on
$E$, the distribution $F_{Y,X}(\cdot\,; m', F'_\varepsilon)$ of the observables generated by
$(m', F'_\varepsilon)$ is the distribution of $(Y, X)$ with $Y = m'(X, \varepsilon)$, where
$\varepsilon$ has distribution $F'_\varepsilon$ and is independent of $X$. It does not require $X$
to have a continuous density with support $A$, $m'$ to be strictly increasing in $\varepsilon$, or
$F'_\varepsilon$ to have support $E$.

The encoding of the distributions of $X$ and of $\varepsilon$ as probability measures on $A$ and on
$E$ is introduced here.

Source: as defined on the repository page
[Nonadditive model with a monotone unobservable](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonadditive-random-functions/nonadditive-model.md),
which credits [R. L. Matzkin, *Nonparametric estimation of nonadditive random functions*
(Section 2, model (2.1), the two definitions of identification and observational equivalence, and
the construction of the inverse function $v$)][matzkin2003nonparametric] (not read;
unverified). -/
noncomputable def generatedDistribution (μ : ProbabilityMeasure A) (m : C(A × E, ℝ))
    (F : ProbabilityMeasure E) : Measure (ℝ × (Fin L → ℝ)) :=
  ((μ : Measure A).prod (F : Measure E)).map fun p => (m p, (p.1 : Fin L → ℝ))

/-- **Identification.** For a natural number $L$, sets $A \subseteq \mathbb{R}^L$ and
$E \subseteq \mathbb{R}$, and a distribution of the regressors $X$ on $A$, let $\mathcal{M}$ be a
set of continuous functions $A \times E \to \mathbb{R}$ and $\Gamma$ a set of distributions on
$E$, and write $F_{Y,X}(\cdot\,; m', F'_\varepsilon)$ for the distribution of the observables
generated by $(m', F'_\varepsilon)$: the distribution of $(Y, X)$ with $Y = m'(X, \varepsilon)$,
where $\varepsilon$ has distribution $F'_\varepsilon$ and is independent of $X$. The pair
$(m, F_\varepsilon)$ is identified in $\mathcal{M} \times \Gamma$ if it lies there and every
$(m', F'_\varepsilon) \in \mathcal{M} \times \Gamma$ with
$F_{Y,X}(\cdot\,; m', F'_\varepsilon) = F_{Y,X}(\cdot\,; m, F_\varepsilon)$ equals
$(m, F_\varepsilon)$. It does not require $X$ to have a continuous density with support $A$, the
functions in $\mathcal{M}$ to be strictly increasing in $\varepsilon$, or the distributions in
$\Gamma$ to have support $E$.

Source: as defined on the repository page
[Nonadditive model with a monotone unobservable](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonadditive-random-functions/nonadditive-model.md),
which credits [R. L. Matzkin, *Nonparametric estimation of nonadditive random functions*
(Section 2, model (2.1), the two definitions of identification and observational equivalence, and
the construction of the inverse function $v$)][matzkin2003nonparametric] (not read;
unverified). -/
def IsIdentified (μ : ProbabilityMeasure A) (M : Set C(A × E, ℝ)) (Γ : Set (ProbabilityMeasure E))
    (m : C(A × E, ℝ)) (F : ProbabilityMeasure E) : Prop :=
  m ∈ M ∧ F ∈ Γ ∧ ∀ m' ∈ M, ∀ F' ∈ Γ,
    generatedDistribution μ m' F' = generatedDistribution μ m F → m' = m ∧ F' = F

/-- **Observational equivalence.** For a natural number $L$, sets $A \subseteq \mathbb{R}^L$ and
$E \subseteq \mathbb{R}$, a distribution of the regressors $X$ on $A$, and a set $\Gamma$ of
distributions on $E$, two continuous functions $m, m' : A \times E \to \mathbb{R}$ are
observationally equivalent if there are distributions in $\Gamma$ with which they generate the same
distribution of $(Y, X)$, where $Y = m(X, \varepsilon)$, respectively $Y = m'(X, \varepsilon)$,
with $\varepsilon$ independent of $X$. The same definition applies to the inverse functions $v$,
with $v(x, y) = \varepsilon$ if and only if $y = m(x, \varepsilon)$. It does not require $X$ to have
a continuous density with support $A$, $m$ and $m'$ to be strictly increasing in $\varepsilon$, or
the distributions in $\Gamma$ to have support $E$.

Reading the observational equivalence of two inverse functions as that of the functions they invert
is introduced here.

Source: as defined on the repository page
[Nonadditive model with a monotone unobservable](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/nonseparable-and-quantile-models/nonadditive-random-functions/nonadditive-model.md),
which credits [R. L. Matzkin, *Nonparametric estimation of nonadditive random functions*
(Section 2, model (2.1), the two definitions of identification and observational equivalence, and
the construction of the inverse function $v$)][matzkin2003nonparametric] (not read;
unverified). -/
def ObservationallyEquivalent (μ : ProbabilityMeasure A) (Γ : Set (ProbabilityMeasure E))
    (m m' : C(A × E, ℝ)) : Prop :=
  ∃ F ∈ Γ, ∃ F' ∈ Γ, generatedDistribution μ m F = generatedDistribution μ m' F'

theorem toFun_inverse (m : A × E → ℝ) (hm : ∀ x, StrictMono fun e => m (x, e)) (x : A)
    (y : Set.range fun e => m (x, e)) : m (x, inverse m hm x y) = y := by
  rw [inverse]
  exact congrArg Subtype.val ((Equiv.ofInjective _ (hm x).injective).apply_symm_apply y)

theorem inverse_eq_iff (m : A × E → ℝ) (hm : ∀ x, StrictMono fun e => m (x, e)) (x : A)
    (y : Set.range fun e => m (x, e)) (e : E) : inverse m hm x y = e ↔ (y : ℝ) = m (x, e) := by
  rw [inverse, Equiv.symm_apply_eq, Subtype.ext_iff]
  rfl

theorem generatedDistribution_def (μ : ProbabilityMeasure A) (m : C(A × E, ℝ))
    (F : ProbabilityMeasure E) :
    generatedDistribution μ m F =
      ((μ : Measure A).prod (F : Measure E)).map fun p => (m p, (p.1 : Fin L → ℝ)) := by
  rw [generatedDistribution]

theorem isIdentified_iff (μ : ProbabilityMeasure A) (M : Set C(A × E, ℝ))
    (Γ : Set (ProbabilityMeasure E)) (m : C(A × E, ℝ)) (F : ProbabilityMeasure E) :
    IsIdentified μ M Γ m F ↔ m ∈ M ∧ F ∈ Γ ∧ ∀ m' ∈ M, ∀ F' ∈ Γ,
      generatedDistribution μ m' F' = generatedDistribution μ m F → m' = m ∧ F' = F := Iff.rfl

theorem observationallyEquivalent_iff (μ : ProbabilityMeasure A) (Γ : Set (ProbabilityMeasure E))
    (m m' : C(A × E, ℝ)) :
    ObservationallyEquivalent μ Γ m m' ↔
      ∃ F ∈ Γ, ∃ F' ∈ Γ, generatedDistribution μ m F = generatedDistribution μ m' F' := Iff.rfl

end Domains.Economics.NonadditiveModel
