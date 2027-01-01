/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# CES economies in standard form

A CES economy in standard form (`Economy`) has $N + 1$ reproducible producers, producer $0$
being final demand, and $F$ factors, with input-output parameters, elasticities of substitution
and normalizing constants. This file defines its producers' output (`Economy.output`), its
aggregate output (`Economy.aggregateOutput`) and its feasible allocations (`Economy.IsFeasible`);
and, from prices and an allocation, the input-output matrix (`inputOutputMatrix`), the Leontief
inverse (`leontiefInverse`), and the input-output covariance and variance (`ioCovariance`,
`ioVariance`).

Not stated: the page's claims that any nested-CES economy with a representative consumer can be
put in this form by treating each CES aggregator as a producer, and that such an economy is an
efficient production economy with Hicks-neutral productivity. The steady state at which the page
evaluates the input-output matrix, the Leontief inverse and the input-output covariance is not
encoded either: they are defined here for any prices and allocation, at which a row of the
input-output matrix need not be a probability vector.

## References

* [D. R. Baqaee and E. Farhi, *The macroeconomic impact of microeconomic shocks: beyond Hulten's
  theorem*][baqaee2019macroeconomic] (not read; unverified)
-/

@[expose] public section

namespace Domains.Economics.InputOutput.CESStandardForm

variable {N F : ℕ}

/-- **CES economy in standard form.** A CES economy in standard form has

- $N + 1$ reproducible producers, indexed $0, 1, \dots, N$, where producer $0$ is final demand;
- $F$ factors, indexed $N + 1, \dots, N + F$;
- input-output parameters $\omega = (\omega_{ij})$ with $\omega_{ij} \in [0, 1]$ and
  $\sum_{j=1}^{N+F} \omega_{ij} = 1$ for $0 \le i \le N$, with $\omega_{fj} = 0$ and
  $\omega_{0f} = 0$ for factors $f$ (final demand buys no factor directly), and
  $\omega_{i0} = 0$ for every $i$;
- elasticities of substitution $\theta_i > 0$ for $0 \le i \le N$, with $\theta_i \ne 1$;
- normalizing constants $\bar y_i$ and $\bar x_{ij}$ for outputs and input quantities, and
  $\bar Y$ for aggregate output.

Here producers and factors together are indexed by $0, 1, \dots, N + F$, the producers being
the indices at most $N$ and the factors the others; the elasticities and the input constants are
also given at the factors, where they are not used. The conditions on $\omega$ and $\theta$ are
carried as fields; the formulas of `Economy.output`, `Economy.aggregateOutput` and
`Economy.IsFeasible` do not use them. The producers' output constants $\bar y_i$ and the
aggregate constant $\bar Y$ are nonzero, as the page's ratios $y_i / \bar y_i$ and $Y / \bar Y$
require; with them, the forms $y_i = \bar y_i A_i (\cdots)$ and $Y = \bar Y y_0 / \bar y_0$ used
below are equivalent to the page's ratio equations. The page treats the Cobb–Douglas case as the
limit $\theta_i \to 1$, which this structure does not cover.

Source: as defined on the repository page `nested-ces-economy-in-standard-form.md` in the
folder `beyond-hulten-s-theorem/` of `graph/roadmap/Economics/general-equilibrium/`
`production-networks/`, which credits [D. R. Baqaee and E. Farhi, *The macroeconomic impact of
microeconomic shocks: beyond Hulten's theorem*][baqaee2019macroeconomic] (Section 4, the standard
form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised
September 2018, pp. 22–24.) (not read; unverified). -/
structure Economy (N F : ℕ) where
  /-- The input-output parameter $\omega_{ij}$, the weight of input $j$ in producer $i$'s
  aggregator. -/
  weight : Fin (N + F + 1) → Fin (N + F + 1) → ℝ
  /-- The elasticity of substitution $\theta_i$ of producer $i$. -/
  elasticity : Fin (N + F + 1) → ℝ
  /-- The normalizing constant $\bar y_i$ of output $i$. -/
  outputScale : Fin (N + F + 1) → ℝ
  /-- The normalizing constant $\bar x_{ij}$ of producer $i$'s input of $j$. -/
  inputScale : Fin (N + F + 1) → Fin (N + F + 1) → ℝ
  /-- The normalizing constant $\bar Y$ of aggregate output. -/
  aggregateScale : ℝ
  /-- Every input-output parameter lies in $[0, 1]$. -/
  weight_mem_Icc : ∀ i j, weight i j ∈ Set.Icc 0 1
  /-- Each producer's parameters over the inputs $1, \dots, N + F$ sum to $1$. -/
  sum_weight : ∀ i : Fin (N + F + 1), (i : ℕ) ≤ N → ∑ j : Fin (N + F), weight i j.succ = 1
  /-- Factors use no inputs. -/
  weight_factor : ∀ f j : Fin (N + F + 1), N < (f : ℕ) → weight f j = 0
  /-- Final demand buys no factor directly. -/
  weight_zero_factor : ∀ f : Fin (N + F + 1), N < (f : ℕ) → weight 0 f = 0
  /-- No producer uses final demand as an input. -/
  weight_final : ∀ i, weight i 0 = 0
  /-- Each producer's elasticity of substitution is positive. -/
  elasticity_pos : ∀ i : Fin (N + F + 1), (i : ℕ) ≤ N → 0 < elasticity i
  /-- No producer's elasticity of substitution is $1$. -/
  elasticity_ne_one : ∀ i : Fin (N + F + 1), (i : ℕ) ≤ N → elasticity i ≠ 1
  /-- Each producer's output normalizing constant is nonzero. -/
  outputScale_ne_zero : ∀ i : Fin (N + F + 1), (i : ℕ) ≤ N → outputScale i ≠ 0
  /-- The aggregate output normalizing constant is nonzero. -/
  aggregateScale_ne_zero : aggregateScale ≠ 0

namespace Economy

/-- **Output of a producer.** In a CES economy in standard form, reproducible producer $i$, with
Hicks-neutral technology $A_i$, produces

$$\frac{y_i}{\bar y_i} = A_i \Bigl(\sum_{j=1}^{N+F} \omega_{ij}
\Bigl(\frac{x_{ij}}{\bar x_{ij}}\Bigr)^{\frac{\theta_i - 1}{\theta_i}}\Bigr)^{
\frac{\theta_i}{\theta_i - 1}}$$

from inputs $x_{ij}$.

Here `E.output A i _hi x` is the output $y_i$, the right side times $\bar y_i$; since
$\bar y_i \ne 0$, this is equivalent to the page's equation. Divisions by zero are read as $0$,
and real powers are defined for all real bases: $0^s = 0$ for $s \ne 0$, $0^0 = 1$, and
$x^s = |x|^s \cos(\pi s)$ for $x < 0$. Allowing zero and negative inputs is
introduced here; positive inputs are the intended ones. In particular, for a zero input $x_{ij}$
with $\omega_{ij} > 0$ and $\theta_i < 1$, its term is $0$, not the limit $+\infty$ of the
formula as $x_{ij} \to 0^+$. The formula does not use the hypothesis `_hi` that $i$ is a
reproducible producer.

Source: as defined on the repository page `nested-ces-economy-in-standard-form.md` in the
folder `beyond-hulten-s-theorem/` of `graph/roadmap/Economics/general-equilibrium/`
`production-networks/`, which credits [D. R. Baqaee and E. Farhi, *The macroeconomic impact of
microeconomic shocks: beyond Hulten's theorem*][baqaee2019macroeconomic] (Section 4, the standard
form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised
September 2018, pp. 22–24.) (not read; unverified). -/
noncomputable def output (E : Economy N F) (A : Fin (N + F + 1) → ℝ) (i : Fin (N + F + 1))
    (_hi : (i : ℕ) ≤ N) (x : Fin (N + F + 1) → ℝ) : ℝ :=
  E.outputScale i * (A i * (∑ j : Fin (N + F), E.weight i j.succ *
    (x j.succ / E.inputScale i j.succ) ^ ((E.elasticity i - 1) / E.elasticity i)) ^
      (E.elasticity i / (E.elasticity i - 1)))

/-- **Aggregate output.** In a CES economy in standard form, aggregate output $Y$ is given by
$Y / \bar Y = y_0 / \bar y_0$, the output of final demand relative to its normalizing constant.

Here `E.aggregateOutput y` is $Y = \bar Y \, y_0 / \bar y_0$; since $\bar Y \ne 0$ and
$\bar y_0 \ne 0$, this is equivalent to the page's equation.

Source: as defined on the repository page `nested-ces-economy-in-standard-form.md` in the
folder `beyond-hulten-s-theorem/` of `graph/roadmap/Economics/general-equilibrium/`
`production-networks/`, which credits [D. R. Baqaee and E. Farhi, *The macroeconomic impact of
microeconomic shocks: beyond Hulten's theorem*][baqaee2019macroeconomic] (Section 4, the standard
form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised
September 2018, pp. 22–24.) (not read; unverified). -/
noncomputable def aggregateOutput (E : Economy N F) (y : Fin (N + F + 1) → ℝ) : ℝ :=
  E.aggregateScale * (y 0 / E.outputScale 0)

/-- **Feasible allocation.** In a CES economy in standard form with technologies $A_i$, an
allocation of inputs $x_{ij}$ and outputs $y_i$ is feasible when factors are endowments,
$y_f = \bar y_f$, each reproducible producer $i$ produces $y_i$ from its inputs $x_{ij}$
(`Economy.output`), and markets clear:

$$y_i = \sum_{j=0}^{N} x_{ji} \qquad \text{for every good and factor } i \ge 1.$$

Here the page's equations are named a feasible allocation, and production is written as
$y_i = \bar y_i A_i (\cdots)$ (`Economy.output`), equivalent to the page's ratio form since
$\bar y_i \ne 0$.

Source: as defined on the repository page `nested-ces-economy-in-standard-form.md` in the
folder `beyond-hulten-s-theorem/` of `graph/roadmap/Economics/general-equilibrium/`
`production-networks/`, which credits [D. R. Baqaee and E. Farhi, *The macroeconomic impact of
microeconomic shocks: beyond Hulten's theorem*][baqaee2019macroeconomic] (Section 4, the standard
form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised
September 2018, pp. 22–24.) (not read; unverified). -/
def IsFeasible (E : Economy N F) (A : Fin (N + F + 1) → ℝ)
    (x : Fin (N + F + 1) → Fin (N + F + 1) → ℝ) (y : Fin (N + F + 1) → ℝ) : Prop :=
  (∀ f : Fin (N + F + 1), N < (f : ℕ) → y f = E.outputScale f) ∧
    (∀ (i : Fin (N + F + 1)) (hi : (i : ℕ) ≤ N), y i = E.output A i hi (x i)) ∧
    ∀ i : Fin (N + F + 1), 1 ≤ (i : ℕ) → y i = ∑ j : Fin (N + 1), x (Fin.castLE (by omega) j) i

end Economy

/-- **Input-output matrix.** In a CES economy in standard form, at the steady state, the
input-output matrix $\Omega$ has entries

$$\Omega_{ij} = \frac{p_j x_{ij}}{p_i y_i},$$

expenditure by $i$ on $j$ as a share of $i$'s sales.

Here $p$ are prices and $(x, y)$ an allocation, both arbitrary, and divisions by zero are read
as $0$. Allowing any prices and allocation, not only the steady state's, is introduced here;
the steady state is the intended one.

Source: as defined on the repository page `nested-ces-economy-in-standard-form.md` in the
folder `beyond-hulten-s-theorem/` of `graph/roadmap/Economics/general-equilibrium/`
`production-networks/`, which credits [D. R. Baqaee and E. Farhi, *The macroeconomic impact of
microeconomic shocks: beyond Hulten's theorem*][baqaee2019macroeconomic] (Section 4, the standard
form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised
September 2018, pp. 22–24.) (not read; unverified). -/
noncomputable def inputOutputMatrix (p : Fin (N + F + 1) → ℝ)
    (x : Fin (N + F + 1) → Fin (N + F + 1) → ℝ) (y : Fin (N + F + 1) → ℝ) :
    Matrix (Fin (N + F + 1)) (Fin (N + F + 1)) ℝ :=
  Matrix.of fun i j => p j * x i j / (p i * y i)

/-- **Leontief inverse.** In a CES economy in standard form, the Leontief inverse is
$\Psi = (I - \Omega)^{-1}$, where $\Omega$ is the input-output matrix; $\Psi_{(i)}$ denotes its
$i$th column.

Here $\Psi$ is read as $0$ when $I - \Omega$ is not invertible, and $\Omega$ is
`inputOutputMatrix p x y`. Allowing any prices and allocation, not only the
steady state's, is introduced here; the steady state is the intended one.

Source: as defined on the repository page `nested-ces-economy-in-standard-form.md` in the
folder `beyond-hulten-s-theorem/` of `graph/roadmap/Economics/general-equilibrium/`
`production-networks/`, which credits [D. R. Baqaee and E. Farhi, *The macroeconomic impact of
microeconomic shocks: beyond Hulten's theorem*][baqaee2019macroeconomic] (Section 4, the standard
form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised
September 2018, pp. 22–24.) (not read; unverified). -/
noncomputable def leontiefInverse (p : Fin (N + F + 1) → ℝ)
    (x : Fin (N + F + 1) → Fin (N + F + 1) → ℝ) (y : Fin (N + F + 1) → ℝ) :
    Matrix (Fin (N + F + 1)) (Fin (N + F + 1)) ℝ :=
  (1 - inputOutputMatrix p x y)⁻¹

/-- **Input-output covariance.** In a CES economy in standard form, for vectors $u, v$ indexed
by producers and factors, and a producer $k$, the input-output covariance is

$$\operatorname{Cov}_{\Omega^{(k)}}(u, v) = \sum_{l} \Omega_{kl}\, u_l v_l -
\Bigl(\sum_l \Omega_{kl} u_l\Bigr)\Bigl(\sum_l \Omega_{kl} v_l\Bigr),$$

which the page reads as the covariance of $u$ and $v$ under the probability vector given by
$k$'s row of the input-output matrix $\Omega$ at the steady state.

Here $\Omega$ is `inputOutputMatrix p x y`, and the formula does not use the hypothesis `_hk`
that $k$ is a producer. Allowing any prices and allocation, not only the steady state's, is
introduced here; the steady state is the intended one. For other prices and allocations, $k$'s
row of $\Omega$ need not be a probability vector.

Source: as defined on the repository page `nested-ces-economy-in-standard-form.md` in the
folder `beyond-hulten-s-theorem/` of `graph/roadmap/Economics/general-equilibrium/`
`production-networks/`, which credits [D. R. Baqaee and E. Farhi, *The macroeconomic impact of
microeconomic shocks: beyond Hulten's theorem*][baqaee2019macroeconomic] (Section 4, the standard
form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised
September 2018, pp. 22–24.) (not read; unverified). -/
noncomputable def ioCovariance (p : Fin (N + F + 1) → ℝ)
    (x : Fin (N + F + 1) → Fin (N + F + 1) → ℝ) (y : Fin (N + F + 1) → ℝ)
    (k : Fin (N + F + 1)) (_hk : (k : ℕ) ≤ N) (u v : Fin (N + F + 1) → ℝ) : ℝ :=
  (∑ l, inputOutputMatrix p x y k l * u l * v l) -
    (∑ l, inputOutputMatrix p x y k l * u l) * (∑ l, inputOutputMatrix p x y k l * v l)

/-- **Input-output variance.** In a CES economy in standard form, for a vector $u$ indexed by
producers and factors and a producer $k$, the input-output variance is

$$\operatorname{Var}_{\Omega^{(k)}}(u) = \operatorname{Cov}_{\Omega^{(k)}}(u, u).$$

Here the covariance is `ioCovariance p x y k hk`. Allowing any prices and allocation, not only
the steady state's, is introduced here; the steady state is the intended one.

Source: as defined on the repository page `nested-ces-economy-in-standard-form.md` in the
folder `beyond-hulten-s-theorem/` of `graph/roadmap/Economics/general-equilibrium/`
`production-networks/`, which credits [D. R. Baqaee and E. Farhi, *The macroeconomic impact of
microeconomic shocks: beyond Hulten's theorem*][baqaee2019macroeconomic] (Section 4, the standard
form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised
September 2018, pp. 22–24.) (not read; unverified). -/
noncomputable def ioVariance (p : Fin (N + F + 1) → ℝ)
    (x : Fin (N + F + 1) → Fin (N + F + 1) → ℝ) (y : Fin (N + F + 1) → ℝ)
    (k : Fin (N + F + 1)) (hk : (k : ℕ) ≤ N) (u : Fin (N + F + 1) → ℝ) : ℝ :=
  ioCovariance p x y k hk u u

end Domains.Economics.InputOutput.CESStandardForm
