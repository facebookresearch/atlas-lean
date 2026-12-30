/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Consumer growth through shared limiting factors

* `Domains.Biology.Ecology.LimitingFactorConsumerGrowth.consumerGrowthField`: the consumer
  component $(x, R) \mapsto (x_i g_i(R))_i$ of the vector field of $n$ consumer species whose per
  capita growth rates depend only on the levels $R$ of $k$ limiting factors.
* `Domains.Biology.Ecology.LimitingFactorConsumerGrowth.affineGrowthRates`: the affine per capita
  growth rates $g_i(R) = b_i \cdot R - m_i$.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace Domains.Biology.Ecology.LimitingFactorConsumerGrowth

/-- **Consumer growth through shared limiting factors.** Let $n$ be the number of consumer species
and $k$ the number of limiting factors, with densities $x \in \mathbb{R}^n$ and factor levels
$R \in \mathbb{R}^k$. For per capita growth rates $g_1, \dots, g_n$, each a real-valued function
of $R$ alone, the consumer component of the vector field is the map

$$(x, R) \longmapsto \bigl(x_i g_i(R)\bigr)_{i=1}^n.$$

Thus $\dot x_i(t) = x_i(t) g_i(R(t))$ along a trajectory of a vector field with this consumer
component; the component specifies no evolution law for $R$.

The page takes $n \ge 1$ and the densities nonnegative; the map is defined for every $n$ and every
$x \in \mathbb{R}^n$.

Source: as defined on the repository page `graph/roadmap/Biology/population-dynamics/`
`lotka-volterra-predator-prey-model/competition-and-coexistence/`
`limiting-factors-and-consumer-growth.md`, which credits [R. A. Armstrong and R. McGehee,
*Competitive exclusion* (Section 1, equations (4) and (7), pp. 153–154)][armstrong1980competitive]
(not read; unverified). -/
def consumerGrowthField {n k : ℕ} (g : Fin n → (Fin k → ℝ) → ℝ) (x : Fin n → ℝ)
    (R : Fin k → ℝ) : Fin n → ℝ :=
  fun i => x i * g i R

/-- **Affine growth rates.** For a real $n \times k$ matrix $B$ with rows $b_1, \dots, b_n$ and
$m \in \mathbb{R}^n$, the affine per capita growth rates of $n$ consumer species on $k$ limiting
factors are

$$g_i(R) = b_i \cdot R - m_i, \qquad R \in \mathbb{R}^k,\ i = 1, \dots, n.$$

The case $k = 0$ is allowed, with the empty dot product equal to $0$.

The page takes $n \ge 1$; the definition does not require it.

Source: as defined on the repository page `graph/roadmap/Biology/population-dynamics/`
`lotka-volterra-predator-prey-model/competition-and-coexistence/`
`limiting-factors-and-consumer-growth.md`, which credits [R. A. Armstrong and R. McGehee,
*Competitive exclusion* (equation (1), p. 152, for the sign convention)][armstrong1980competitive]
(not read; unverified). -/
def affineGrowthRates {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (m : Fin n → ℝ) :
    Fin n → (Fin k → ℝ) → ℝ :=
  fun i R => B i ⬝ᵥ R - m i

end Domains.Biology.Ecology.LimitingFactorConsumerGrowth
