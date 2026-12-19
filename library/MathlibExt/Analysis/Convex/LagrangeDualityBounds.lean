/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LagrangeDuality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bounds and single-coordinate multipliers for Lagrange duality

For real-valued objectives with finitely many inequality constraints, this module gives bounds
on the extended-real values of the primal and dual problems, and evaluates the Lagrangian at a
multiplier supported on one coordinate. No convexity or structure on the domain type is needed.
-/

namespace MathlibExt.Analysis.Convex.LagrangeDuality

variable {E ι : Type*} [Fintype ι] {D : Set E} {f₀ : E → ℝ} {f : ι → E → ℝ}

/-- **Lagrangian with a single-coordinate multiplier.** For a finite constraint index type with
decidable equality, the multiplier equal to $t$ at $i$ and zero elsewhere gives
$L(x, t e_i)=f_0(x)+t f_i(x)$. The formula also holds when $t = 0$ or $t < 0$. -/
public theorem lagrangian_single [DecidableEq ι] (f₀ : E → ℝ) (f : ι → E → ℝ)
    (x : E) (i : ι) (t : ℝ) : lagrangian f₀ f x (Pi.single i t) = f₀ x + t * f i x := by
  simp [lagrangian, Pi.single_apply, ite_mul]

/-- **Lower bounds on the dual function.** For a real-valued objective and finitely many
real-valued inequality constraints, an extended real $a$ is at most $g(\mu)$ exactly when it
bounds $L(x,\mu)$ below for every $x\in D$. The multiplier need not be nonnegative, and the
condition on $x$ is vacuous when $D$ is empty. -/
public theorem le_dualFunction_iff {μ : ι → ℝ} {a : EReal} :
    a ≤ dualFunction D f₀ f μ ↔ ∀ x ∈ D, a ≤ (lagrangian f₀ f x μ : EReal) :=
  le_iInf₂_iff

omit [Fintype ι] in
/-- **Primal bound from a feasible point.** For a real-valued objective and a family of
real-valued inequality constraints, a point $x\in D$ with $f_i(x)\le 0$ for every $i$ supplies the
upper bound $p^\star \le f_0(x)$ on the extended-real primal value. -/
public theorem primalValue_le_of_feasible {x : E} (hxD : x ∈ D) (hx : ∀ i, f i x ≤ 0) :
    primalValue D f₀ f ≤ (f₀ x : EReal) :=
  iInf₂_le x ⟨hxD, hx⟩

/-- **Dual bound from a feasible multiplier.** For a real-valued objective and finitely many
real-valued inequality constraints, a componentwise nonnegative multiplier $\mu$ supplies the
lower bound $g(\mu)\le d^\star$ on the extended-real dual value, with no restriction on $D$. -/
public theorem le_dualValue {μ : ι → ℝ} (hμ : 0 ≤ μ) :
    dualFunction D f₀ f μ ≤ dualValue D f₀ f :=
  le_iSup₂ (f := fun η (_ : 0 ≤ η) => dualFunction D f₀ f η) μ hμ

end MathlibExt.Analysis.Convex.LagrangeDuality
