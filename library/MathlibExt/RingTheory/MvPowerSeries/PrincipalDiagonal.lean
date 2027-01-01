/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DirectionalDiagonal

/-!
# Principal diagonal of a multivariate formal power series
-/

namespace MvPowerSeries

open MathlibExt.Combinatorics

/-- **Principal diagonal of a formal power series over a field.** Let $K$ be a field of any
characteristic and $H$ a formal power series in $d \ge 1$ variables over $K$. Its principal
diagonal is the univariate series over $K$ whose coefficient at each $n \ge 0$ is the
coefficient of $H$ at $(n,\ldots,n)$, including the constant term at $n = 0$.
The lower bound on $d$ specifies the domain, although the coefficient rule needs no such bound.

Source: Yining Hu, *Implicit Function Theorem for Formal Power Series*, *Integers* **18A**
(2018), A9, Definition 2, p. 4, restricted to nonnegative exponents as in Proposition 3. -/
@[expose] public noncomputable def principalDiagonal {K : Type*} [Field K] {d : ℕ}
    (_hd : 1 ≤ d) (H : MvPowerSeries (Fin d) K) :
    {D : PowerSeries K // ∀ n : ℕ, PowerSeries.coeff n D =
      coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n) H} :=
  ⟨directionalDiagonalSeries H (fun _ => 1), fun n =>
    coeff_directionalDiagonalSeries H _ n _ fun _ => by simp⟩

end MvPowerSeries
