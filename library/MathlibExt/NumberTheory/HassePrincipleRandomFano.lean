/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Assembly

/-!
# The Hasse principle for random Fano hypersurfaces

The proportion of degree-`d` hypersurfaces in `ℙⁿ` of height at most `A` that have a rational
point tends to the local density as `A → ∞`, for `2 ≤ d ≤ n` and `(d, n) ≠ (3, 3)`.
Formalized here from T. Browning, P. Le Boudec and W. Sawin, *The Hasse principle for random Fano
hypersurfaces*, Annals of Mathematics 197 (2023), Theorem 1.1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

open Filter

variable (d n : ℕ)

/-- **Density of soluble Fano hypersurfaces.** Let $d$ and $n$ be natural numbers with $d \ge 2$,
$n \ge d$ and $(d, n) \ne (3, 3)$. Then the proportion $\rho_{d,n}(A)$ of degree-$d$
hypersurfaces in $\mathbb{P}^n$ of height at most $A$ that have a rational point tends to the
local density $\rho^{\mathrm{loc}}_{d,n}$ as the real number $A$ tends to $\infty$.

Source: T. Browning, P. L. Boudec, and W. Sawin, `The Hasse principle for random Fano hypersurfaces`, Annals of Math, 197 (3) 2023. Statement taken from ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2023-197-3-HassePrincipleRandomFano.lean Via leanprover/lean-eval@38361be, problem `annals_hasse_principle_random_fano`.
-/
public theorem theorem_1_1 (hd : 2 ≤ d) (h₁ : d ≤ n) (h₂ : (d, n) ≠ (3, 3)) :
    Tendsto (ρ d n) atTop (nhds (ρLoc d n)) := by
  rcases eq_or_lt_of_le hd with rfl | h
  · exact quadrics n h₁
  exact higher_of_core d n h h₁ (Core.core_of_sparse d n h h₁ h₂)

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
