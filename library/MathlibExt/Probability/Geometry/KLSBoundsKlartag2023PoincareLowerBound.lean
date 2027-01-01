/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLS
import MathlibExt.Probability.Geometry.KLSReverse.Boundary

/-!
# The lower Poincaré–Cheeger comparison

Apply the boundary estimate to every strictly positive real bound, then pass to the infimum.
-/

open MeasureTheory
open scoped ENNReal
open MathlibExt.Probability.ThinShell

namespace MathlibExt.Probability.KLS

/-- **Lower Poincaré–Cheeger comparison with coefficient 1/9.** Let $n \ge 1$ and let $\mu$ be an
isotropic log-concave probability measure on $\mathbb{R}^n$, with inverse Cheeger constant
$\psi(\mu) \in [0, \infty]$ and smooth Poincaré constant $C_P(\mu) \in [0, \infty]$. Then
$\frac{1}{9} \psi(\mu)^2 \le C_P(\mu)$.

Source: Klartag, arXiv:2303.14938v1 (2023), equation comparing `psi` and `C_P`. -/
public theorem klartag2023_poincare_lower_bound {n : ℕ} (hn : 0 < n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsIsotropicLogConcave μ) :
    ENNReal.ofReal (1 / 9) * inverseCheegerConstant μ ^ 2 ≤
      smoothPoincareConstant μ := by
  -- The estimate does not use isotropy of the moments and applies in every positive dimension.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := hμ.1
  refine le_sInf fun C (hC : IsSmoothPoincareBound μ C) => ?_
  by_contra! hlt
  obtain ⟨b, _, hCb, hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hp : 0 < b := ENNReal.ofReal_pos.mp (bot_le.trans_lt hCb)
  have hi := Reverse.inverseCheeger_le (Reverse.prior_of_isotropic hμ) hp (hC.mono hCb.le)
  refine hb.not_ge ((mul_le_mul le_rfl (pow_le_pow_left₀ bot_le hi 2) bot_le bot_le).trans ?_)
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 3 * Real.sqrt b),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 9), mul_pow, Real.sq_sqrt hp.le,
    show 1 / 9 * (3 ^ 2 * b) = b by ring]

end MathlibExt.Probability.KLS
