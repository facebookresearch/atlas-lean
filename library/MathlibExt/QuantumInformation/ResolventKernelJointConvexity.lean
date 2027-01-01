/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.QuantumInformation.ResolventKernel
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

/-! # Joint convexity of the resolvent kernel -/

open Matrix
open scoped ComplexOrder

namespace JointResolvent

/-- **Joint convexity of the resolvent kernel.** For $t > 0$, take a finite family of pairs
of positive semidefinite complex matrices of the same finite size and nonnegative real
weights $w_j$. The resolvent kernel of the two weighted sums is at most the weighted sum of
the individual kernels:

$$
R_t\Big(\sum_j w_j\rho_j,\sum_j w_j\sigma_j\Big) \le \sum_j w_j R_t(\rho_j,\sigma_j).
$$

Here $R_t(\rho,\sigma)$ is the supremum over all complex matrices $X$ of the same shape of

$$
2\operatorname{Re}\operatorname{Tr}(X^*\rho)-\operatorname{Re}\operatorname{Tr}(X^*\sigma X)
-t\operatorname{Re}\operatorname{Tr}(X^*X\rho).
$$

The matrices may be singular. The weights need not sum to one and may all vanish.
The family may be empty.

Source: [M. B. Ruskai, *Another short and elementary proof of strong subadditivity of
quantum entropy* (Reports on Mathematical Physics
60(1):1-12, 2007)][ruskai2007strong] (not read; unverified). -/
public lemma weighted {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (ρ σ : J → Matrix ι ι ℂ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hρ : ∀ j, (ρ j).PosSemidef) (hσ : ∀ j, (σ j).PosSemidef) (t : ℝ) (ht : 0 < t) :
    resolventKernel (∑ j, w j • ρ j) (∑ j, w j • σ j) t ≤
      ∑ j, w j * resolventKernel (ρ j) (σ j) t := by
  have objective (X : Matrix ι ι ℂ) :
      resolventObjective (∑ j, w j • ρ j) (∑ j, w j • σ j) X t =
        ∑ j, w j * resolventObjective (ρ j) (σ j) X t := by
    simp only [resolventObjective, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      trace_sum, trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hp := posSemidef_sum Finset.univ fun j _ => (hρ j).smul (hw j)
  have hq := posSemidef_sum Finset.univ fun j _ => (hσ j).smul (hw j)
  obtain ⟨X, hX⟩ := (resolventKernel_variational _ _ t hp hq ht).1.1
  change resolventObjective (∑ j, w j • ρ j) (∑ j, w j • σ j) X t = _ at hX
  rw [← hX, objective]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    ((resolventKernel_variational (ρ j) (σ j) t (hρ j) (hσ j) ht).1.2 ⟨X, rfl⟩) (hw j)

end JointResolvent
