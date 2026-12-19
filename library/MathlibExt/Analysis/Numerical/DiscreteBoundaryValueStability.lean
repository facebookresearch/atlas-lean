/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Consistency and stability for discrete boundary-value problems

The error in the represented solution is the inverse of the discrete operator applied to the
consistency residual. A uniform bound on the inverse norms transfers convergence to zero and
any asymptotic order of the residual to the solution error. The family may have different
normed spaces at different mesh parameters.

## References

* D. N. Arnold, *Numerical Analysis of Differential Equations*, University of Minnesota,
  MATH 8445–8446 lecture notes (2017–2018), Chapter 2, §3, Theorem 2.7.
  <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
-/

public section

namespace MathlibExt.Analysis.Numerical

open Filter Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Discrete error as inverse residual.** For representative `u` and right-hand side `f`,
subtracting the discrete solution `L.symm f` gives the inverse applied to `L u - f`. -/
theorem discrete_error_eq_inverse_residual (L : E ≃L[ℝ] F) (u : E) (f : F) :
    u - L.symm f = L.symm (L u - f) := by
  rw [map_sub, L.symm_apply_apply]

/-- **Discrete stability estimate.** The norm of the solution error is bounded by the
inverse operator norm times the norm of the consistency residual.

Sources: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Ch. 2, §3, p. 13)][arnold2018numerical], Theorem 2.7, its first statement and its proof, for an
invertible linear operator between normed vector spaces, finite-dimensional in the framework of
p. 12; [B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, lecture 6
(p. 3)][seibold2009lecture6], the bound of the error by the norm of the inverse difference
operator times the norm of the local truncation error, under "Stability". The statement for a
continuous linear equivalence of real normed spaces is derived here. -/
theorem norm_discrete_error_le (L : E ≃L[ℝ] F) (u : E) (f : F) :
    ‖u - L.symm f‖ ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖L u - f‖ := by
  rw [discrete_error_eq_inverse_residual L u f]
  exact (L.symm : F →L[ℝ] E).le_opNorm _

variable {ι : Type*} {X Y : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- **Convergence from consistency and stability.** If the inverse norms are eventually
bounded along `l` and the residual norms tend to zero, the solution error norms tend to
zero as well. The discrete domain and codomain may each depend on the parameter.

Sources: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Ch. 2, §3, pp. 12–13)][arnold2018numerical], Theorem 2.7, its second statement, with the
definitions of a convergent and a consistent family as $h \to 0$ (p. 12) and of a stable family,
whose stability constants are bounded uniformly in $h$ (p. 13); [B. Seibold, *18.336 Numerical
Methods for Partial Differential Equations*, lecture 6 (p. 4)][seibold2009lecture6], the
definitions of stability (a uniform bound for all $h < h_0$), consistency and convergence, and
the proof that consistency and stability give convergence. The statement along an arbitrary
filter, with a bound that holds only eventually, is derived here. -/
theorem consistency_stability_convergence {l : Filter ι}
    (L : ∀ i, X i ≃L[ℝ] Y i) (u : ∀ i, X i) (f : ∀ i, Y i) {C : ℝ}
    (hstable : ∀ᶠ i in l, ‖((L i).symm : Y i →L[ℝ] X i)‖ ≤ C)
    (hconsistent : Tendsto (fun i ↦ ‖L i (u i) - f i‖) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖u i - (L i).symm (f i)‖) l (𝓝 0) := by
  have hbound : ∀ᶠ i in l, ‖u i - (L i).symm (f i)‖ ≤ C * ‖L i (u i) - f i‖ := by
    filter_upwards [hstable] with i hi
    exact (norm_discrete_error_le (L i) (u i) (f i)).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hconst : Tendsto (fun _ : ι ↦ C) l (𝓝 C) := tendsto_const_nhds
  have hzero : Tendsto (fun i ↦ C * ‖L i (u i) - f i‖) l (𝓝 0) := by
    simpa only [mul_zero] using hconst.mul hconsistent
  exact tendsto_const_nhds.squeeze' hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

/-- **Error order under uniform inverse stability.** An eventual uniform inverse bound
transfers a big-O bound on the consistency residual norm to the solution error norm.
For example, a residual of order `O(h^p)` yields a solution error of the same order.

Sources: [B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, lecture 6
(p. 4)][seibold2009lecture6], the statement that a local truncation error of order $h^P$ and
stability give a global error of order $h^P$; [D. N. Arnold, *Lecture notes on Numerical
Analysis of Partial Differential Equations* (Ch. 2, §3, pp. 12–13)][arnold2018numerical], the
consistency error and the stability constant. The statement along an arbitrary filter, for an
arbitrary rate and with a bound that holds only eventually, is derived here. -/
theorem discrete_error_isBigO_of_consistency {l : Filter ι}
    (L : ∀ i, X i ≃L[ℝ] Y i) (u : ∀ i, X i) (f : ∀ i, Y i) {C : ℝ}
    (hC : 0 ≤ C) (hstable : ∀ᶠ i in l, ‖((L i).symm : Y i →L[ℝ] X i)‖ ≤ C)
    {rate : ι → ℝ} (hconsistent : (fun i ↦ ‖L i (u i) - f i‖) =O[l] rate) :
    (fun i ↦ ‖u i - (L i).symm (f i)‖) =O[l] rate := by
  rcases isBigO_iff.mp hconsistent with ⟨K, hK⟩
  refine isBigO_iff.mpr ⟨C * K, ?_⟩
  filter_upwards [hstable, hK] with i hLi hKi
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hKi ⊢
  calc
    ‖u i - (L i).symm (f i)‖ ≤ ‖((L i).symm : Y i →L[ℝ] X i)‖ * ‖L i (u i) - f i‖ :=
      norm_discrete_error_le (L i) (u i) (f i)
    _ ≤ C * ‖L i (u i) - f i‖ := mul_le_mul_of_nonneg_right hLi (norm_nonneg _)
    _ ≤ C * (K * ‖rate i‖) := mul_le_mul_of_nonneg_left hKi hC
    _ = (C * K) * ‖rate i‖ := (mul_assoc _ _ _).symm

end MathlibExt.Analysis.Numerical
