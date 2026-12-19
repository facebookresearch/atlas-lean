/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.TalagrandVariance.Basic
public import CSLibExt.Complexity.BooleanFunctions.TalagrandVariance.CoordinateBound

/-!
# Talagrand's variance inequality on the Boolean cube

There is an absolute constant `C > 0` such that for every `f : {-1, 1}ⁿ → ℝ`,
`Var[f] ≤ C ∑ᵢ ‖Dᵢf‖₂² / (1 + log (‖Dᵢf‖₂ / ‖Dᵢf‖₁))`; the proof gives `C = 5`.

## Proof

Write `Var[f] = ∑ᵢ ∑_{S ≠ ∅} (Lᵢf)^(S)² / |S|`
(`Cslib.TalagrandVariance.boolVariance_eq_sum_coord`), where `Lᵢf(x) = (f x - f x^{⊕i}) / 2` is
the coordinate Laplacian, with `(Lᵢf)^(S) = f̂(S)` for `S ∋ i` and `0` otherwise, and whose norms
are those of `Dᵢf`. Bound each inner sum with `Cslib.TalagrandVariance.sum_sq_div_card_le`, which
combines Parseval, the Bonami–Beckner inequality in its noise-stability form at `ρ = 1/2` and the
interpolation `‖g‖_{3/2}² ≤ ‖g‖₁^{2/3} ‖g‖₂^{4/3}`.

## Main results

* `Cslib.TalagrandVarianceWanted.talagrand_variance_inequality`: Talagrand's inequality.

## References

* M. Talagrand, *On Russo's approximate zero-one law*, Ann. Probab. 22 (1994), 1576–1587.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014.
-/

@[expose] public section

namespace Cslib.TalagrandVarianceWanted

open BooleanCube StatMech.Probability Cslib.TalagrandVariance
open scoped BigOperators

/-- **Talagrand's variance inequality on the Boolean cube.** There is an absolute
constant `C > 0` such that for every `n` and every `f : {-1, 1}ⁿ → ℝ`, the
variance of `f` under the uniform measure satisfies
`Var[f] ≤ C * ∑ i, ‖Dᵢf‖₂² / (1 + ln (‖Dᵢf‖₂ / ‖Dᵢf‖₁))`, where `Dᵢf` is the
discrete derivative in coordinate `i` and the norms are uniform-measure `L^p`
norms. A coordinate with identically zero derivative contributes zero.

Sources: M. Talagrand, "On Russo's approximate zero-one law", *The Annals of
Probability* 22(3):1576–1587, 1994, Theorem 1.5,
https://doi.org/10.1214/aop/1176988612; R. O'Donnell, *Analysis of Boolean
Functions*, Cambridge University Press, 2014,
https://doi.org/10.1017/CBO9781139814782. -/
public theorem talagrand_variance_inequality :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : BoolCube n → ℝ),
      boolVariance f ≤ C * ∑ i,
        (bnt_qnorm 2 (discreteDeriv f i)) ^ 2 /
          (1 + Real.log ((bnt_qnorm 2 (discreteDeriv f i)) /
            (bnt_qnorm 1 (discreteDeriv f i)))) := by
  refine ⟨5, by norm_num, fun n f => ?_⟩
  rw [boolVariance_eq_sum_coord, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [bnt_qnorm_discreteDeriv]
  exact sum_sq_div_card_le _

end Cslib.TalagrandVarianceWanted
