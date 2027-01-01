/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Lyapunov product for a simplex state

Both arguments are vectors of strategy frequencies. The reference frequencies determine
which factors occur and their exponents. The product is dimensionless and is not divided by
its value at the reference state.

## Main declarations

* `Domains.Biology.Dynamics.SimplexProduct.value` uses the coordinate simplex of
  `WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.simplex`.
* `Domains.Biology.Dynamics.SimplexProduct.value_weights` identifies the product for bundled
  simplex points with a product over the support of the reference weights.
* `Domains.Biology.Dynamics.SimplexProduct.rules` gives the boundary rules and the zero set.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.SimplexProduct

open Convexity Finset
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex)

variable {n : ℕ}

/-- For a positive number $n$ of strategies, the reference state $p$ and the state $x$ have
nonnegative real coordinates summing to one. The unnormalized Lyapunov product is
$P_p(x)=\prod_{i:p_i>0} x_i^{p_i}$. A zero reference weight omits the factor, whereas a zero
coordinate of $x$ at a positive reference weight contributes zero. Neither state needs full
support. The argument `_hn` records $n\ge1$ but does not enter the finite product.

Source: J. Hofbauer, P. Schuster and K. Sigmund, A note on evolutionary stable strategies and
game dynamics, J. Theor. Biol. 81 (1979), 609–612, p. 610, paragraph after D3.
<https://doi.org/10.1016/0022-5193(79)90058-4> (not read; unverified). -/
def value (_hn : 1 ≤ n) (p x : simplex (Fin n)) : ℝ :=
  ∏ i with 0 < p.val i, x.val i ^ p.val i

/-- For two points of `Convexity.StdSimplex` on a positive number of strategies, `value` on
their coordinates equals the product over the support of the reference weights. The coordinate
sum uses `StdSimplex.total_of_fintype`, and membership uses `Finsupp.mem_support_iff`. -/
lemma value_weights (hn : 1 ≤ n) (p x : StdSimplex ℝ (Fin n)) :
    value hn ⟨p.weights, p.nonneg, p.total_of_fintype⟩ ⟨x.weights, x.nonneg, x.total_of_fintype⟩ =
      ∏ i ∈ p.weights.support, x.weights i ^ p.weights i := by
  have hs : univ.filter (fun i => 0 < p.weights i) = p.weights.support := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finsupp.mem_support_iff]
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (p.nonneg i) h.symm⟩
  exact prod_congr hs fun _ _ => rfl

/-- For a positive number of strategies and any two simplex states, the support of `p` consists
exactly of its positive coordinates. The product uses a factor of one off that support. A zero
reference weight omits the index, and a zero coordinate of `x` with positive weight gives a zero
factor. These are the only zeros of the product. The identities use `Finset.mem_filter`,
`Finset.prod_filter`, `Real.zero_rpow`, `Finset.prod_eq_zero_iff` and `Real.rpow_eq_zero`. -/
lemma rules (hn : 1 ≤ n) (p x : simplex (Fin n)) :
    let S := univ.filter fun i => 0 < p.val i
    (∀ i, i ∈ S ↔ 0 < p.val i) ∧
    value hn p x = (∏ i, if 0 < p.val i then x.val i ^ p.val i else 1) ∧
    (∀ i, p.val i = 0 → i ∉ S) ∧
    (∀ i, 0 < p.val i → x.val i = 0 → x.val i ^ p.val i = 0) ∧
    (value hn p x = 0 ↔ ∃ i, 0 < p.val i ∧ x.val i = 0) := by
  intro S
  have mem (i) : i ∈ S ↔ 0 < p.val i := by simp [S]
  refine ⟨mem, prod_filter _ _, fun i h => by simp [mem, h], ?_, ?_⟩
  · intro i hp hx
    rw [hx, Real.zero_rpow hp.ne']
  · rw [value, prod_eq_zero_iff]
    constructor
    · rintro ⟨i, hi, h⟩
      have hp := (mem i).mp hi
      exact ⟨i, hp, (Real.rpow_eq_zero (x.property.1 i) hp.ne').mp h⟩
    · rintro ⟨i, hp, hx⟩
      exact ⟨i, (mem i).mpr hp, (Real.rpow_eq_zero (x.property.1 i) hp.ne').mpr hx⟩

end Domains.Biology.Dynamics.SimplexProduct
