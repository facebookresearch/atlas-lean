/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Perfect three-XOR completeness preserves odd parities.** A test on a sign-valued oracle
chooses three query strings and a target sign for each seed of a finite seed space, then asks
whether the product of the three answers is the target. If each coordinate projection passes
on every seed, every product of an odd number of distinct coordinate signs also
passes on every seed, even if query positions coincide. For every real number $\rho$, each
such product of $k$ coordinate signs has $\rho$-stable influence $\rho^{k-1}$ on each of its
$k$ coordinates and $0$ on every other coordinate; here the $\rho$-stable influence of a
coordinate $i$ on a function $f$ is the sum of $\rho^{|T|-1} \hat f(T)^2$ over the sets $T$
of coordinates containing $i$, where $\hat f(T)$ is the Fourier coefficient of $f$ at $T$
and $0^0 = 1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §7.4, Theorem 7.42 and its completeness discussion, pp. 192–195; §7.5,
Exercise 7.7, p. 196. These passages state that the BLR test accepts dictators and large parity
functions with probability 1, and pose that no $(\alpha, 1)$-Dictator-vs.-No-Notables test with
$\alpha < 1$ uses Max-E3-Lin predicates, with the hint to consider large odd parities; the
statement above for every such test, and its stable-influence values for every real $\rho$, is
derived here. -/
theorem perfect_xor_test_obstruction {n : ℕ} {R : Type*} [Fintype R]
    (x y z : R → BoolCube n) (v : R → Bool) (ρ : ℝ) :
    let pass := fun f : BoolCube n → ℝ =>
      (univ.filter fun r => f (x r)*f (y r)*f (z r) = cubeVal (v r)).card = Fintype.card R
    (∀ i : Fin n, pass (fun u => cubeVal (u i))) → ∀ S : Finset (Fin n), Odd S.card →
      pass (cubeChi n S) ∧ ∀ i, (∑ T : Finset (Fin n) with i ∈ T,
        ρ ^ (T.card - 1) * boolFourierCoeff n (cubeChi n S) T ^ 2) =
        if i ∈ S then ρ ^ (S.card - 1) else 0 := by
  classical
  intro pass dict S odd
  have yes (i r) : cubeVal (x r i)*cubeVal (y r i)*cubeVal (z r i) = cubeVal (v r) := by
    have h := dict i
    change (univ.filter _).card = _ at h
    have full := eq_univ_of_card _ h
    have mem := full ▸ (mem_univ r : r ∈ univ)
    exact (mem_filter.mp mem).2
  constructor
  · have sat r : cubeChi n S (x r)*cubeChi n S (y r)*cubeChi n S (z r) = cubeVal (v r) := by
      simp only [cubeChi, ← prod_mul_distrib,yes,prod_const]
      cases b : v r <;> simp [odd.neg_one_pow]
    dsimp [pass]; simp [sat]
  · intro i; simp only [boolFourierCoeff_cubeChi]; by_cases hi : i ∈ S <;> simp [hi,eq_comm]

end BooleanCube
