/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.NumberTheory.FunctionField.SelbergDelangePow

/-!
# Selberg–Delange theorem for function fields

Derives `MetaMathlibExt.selbergDelange_functionField` (Arévalo Gómez and Lalín, INTEGERS 25
(2025), Article A9, Theorem 10) as the `h = 1`, `ξ = 1` specialization of
`MetaMathlibExt.selbergDelange_functionField_pow` (Theorem 11).
-/

namespace MetaMathlibExt

/-- **Selberg–Delange theorem for function fields.** Let $q > 1$ and $A > 0$ be real numbers,
and let $B_z(n)$ and $C_z(n)$ be complex numbers, for $z \in \mathbb{C}$ and integers $n \ge 0$,
such that for all $z$ and $n$
$$C_z(n) = \sum_{a=0}^{n} B_z(a)\, q^{n-a} \frac{(z)_{n-a}}{(n-a)!},$$
where $(z)_m = z(z+1)\cdots(z+m-1)$ is the rising factorial. Suppose there is a constant $M$
such that for every complex $z$ with $|z| \le A$ the series
$\sum_{n \ge 0} |B_z(n)| (n+1)^{2A+2} q^{-n}$ converges and its sum is at most $M$. Then there
is a constant $K$ such that for every complex $z$ with $|z| \le A$ and every integer $n \ge 1$,
$$\left| C_z(n) - \frac{q^n n^{z-1}}{\Gamma(z)} \sum_{a \ge 0} \frac{B_z(a)}{q^a} \right|
\le K q^n n^{\operatorname{Re} z - 2}.$$

In terms of the generating functions $B(u, z) = \sum_{n \ge 0} B_z(n) u^n$ and
$C(u, z) = \sum_{n \ge 0} C_z(n) u^n$, and with $Z_q(u) = (1 - qu)^{-1}$, the hypothesis on
$C_z(n)$ says $C(u, z) = B(u, z) Z_q(u)^z$, and the main term is
$q^n n^{z-1} B(1/q, z)/\Gamma(z)$. The paper's $q$ is the size of the field. The weight
$(n+1)^{2A+2}$ replaces the paper's $n^{2A+2}$: equivalent for $n \ge 1$, it also bounds
$B_z(0)$ uniformly, without which the conclusion fails (unbounded $B_z(0)$ along $z \to 2$
with $A = 2$).

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 10 (`integers-2025-A9-thm-10`). -/
public theorem selbergDelange_functionField
    (q : ℝ) (hq : 1 < q) (A : ℝ) (hA : 0 < A) (B Cz : ℂ → ℕ → ℂ)
    (hC : ∀ z n, Cz z n = ∑ a ∈ Finset.range (n + 1),
      B z a * (q : ℂ) ^ (n - a) * (ascPochhammer ℂ (n - a)).eval z / ((n - a).factorial : ℂ))
    (hB : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ A →
      Summable (fun n : ℕ => ‖B z n‖ * ((n : ℝ) + 1) ^ (2 * A + 2) / q ^ n) ∧
        ∑' n : ℕ, ‖B z n‖ * ((n : ℝ) + 1) ^ (2 * A + 2) / q ^ n ≤ M) :
    ∃ K : ℝ, ∀ z : ℂ, ‖z‖ ≤ A → ∀ n : ℕ, 1 ≤ n →
      ‖Cz z n - (q : ℂ) ^ n * (n : ℂ) ^ (z - 1) / Complex.Gamma z *
          ∑' a : ℕ, B z a / (q : ℂ) ^ a‖ ≤ K * q ^ n * (n : ℝ) ^ (z.re - 2) := by
  have hC1 : ∀ z n, Cz z n = ∑ a ∈ (Finset.range (n + 1)).filter (fun a => 1 ∣ n - a),
      B z a * (q : ℂ) ^ ((n - a) / 1) * (ascPochhammer ℂ ((n - a) / 1)).eval z /
        (((n - a) / 1).factorial : ℂ) := by
    intro z n
    simpa [Nat.one_dvd, Finset.filter_true, Nat.div_one] using hC z n
  have hB1 : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ A →
      Summable (fun n : ℕ =>
        ‖B z n‖ * ((n : ℝ) + 1) ^ (2 * A + 2) / q ^ ((n : ℝ) / (1 : ℕ))) ∧
      ∑' n : ℕ, ‖B z n‖ * ((n : ℝ) + 1) ^ (2 * A + 2) /
        q ^ ((n : ℝ) / (1 : ℕ)) ≤ M := by
    simpa [Nat.cast_one, div_one, Real.rpow_natCast] using hB
  obtain ⟨K, hK⟩ := selbergDelange_functionField_pow q hq 1 le_rfl 1
    IsPrimitiveRoot.one A hA B Cz hC1 hB1
  refine ⟨K, fun z hz n hn => ?_⟩
  have hspec := hK z hz n hn
  have hqpow : (q ^ ((n : ℝ) / (1 : ℕ)) : ℝ) = q ^ n := by
    rw [Nat.cast_one, div_one, Real.rpow_natCast]
  have hq1 : (q ^ ((1 : ℝ) / (1 : ℕ)) : ℝ) = q := by
    rw [Nat.cast_one, div_one, Real.rpow_one]
  simpa [hqpow, hq1, Finset.range_one, div_eq_mul_inv, inv_pow] using hspec

end MetaMathlibExt
