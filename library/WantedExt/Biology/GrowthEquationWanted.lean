/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ElementaryModes
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Growth equation of a balanced growth state -/

namespace WantedExt.Biology.GrowthEquationWanted

open Matrix
open WantedExt.Biology.ElementaryModesWanted

variable {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℝ) (y : Fin (m + 1) → ℝ) (k : Fin n → ℝ)

private def IsActiveState (μ : ℝ) (p v : Fin n → ℝ) : Prop :=
  0 ≤ μ ∧ A *ᵥ v = μ • y ∧ y 0 = ∑ j, p j ∧ (∀ j, 0 < p j) ∧ v = p * k

-- The first coordinate of the frozen flux problem is growth. The others are the
-- protein amounts, with zero entries for reactions outside the mode's support.
private def IsElementaryState (μ : ℝ) (v : Fin n → ℝ) : Prop :=
  let N := Matrix.of fun i => vecCons (-y i) (fun j => A i j * k j)
  y 0 = ∑ j, v j / k j ∧ IsElementaryMode (fluxCone N Set.univ) (vecCons μ (v / k))

private def IsDecomposition (μ : ℝ) (v : Fin n → ℝ) {r : ℕ}
    (w g : Fin r → ℝ) (V : Fin r → Fin n → ℝ) : Prop :=
  (∀ l, 0 < w l ∧ IsElementaryState A y k (g l) (V l)) ∧ (∑ l, w l) = 1 ∧
    v = ∑ l, w l • V l ∧ μ = ∑ l, w l * g l

/-- **Growth equation of a balanced growth state.** The claims attributed to Dourado and
Lercher, with the rank restriction and zero-growth cases of the ATLAS article, are as follows.
Fix a positive composition $y=(P,a)$, with protein in row zero, and nonzero rates $k_j(a)$
evaluated at this composition. The $n>0$ active columns of $A$ have negative entries summing
to $-1$ and positive entries summing to $1$ except for exchanges. This mass convention is
part of the model, not needed for the linear identities. An active balanced state has
$\mu\ge 0$, $Av=\mu y$, $P=\sum_j p_j$, $p_j>0$ and $v_j=p_j k_j(a)$. An elementary state
is normalised by the same protein sum and has minimal nonzero support in the nonnegative
flux cone of $[-y\mid A\,\mathrm{diag}(k)]$ in coordinates $(\mu,p)$; inactive entries are zero.

* For $Au=t y$, $t\ge 0$, exactly one positive multiple of $u$ is an active balanced state
  if all $k_j u_j>0$, and none is if any product is nonpositive.
* Every active balanced state is a finite positive weighted average of elementary states
  at the same composition, with weights summing to one and the same average for growth rates.
* An elementary state active on all columns with $\mu>0$ has $\mathrm{rank}(A)=n$.
* At full column rank there is a nonsingular selection $B$ of $n$ rows. For every such
  selection and corresponding concentrations $x$, put $z=B^{-1}x$. Every active balanced
  state satisfies $v=\mu z$, $p_j=\mu z_j/k_j$ and $\mu=P/(\sum_j z_j/k_j)$. For square
  $A$ (all rows), such a state exists exactly when this quotient and all the resulting
  $p_j$ are positive. Division by zero gives zero.

The article's caveat is included: two opposite conversions at equal flux can form a
rank-deficient elementary state at zero growth. With a further exchange, a growing state
can require a zero-growth term in every decomposition.

Source: [H. Dourado and M. J. Lercher, *An analytical theory of balanced cellular growth*
(Results, Eqs. (1)–(6); Methods, Definitions 1–3 and
Theorems 1–7)][dourado2020balanced] (not read; unverified). -/
public theorem_wanted growthEquationOfBalancedGrowthState
    (exchange : Set (Fin n)) (hn : 0 < n) (hy : ∀ i, 0 < y i) (hk : ∀ j, k j ≠ 0)
    (_hMass : ∀ j ∉ exchange, (∑ i, min (A i j) 0) = -1 ∧ (∑ i, max (A i j) 0) = 1) :
    (∀ (u : Fin n → ℝ) (t : ℝ), 0 ≤ t → A *ᵥ u = t • y →
      let onRay := fun c : ℝ => 0 < c ∧ ∃ μ p, IsActiveState A y k μ p (c • u)
      ((∀ j, 0 < k j * u j) → ∃! c, onRay c) ∧
      ((∃ j, k j * u j ≤ 0) → ¬ ∃ c, onRay c)) ∧
    (∀ μ p v, IsActiveState A y k μ p v →
      ∃ (r : ℕ) (w g : Fin r → ℝ) (V : Fin r → Fin n → ℝ), IsDecomposition A y k μ v w g V) ∧
    (∀ μ v, IsElementaryState A y k μ v → (∀ j, v j ≠ 0) → 0 < μ → A.rank = n) ∧
    (A.rank = n →
      (∃ rows : Fin n ↪ Fin (m + 1), (A.submatrix rows id).det ≠ 0) ∧
      ∀ rows : Fin n ↪ Fin (m + 1),
        let B := A.submatrix rows id
        B.det ≠ 0 →
        let z := B⁻¹ *ᵥ (y ∘ rows)
        let rate := y 0 / (∑ j, z j / k j)
        (∀ μ p v, IsActiveState A y k μ p v →
          v = μ • z ∧ (∀ j, p j = μ * z j / k j) ∧ μ = rate) ∧
        (n = m + 1 → ((∃ μ p v, IsActiveState A y k μ p v) ↔
          0 < rate ∧ ∀ j, 0 < rate * z j / k j))) ∧
    (let C : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; -1, 1; 1, -1]
     IsElementaryState C 1 1 0 (fun _ => 1 / 2) ∧ C.rank < 2 ∧
     ∃ (b x h p v : Fin 3 → ℝ) (μ : ℝ),
       let D := Matrix.of fun i => vecCons (b i) (C i)
       (∀ i, 0 < x i) ∧ (∀ j, h j ≠ 0) ∧ IsActiveState D x h μ p v ∧ 0 < μ ∧ v 1 = v 2 ∧
       ∀ (r : ℕ) (w g : Fin r → ℝ) (V : Fin r → Fin 3 → ℝ),
         IsDecomposition D x h μ v w g V → ∃ l, g l = 0)

end WantedExt.Biology.GrowthEquationWanted
