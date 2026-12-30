/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ElementaryModes
public import Mathlib.Analysis.Calculus.Deriv.Basic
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

/-- **Balance equation of optimal density-constrained growth.** The claims attributed to
Dourado and Lercher, with the slack and differentiability cases of the ATLAS article, are as
follows. The active matrix $A$ is square and invertible, with protein in row zero;
the independent concentrations are $x=(P,a)$ with $P=x_0$ and $a=(x_1,\dots,x_m)$, and the
kinetic functions $k_j(a)$ are nonzero whenever $a>0$. Balanced growth states at $x$ are the
active states of the growth equation above with composition $x$ and rates $k(a)$, and
$\mu(x)=P/\sum_j (A^{-1}x)_j/k_j(a)$ is the growth equation's quotient. Put
$\eta_i=\mu^{-1}\,\partial\mu/\partial x_i$,
$q_{ij}=\mu\,(A^{-1})_{ji}/(P\,k_j)$,
$u_{\alpha j}=\big(\mu\,(A^{-1}x)_j/(P\,k_j)\big)\,k_j^{-1}\,\partial k_j/\partial a_\alpha$, and
$\phi_j=\mu_0\,(A^{-1}x)_j/(P\,k_j(a))$ at a fixed growth rate $\mu_0$. A state is feasible at
density $\rho$ when $x>0$ and $P+\sum_\alpha a_\alpha\le\rho$; $\mu^*(\rho)$ is the supremum of
the feasible growth rates and $\eta_\rho=\mu^{*-1}\,d\mu^*/d\rho$. An optimal state at $\rho$ is
a feasible balanced state whose growth rate bounds every feasible growth rate. Partial
derivatives are derivatives along coordinate lines. The claims on the $\eta_i$ (item 1, the
claims on the $\eta_i$ in item 2, and item 3) assume that every $k_j$ has partial
derivatives in every $a_\alpha$ at the state's $a$; the other claims of item 2 do not.

1. At a balanced state with $x>0$: $\eta_P=1/P-\sum_j q_{Pj}$,
   $\eta_\alpha=\sum_j(u_{\alpha j}-q_{\alpha j})$, and $\eta_i=-\sum_j\partial\phi_j/\partial x_i$
   with $\mu_0=\mu(x)$ held fixed.
2. Every optimal state at $\rho$ is an elementary state of the growth equation. If it has
   $P+\sum_\alpha a_\alpha<\rho$, then $\mu^*$ is constant on some interval
   $(\rho-\varepsilon,\rho]$, and $\eta_\rho=0$ when $\mu^*$ is differentiable at $\rho$.
   With the partial derivatives of the $k_j$ at its $a$: if some $\eta_i\ne0$, then
   $P+\sum_\alpha a_\alpha=\rho$, and if $P+\sum_\alpha a_\alpha<\rho$, then every $\eta_i=0$.
3. If $\mu^*$ is differentiable at $\rho$, every optimal state at $\rho$ has $\eta_i=\eta_\rho$
   for all $i$.
4. With dependent reactants $c=Dx$, kinetic functions $K_j(a,c)$ nonzero whenever $a>0$ and
   $c>0$, density $P+\sum_\alpha a_\alpha+\sum_\gamma c_\gamma$, feasibility also requiring
   $c>0$, and $\eta_i$ the total marginal net benefit of the growth quotient with rates
   $K(a,Dx)$: if
   $\mu^*$ is differentiable at $\rho$ and every $K_j(a,Dx)$ is differentiable along every
   coordinate line of $x$ at an optimal state, then
   $\eta_i=(1+\sum_\gamma D_{\gamma i})\,\eta_\rho$.

Derivatives that do not exist, division by zero and the supremum of an empty or unbounded set
are zero. The source asserts that the density constraint is active at every optimum and states
the balance equation without a differentiability hypothesis on $\mu^*$; it does not cover the
slack case.

Source: [H. Dourado and M. J. Lercher, *An analytical theory of balanced cellular growth*
(Results, Eqs. (7)–(10); Methods, Definitions 4–5, Theorems 8–10 and
Eq. (42))][dourado2020balanced]. -/
public theorem_wanted balanceEquationOfOptimalDensityConstrainedGrowth
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hA : A.det ≠ 0)
    (k : (Fin m → ℝ) → Fin (m + 1) → ℝ) (hk : ∀ a, (∀ α, 0 < a α) → ∀ j, k a j ≠ 0) :
    let rate : (Fin (m + 1) → ℝ) → ℝ := fun x =>
      x 0 / ∑ j, (A⁻¹ *ᵥ x) j / k (Fin.tail x) j
    let η : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun x i =>
      (rate x)⁻¹ * deriv (fun t => rate (Function.update x i t)) (x i)
    let q : (Fin (m + 1) → ℝ) → Fin (m + 1) → Fin (m + 1) → ℝ := fun x i j =>
      rate x * A⁻¹ j i / (x 0 * k (Fin.tail x) j)
    let u : (Fin (m + 1) → ℝ) → Fin m → Fin (m + 1) → ℝ := fun x α j =>
      rate x * (A⁻¹ *ᵥ x) j / (x 0 * k (Fin.tail x) j) * (k (Fin.tail x) j)⁻¹ *
        deriv (fun t => k (Function.update (Fin.tail x) α t) j) (Fin.tail x α)
    let φ : ℝ → (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun μ₀ x j =>
      μ₀ * (A⁻¹ *ᵥ x) j / (x 0 * k (Fin.tail x) j)
    let HasPartials : (Fin m → ℝ) → Prop := fun a =>
      ∀ α j, DifferentiableAt ℝ (fun t => k (Function.update a α t) j) (a α)
    let rates : ℝ → Set ℝ := fun ρ => {μ | ∃ x p v, (∀ i, 0 < x i) ∧ ∑ i, x i ≤ ρ ∧
      IsActiveState A x (k (Fin.tail x)) μ p v}
    let μstar : ℝ → ℝ := fun ρ => sSup (rates ρ)
    let ηρ : ℝ → ℝ := fun ρ => (μstar ρ)⁻¹ * deriv μstar ρ
    let IsOptimal : ℝ → (Fin (m + 1) → ℝ) → ℝ → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →
        Prop := fun ρ x μ p v =>
      (∀ i, 0 < x i) ∧ ∑ i, x i ≤ ρ ∧ IsActiveState A x (k (Fin.tail x)) μ p v ∧
        ∀ μ' ∈ rates ρ, μ' ≤ μ
    (∀ x, (∀ i, 0 < x i) → (∃ μ p v, IsActiveState A x (k (Fin.tail x)) μ p v) →
      HasPartials (Fin.tail x) →
      η x 0 = (x 0)⁻¹ - ∑ j, q x 0 j ∧
      (∀ α, η x α.succ = ∑ j, (u x α j - q x α.succ j)) ∧
      ∀ i, η x i = -∑ j, deriv (fun t => φ (rate x) (Function.update x i t) j) (x i)) ∧
    (∀ ρ x μ p v, IsOptimal ρ x μ p v →
      IsElementaryState A x (k (Fin.tail x)) μ v ∧
      (∑ i, x i < ρ →
        (∃ ε > 0, ∀ ρ', ρ - ε < ρ' → ρ' ≤ ρ → μstar ρ' = μstar ρ) ∧
        (DifferentiableAt ℝ μstar ρ → ηρ ρ = 0)) ∧
      (HasPartials (Fin.tail x) →
        ((∃ i, η x i ≠ 0) → ∑ i, x i = ρ) ∧ (∑ i, x i < ρ → ∀ i, η x i = 0))) ∧
    (∀ ρ x μ p v, IsOptimal ρ x μ p v → HasPartials (Fin.tail x) →
      DifferentiableAt ℝ μstar ρ → ∀ i, η x i = ηρ ρ) ∧
    (∀ (r : ℕ) (D : Matrix (Fin r) (Fin (m + 1)) ℝ)
        (K : (Fin m → ℝ) → (Fin r → ℝ) → Fin (m + 1) → ℝ),
        (∀ a c, (∀ α, 0 < a α) → (∀ γ, 0 < c γ) → ∀ j, K a c j ≠ 0) →
      let kD : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun x => K (Fin.tail x) (D *ᵥ x)
      let rateD : (Fin (m + 1) → ℝ) → ℝ := fun x => x 0 / ∑ j, (A⁻¹ *ᵥ x) j / kD x j
      let ηD : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun x i =>
        (rateD x)⁻¹ * deriv (fun t => rateD (Function.update x i t)) (x i)
      let density : (Fin (m + 1) → ℝ) → ℝ := fun x => ∑ i, x i + ∑ γ, (D *ᵥ x) γ
      let ratesD : ℝ → Set ℝ := fun ρ => {μ | ∃ x p v, (∀ i, 0 < x i) ∧
        (∀ γ, 0 < (D *ᵥ x) γ) ∧ density x ≤ ρ ∧ IsActiveState A x (kD x) μ p v}
      let μstarD : ℝ → ℝ := fun ρ => sSup (ratesD ρ)
      ∀ ρ x μ p v, (∀ i, 0 < x i) → (∀ γ, 0 < (D *ᵥ x) γ) → density x ≤ ρ →
        IsActiveState A x (kD x) μ p v → (∀ μ' ∈ ratesD ρ, μ' ≤ μ) →
        (∀ i j, DifferentiableAt ℝ (fun t => kD (Function.update x i t) j) (x i)) →
        DifferentiableAt ℝ μstarD ρ →
        ∀ i, ηD x i = (1 + ∑ γ, D γ i) * ((μstarD ρ)⁻¹ * deriv μstarD ρ))

end WantedExt.Biology.GrowthEquationWanted
