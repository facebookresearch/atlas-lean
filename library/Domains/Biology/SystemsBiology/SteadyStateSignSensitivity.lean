/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Structural sign test for steady-state sensitivities of chemical reaction networks

Consider a chemical reaction network with $n_s$ species and $n_r$ reactions, stoichiometry matrix
$\Gamma \in \mathbb{R}^{n_s \times n_r}$, reactant stoichiometries $\alpha_{jk} \ge 0$ forming
$A = (\alpha_{jk})$, and reaction rates $R$ that are differentiable on the positive orthant with
Jacobian $R'(x)$ and reactant-monotone there. This module proves `structural_sign_test`:

* for a nonnegative row vector $\rho$ and a species $j$, $\rho A_j$ and $\rho\,\partial_j R(x)$
  vanish together and are positive together at every positive state $x$;
* for vectors $v$ of the row space of $\Gamma$ whose positive and negative parts never share a
  reactant species, $\operatorname{sign}(v R'(x)) = \operatorname{sign}(v A^\top)$ at every
  positive state, so the sign vectors $\Sigma_0$, which depend only on the sign vectors of the row
  space of $\Gamma$ and on the sign pattern of $A$ (not on the kinetics or the state), lie in the
  state-dependent set $\Sigma(x)$ for every positive state $x$;
* along a differentiable curve $x(\lambda)$, on an open set of parameters, of positive steady
  states of $\dot x = \Gamma R(x)$ that also satisfy constraints $g(x) = 0$ with $g$ differentiable
  along the curve, the sensitivity $S = dx/d\lambda$ lies in the kernels of $\Gamma R'(x)$ and
  $g'(x)$, and its sign vector is compatible with every sign vector in $\Sigma(x(\lambda))$, in
  $\Sigma_0$, and among the rows of $\operatorname{sign} g'(x(\lambda))$.
-/

public section

open Matrix Set Filter
open scoped NNReal Topology

namespace Domains.Biology.SystemsBiology.SteadyStateSignSensitivity

variable {ns nr : ℕ}

/-- **Reactant-monotone kinetics.** For a chemical reaction network with $n_s$ species and $n_r$
reactions, whose reactant stoichiometry of species $j$ in reaction $k$ is $\alpha_{jk} \ge 0$, with
$A = (\alpha_{jk})$: a map $R : \mathbb{R}^{n_s} \to \mathbb{R}^{n_r}$ of reaction rates together
with a Jacobian $R'(x) \in \mathbb{R}^{n_r \times n_s}$ at each state $x$, such that at every state
$x$ with all coordinates positive, $R$ is differentiable at $x$ with derivative $R'(x)$, and the
reactant-monotonicity axiom holds: $\partial R_k / \partial x_j (x) > 0$ exactly when
$\alpha_{jk} > 0$, and $\partial R_k / \partial x_j (x) = 0$ exactly when $\alpha_{jk} = 0$, where
$\partial R_k / \partial x_j (x)$ is the entry $(k, j)$ of $R'(x)$. The rates $R$ and the
Jacobian $R'$ are constrained only at states with positive coordinates.

The bundling of the rates with their Jacobian is introduced here.

Source: as defined on the repository page [Structural sign test for steady-state sensitivities of
chemical reaction networks](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/systems-biology/chemical-reaction-network-theory/sign-sensitivities-of-reaction-network-steady-states/structural-sign-test-for-steady-state-sensitivities-of-reaction-networks.md),
which credits [E. D. Sontag, *A technique for determining the signs of sensitivities of steady
states in chemical reaction networks* (arXiv:1312.7538)][sontag2013technique] (not read;
unverified). -/
structure ReactantMonotoneKinetics (A : Matrix (Fin ns) (Fin nr) ℝ≥0) where
  /-- The reaction rate vector $R(x) \in \mathbb{R}^{n_r}$ of a network with $n_s$ species and
  $n_r$ reactions at a state $x \in \mathbb{R}^{n_s}$, constrained only at states whose coordinates
  are all positive. -/
  rate : (Fin ns → ℝ) → Fin nr → ℝ
  /-- The Jacobian $R'(x) \in \mathbb{R}^{n_r \times n_s}$ of the reaction rates $R$ of a network
  with $n_s$ species and $n_r$ reactions at a state $x \in \mathbb{R}^{n_s}$, with entry $(k, j)$
  the partial derivative $\partial R_k / \partial x_j (x)$ for reaction $k$ and species $j$,
  constrained only at states whose coordinates are all positive. -/
  jacobian : (Fin ns → ℝ) → Matrix (Fin nr) (Fin ns) ℝ
  /-- For a network with $n_s$ species and $n_r$ reactions, at every state $x \in \mathbb{R}^{n_s}$
  with all coordinates positive, the reaction rates $R : \mathbb{R}^{n_s} \to \mathbb{R}^{n_r}$
  are differentiable at $x$ with derivative the Jacobian $R'(x) \in \mathbb{R}^{n_r \times n_s}$.
  -/
  hasFDerivAt_rate : ∀ x : Fin ns → ℝ, (∀ j, 0 < x j) →
    HasFDerivAt rate (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian x))) x
  /-- At every state $x$ of the species with all coordinates positive, the partial derivative
  $\partial R_k / \partial x_j (x)$ of the rate $R_k$ of reaction $k$ in the concentration $x_j$ of
  species $j$ is positive exactly when the reactant stoichiometry $\alpha_{jk} \ge 0$ of species
  $j$ in reaction $k$ is positive. -/
  jacobian_pos_iff : ∀ x : Fin ns → ℝ, (∀ j, 0 < x j) → ∀ j k, 0 < jacobian x k j ↔ 0 < A j k
  /-- At every state $x$ of the species with all coordinates positive, the partial derivative
  $\partial R_k / \partial x_j (x)$ of the rate $R_k$ of reaction $k$ in the concentration $x_j$ of
  species $j$ vanishes exactly when the reactant stoichiometry $\alpha_{jk} \ge 0$ of species $j$
  in reaction $k$ vanishes. -/
  jacobian_eq_zero_iff : ∀ x : Fin ns → ℝ, (∀ j, 0 < x j) → ∀ j k, jacobian x k j = 0 ↔ A j k = 0

/-- **Sign compatibility.** Two sign vectors $\sigma, \pi \in \{-1, 0, 1\}^n$ are compatible when
$\mathrm{XNOR}(\exists i : \sigma_i \pi_i > 0,\ \exists j : \sigma_j \pi_j < 0)$ holds: either
$\sigma_i \pi_i = 0$ for every index $i$, or there are indices $i$ and $j$ with
$\sigma_i \pi_i > 0$ and $\sigma_j \pi_j < 0$.

Source: as defined on the repository page [Structural sign test for steady-state sensitivities of
chemical reaction networks](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/systems-biology/chemical-reaction-network-theory/sign-sensitivities-of-reaction-network-steady-states/structural-sign-test-for-steady-state-sensitivities-of-reaction-networks.md),
which credits [E. D. Sontag, *A technique for determining the signs of sensitivities of steady
states in chemical reaction networks* (arXiv:1312.7538)][sontag2013technique] (not read;
unverified). -/
def SignCompatible {n : ℕ} (σ π : Fin n → SignType) : Prop :=
  (∃ i, 0 < σ i * π i) ↔ ∃ j, σ j * π j < 0

/-- **State-dependent sign constraints.** For a network with $n_s$ species and $n_r$ reactions,
stoichiometry matrix $\Gamma \in \mathbb{R}^{n_s \times n_r}$, rate Jacobian
$J \in \mathbb{R}^{n_r \times n_s}$ and constraint Jacobian $G \in \mathbb{R}^{m \times n_s}$ of $m$
constraints: the set $\Sigma$ of the sign vectors $\operatorname{sign}(vJ) \in \{-1, 0, 1\}^{n_s}$
of the row vectors $v = \nu\Gamma$, $\nu \in \mathbb{R}^{n_s}$, of the row space of $\Gamma$,
together with the sign vectors $\operatorname{sign}(e_i^\top G)$ of the rows of $G$, signs taken
entrywise. At a state $x$ with rate Jacobian $J = R'(x)$ and constraint Jacobian $G = g'(x)$ this
is the set $\Sigma(x)$. The definition takes the two Jacobians only, and does not require the
kinetics to be reactant-monotone or $G$ to have entries of constant sign.

Source: as defined on the repository page [Structural sign test for steady-state sensitivities of
chemical reaction networks](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/systems-biology/chemical-reaction-network-theory/sign-sensitivities-of-reaction-network-steady-states/structural-sign-test-for-steady-state-sensitivities-of-reaction-networks.md),
which credits [E. D. Sontag, *A technique for determining the signs of sensitivities of steady
states in chemical reaction networks* (arXiv:1312.7538)][sontag2013technique] (not read;
unverified). -/
def stateSigns {m : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ) (J : Matrix (Fin nr) (Fin ns) ℝ)
    (G : Matrix (Fin m) (Fin ns) ℝ) : Set (Fin ns → SignType) :=
  {σ | (∃ ν : Fin ns → ℝ, σ = fun j => SignType.sign ((ν ᵥ* Γ ᵥ* J) j)) ∨
    ∃ i, σ = fun j => SignType.sign (G i j)}

/-- **Admissible vectors of the row space.** For a network with $n_s$ species and $n_r$ reactions,
stoichiometry matrix $\Gamma \in \mathbb{R}^{n_s \times n_r}$ and reactant stoichiometries
$\alpha_{jk} \ge 0$ forming $A = (\alpha_{jk})$: the set $\mathcal{V}_G$ of the row vectors
$v = \nu\Gamma$, $\nu \in \mathbb{R}^{n_s}$, such that for every species $j$, $v^+ A_j = 0$ or
$v^- A_j = 0$. Here $v^+$ and $v^-$ are the entrywise positive and negative parts of $v$, and
$A_j = (\alpha_{j1}, \dots, \alpha_{jn_r})^\top$ is row $j$ of $A$ written as a column, so that
$v^\pm A_j = \sum_k v^\pm_k \alpha_{jk}$.

Source: as defined on the repository page [Structural sign test for steady-state sensitivities of
chemical reaction networks](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/systems-biology/chemical-reaction-network-theory/sign-sensitivities-of-reaction-network-steady-states/structural-sign-test-for-steady-state-sensitivities-of-reaction-networks.md),
which credits [E. D. Sontag, *A technique for determining the signs of sensitivities of steady
states in chemical reaction networks* (arXiv:1312.7538)][sontag2013technique] (not read;
unverified). -/
def admissibleVectors (Γ : Matrix (Fin ns) (Fin nr) ℝ) (A : Matrix (Fin ns) (Fin nr) ℝ≥0) :
    Set (Fin nr → ℝ) :=
  {v | (∃ ν : Fin ns → ℝ, v = ν ᵥ* Γ) ∧
    ∀ j, ∑ k, max (v k) 0 * A j k = 0 ∨ ∑ k, max (-v k) 0 * A j k = 0}

/-- **Admissible sign vectors of the row space.** For a network with $n_s$ species and $n_r$
reactions, stoichiometry matrix $\Gamma \in \mathbb{R}^{n_s \times n_r}$ and reactant
stoichiometries $\alpha_{jk} \ge 0$ forming $A = (\alpha_{jk})$, let
$\bar\alpha = \operatorname{sign} A^\top \in \{0, 1\}^{n_r \times n_s}$, so that
$\bar\alpha_{kj} = 1$ when $\alpha_{jk} > 0$ and $\bar\alpha_{kj} = 0$ otherwise. The set
$\mathcal{S}_G$ consists of the sign vectors $s = \operatorname{sign} v \in \{-1, 0, 1\}^{n_r}$ of
the row vectors $v = \nu\Gamma$, $\nu \in \mathbb{R}^{n_s}$, of the row space of $\Gamma$, such
that for every species $j$, $s^+ \bar\alpha_j = 0$ or $s^- \bar\alpha_j = 0$. Here $s^+$ and $s^-$
are the entrywise positive and negative parts of $s$, and $\bar\alpha_j$ is column $j$ of
$\bar\alpha$, so that $s^\pm \bar\alpha_j = \sum_k s^\pm_k \bar\alpha_{kj}$.

Source: as defined on the repository page [Structural sign test for steady-state sensitivities of
chemical reaction networks](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/systems-biology/chemical-reaction-network-theory/sign-sensitivities-of-reaction-network-steady-states/structural-sign-test-for-steady-state-sensitivities-of-reaction-networks.md),
which credits [E. D. Sontag, *A technique for determining the signs of sensitivities of steady
states in chemical reaction networks* (arXiv:1312.7538)][sontag2013technique] (not read;
unverified). -/
def admissibleSigns (Γ : Matrix (Fin ns) (Fin nr) ℝ) (A : Matrix (Fin ns) (Fin nr) ℝ≥0) :
    Set (Fin nr → SignType) :=
  {s | (∃ ν : Fin ns → ℝ, s = fun k => SignType.sign ((ν ᵥ* Γ) k)) ∧
    ∀ j, ∑ k, max (s k : ℝ) 0 * (SignType.sign (A j k : ℝ) : ℝ) = 0 ∨
      ∑ k, max (-(s k : ℝ)) 0 * (SignType.sign (A j k : ℝ) : ℝ) = 0}

/-- **Structural sign constraints.** For a network with $n_s$ species and $n_r$ reactions,
stoichiometry matrix $\Gamma \in \mathbb{R}^{n_s \times n_r}$ and reactant stoichiometries
$\alpha_{jk} \ge 0$ forming $A = (\alpha_{jk})$, let
$\bar\alpha = \operatorname{sign} A^\top \in \{0, 1\}^{n_r \times n_s}$, and let $\mathcal{S}_G$ be
the set of sign vectors $s = \operatorname{sign} v$ of the row vectors $v = \nu\Gamma$,
$\nu \in \mathbb{R}^{n_s}$, of the row space of $\Gamma$ such that for every species $j$,
$s^+ \bar\alpha_j = 0$ or $s^- \bar\alpha_j = 0$, where $s^\pm$ are the entrywise positive and
negative parts of $s$ and $\bar\alpha_j$ is column $j$ of $\bar\alpha$. The set
$\Sigma_0 = \{\operatorname{sign}(s\bar\alpha) : s \in \mathcal{S}_G\}$ of sign vectors in
$\{-1, 0, 1\}^{n_s}$, where $(s\bar\alpha)_j = \sum_k s_k \bar\alpha_{kj}$. It depends only on
the sign vectors of the row space of $\Gamma$ and on the sign pattern of $A$ (not on the kinetics or
the state).

Source: as defined on the repository page [Structural sign test for steady-state sensitivities of
chemical reaction networks](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/systems-biology/chemical-reaction-network-theory/sign-sensitivities-of-reaction-network-steady-states/structural-sign-test-for-steady-state-sensitivities-of-reaction-networks.md),
which credits [E. D. Sontag, *A technique for determining the signs of sensitivities of steady
states in chemical reaction networks* (arXiv:1312.7538)][sontag2013technique] (not read;
unverified). -/
def structuralSigns (Γ : Matrix (Fin ns) (Fin nr) ℝ) (A : Matrix (Fin ns) (Fin nr) ℝ≥0) :
    Set (Fin ns → SignType) :=
  {σ | ∃ s ∈ admissibleSigns Γ A,
    σ = fun j => SignType.sign (∑ k, (s k : ℝ) * (SignType.sign (A j k : ℝ) : ℝ))}

theorem signCompatible_iff {n : ℕ} (σ π : Fin n → SignType) :
    SignCompatible σ π ↔ ((∃ i, 0 < σ i * π i) ↔ ∃ j, σ j * π j < 0) := by
  simp only [SignCompatible]

theorem mem_stateSigns {m : ℕ} (Γ : Matrix (Fin ns) (Fin nr) ℝ) (J : Matrix (Fin nr) (Fin ns) ℝ)
    (G : Matrix (Fin m) (Fin ns) ℝ) (σ : Fin ns → SignType) :
    σ ∈ stateSigns Γ J G ↔ (∃ ν : Fin ns → ℝ, σ = fun j => SignType.sign ((ν ᵥ* Γ ᵥ* J) j)) ∨
      ∃ i, σ = fun j => SignType.sign (G i j) := by
  simp only [stateSigns, mem_ofPred_eq]

theorem mem_admissibleVectors (Γ : Matrix (Fin ns) (Fin nr) ℝ) (A : Matrix (Fin ns) (Fin nr) ℝ≥0)
    (v : Fin nr → ℝ) :
    v ∈ admissibleVectors Γ A ↔ (∃ ν : Fin ns → ℝ, v = ν ᵥ* Γ) ∧
      ∀ j, ∑ k, max (v k) 0 * A j k = 0 ∨ ∑ k, max (-v k) 0 * A j k = 0 := by
  simp only [admissibleVectors, mem_ofPred_eq]

theorem mem_admissibleSigns (Γ : Matrix (Fin ns) (Fin nr) ℝ) (A : Matrix (Fin ns) (Fin nr) ℝ≥0)
    (s : Fin nr → SignType) :
    s ∈ admissibleSigns Γ A ↔ (∃ ν : Fin ns → ℝ, s = fun k => SignType.sign ((ν ᵥ* Γ) k)) ∧
      ∀ j, ∑ k, max (s k : ℝ) 0 * (SignType.sign (A j k : ℝ) : ℝ) = 0 ∨
        ∑ k, max (-(s k : ℝ)) 0 * (SignType.sign (A j k : ℝ) : ℝ) = 0 := by
  simp only [admissibleSigns, mem_ofPred_eq]

theorem mem_structuralSigns (Γ : Matrix (Fin ns) (Fin nr) ℝ) (A : Matrix (Fin ns) (Fin nr) ℝ≥0)
    (σ : Fin ns → SignType) :
    σ ∈ structuralSigns Γ A ↔ ∃ s ∈ admissibleSigns Γ A,
      σ = fun j => SignType.sign (∑ k, (s k : ℝ) * (SignType.sign (A j k : ℝ) : ℝ)) := by
  simp only [structuralSigns, mem_ofPred_eq]

/-! ### Signs of sums -/

-- A vector orthogonal to `S` has a sign vector compatible with that of `S`.
private theorem signCompatible_of_dotProduct_eq_zero {n : ℕ} {w S : Fin n → ℝ}
    (h : w ⬝ᵥ S = 0) :
    SignCompatible (fun i => SignType.sign (w i)) (fun i => SignType.sign (S i)) := by
  have hsum : ∑ i, w i * S i = 0 := h
  simp only [SignCompatible, ← sign_mul]
  constructor
  · rintro ⟨i, hi⟩
    rw [SignType.pos_iff, sign_eq_one_iff] at hi
    by_contra hneg
    push Not at hneg
    have : 0 < ∑ j, w j * S j :=
      Finset.sum_pos' (fun j _ => sign_nonneg_iff.mp (hneg j)) ⟨i, Finset.mem_univ _, hi⟩
    linarith
  · rintro ⟨j, hj⟩
    rw [SignType.neg_iff, sign_eq_neg_one_iff] at hj
    by_contra hpos
    push Not at hpos
    have : ∑ i, w i * S i < 0 :=
      Finset.sum_neg' (fun i _ => sign_nonpos_iff.mp (hpos i)) ⟨j, Finset.mem_univ _, hj⟩
    linarith

-- Sums of nonnegative families with the same zero pattern vanish together.
private theorem sum_eq_zero_iff_of_zero_iff {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) (hab : ∀ k, a k = 0 ↔ b k = 0) : ∑ k, a k = 0 ↔ ∑ k, b k = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ha k),
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hb k)]
  exact forall_congr' fun k => imp_congr_right fun _ => hab k

-- Sums of nonnegative families with termwise equal signs have equal signs.
private theorem sign_sum_eq_of_nonneg {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hab : ∀ k, SignType.sign (a k) = SignType.sign (b k)) :
    SignType.sign (∑ k, a k) = SignType.sign (∑ k, b k) := by
  have hb : ∀ k, 0 ≤ b k := fun k => sign_nonneg_iff.mp (hab k ▸ sign_nonneg_iff.mpr (ha k))
  have hz := sum_eq_zero_iff_of_zero_iff ha hb fun k => by
    rw [← sign_eq_zero_iff, hab k, sign_eq_zero_iff]
  rcases (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ha k).eq_or_lt with h0 | h0
  · rw [← h0, hz.mp h0.symm]
  · have h1 : 0 < ∑ k, b k :=
      (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hb k).lt_of_ne
        fun e => h0.ne' (hz.mpr e.symm)
    rw [sign_pos h0, sign_pos h1]

-- Sums of one-signed families with termwise equal signs have equal signs.
private theorem sign_sum_eq {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ k, SignType.sign (a k) = SignType.sign (b k))
    (hone : (∀ k, 0 ≤ a k) ∨ ∀ k, a k ≤ 0) :
    SignType.sign (∑ k, a k) = SignType.sign (∑ k, b k) := by
  rcases hone with h | h
  · exact sign_sum_eq_of_nonneg h hab
  · have := sign_sum_eq_of_nonneg (a := fun k => -a k) (b := fun k => -b k)
      (fun k => neg_nonneg.mpr (h k)) fun k => by simp only [Left.sign_neg, hab k]
    simpa only [Finset.sum_neg_distrib, Left.sign_neg, neg_inj] using this

-- The sign of a sign cast to the reals.
private theorem sign_coe (σ : SignType) : SignType.sign (σ : ℝ) = σ := by
  cases σ <;> simp

/-! ### The kinetics -/

variable {A : Matrix (Fin ns) (Fin nr) ℝ≥0}

private theorem jacobian_nonneg (K : ReactantMonotoneKinetics A) {x : Fin ns → ℝ}
    (hx : ∀ j, 0 < x j) (j : Fin ns) (k : Fin nr) : 0 ≤ K.jacobian x k j := by
  rcases eq_zero_or_pos (A j k) with h | h
  · exact ((K.jacobian_eq_zero_iff x hx j k).mpr h).ge
  · exact ((K.jacobian_pos_iff x hx j k).mpr h).le

private theorem sign_jacobian (K : ReactantMonotoneKinetics A) {x : Fin ns → ℝ}
    (hx : ∀ j, 0 < x j) (j : Fin ns) (k : Fin nr) :
    SignType.sign (K.jacobian x k j) = SignType.sign (A j k : ℝ) := by
  rcases eq_zero_or_pos (A j k) with h | h
  · rw [(K.jacobian_eq_zero_iff x hx j k).mpr h, h]
    simp
  · rw [sign_pos ((K.jacobian_pos_iff x hx j k).mpr h), sign_pos (NNReal.coe_pos.mpr h)]

-- Item 1: nonnegative combinations of a row of the reactant matrix and of a column of the
-- Jacobian vanish together and are positive together.
private theorem reactant_combination (K : ReactantMonotoneKinetics A) {x : Fin ns → ℝ}
    (hx : ∀ j, 0 < x j) (ρ : Fin nr → ℝ≥0) (j : Fin ns) :
    (∑ k, (ρ k : ℝ) * A j k = 0 ↔ ∑ k, (ρ k : ℝ) * K.jacobian x k j = 0) ∧
      (0 < ∑ k, (ρ k : ℝ) * A j k ↔ 0 < ∑ k, (ρ k : ℝ) * K.jacobian x k j) := by
  have h1 : ∀ k, 0 ≤ (ρ k : ℝ) * A j k := fun k => by positivity
  have h2 : ∀ k, 0 ≤ (ρ k : ℝ) * K.jacobian x k j := fun k =>
    mul_nonneg (ρ k).2 (jacobian_nonneg K hx j k)
  have hz := sum_eq_zero_iff_of_zero_iff h1 h2 fun k => by
    simp only [mul_eq_zero, NNReal.coe_eq_zero, K.jacobian_eq_zero_iff x hx j k]
  refine ⟨hz, ?_⟩
  rw [(Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h1 k).lt_iff_ne',
    (Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h2 k).lt_iff_ne', ne_eq, ne_eq, hz]

-- For an admissible vector, the terms `v k * α_jk` have one sign for each species `j`.
private theorem admissible_one_signed {Γ : Matrix (Fin ns) (Fin nr) ℝ} {v : Fin nr → ℝ}
    (hv : v ∈ admissibleVectors Γ A) (j : Fin ns) :
    (∀ k, 0 ≤ v k * A j k) ∨ ∀ k, v k * A j k ≤ 0 := by
  have hA : ∀ k, (0 : ℝ) ≤ A j k := fun k => (A j k).2
  rcases hv.2 j with h | h
  · right
    intro k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ Finset.univ) => mul_nonneg (le_max_right (v k) 0) (hA k))).mp h k
      (Finset.mem_univ _)
    rcases le_or_gt (v k) 0 with hv0 | hv0
    · exact mul_nonpos_of_nonpos_of_nonneg hv0 (hA k)
    · rw [max_eq_left hv0.le] at hk
      rcases mul_eq_zero.mp hk with h' | h'
      · exact absurd h' hv0.ne'
      · rw [h', mul_zero]
  · left
    intro k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ Finset.univ) => mul_nonneg (le_max_right (-v k) 0) (hA k))).mp h k
      (Finset.mem_univ _)
    rcases le_or_gt 0 (v k) with hv0 | hv0
    · exact mul_nonneg hv0 (hA k)
    · rw [max_eq_left (neg_nonneg.mpr hv0.le)] at hk
      rcases mul_eq_zero.mp hk with h' | h'
      · exact absurd (neg_eq_zero.mp h') hv0.ne
      · rw [h', mul_zero]

-- Item 2: an admissible vector has `sign (v R'(x)) = sign (v Aᵀ)` at every positive state.
private theorem sign_vecMul_jacobian (K : ReactantMonotoneKinetics A)
    {Γ : Matrix (Fin ns) (Fin nr) ℝ} {v : Fin nr → ℝ} (hv : v ∈ admissibleVectors Γ A)
    {x : Fin ns → ℝ} (hx : ∀ j, 0 < x j) :
    (fun j => SignType.sign ((v ᵥ* K.jacobian x) j)) =
      fun j => SignType.sign (∑ k, v k * A j k) := by
  funext j
  refine (sign_sum_eq (fun k => ?_) (admissible_one_signed hv j)).symm
  rw [sign_mul, sign_mul, sign_jacobian K hx j k]

-- Item 3: the sign condition of an admissible sign vector matches that of the vector.
private theorem sign_condition_iff (v : Fin nr → ℝ) (j : Fin ns) :
    (∑ k, max (SignType.sign (v k) : ℝ) 0 * (SignType.sign (A j k : ℝ) : ℝ) = 0 ∨
      ∑ k, max (-(SignType.sign (v k) : ℝ)) 0 * (SignType.sign (A j k : ℝ) : ℝ) = 0) ↔
    (∑ k, max (v k) 0 * A j k = 0 ∨ ∑ k, max (-v k) 0 * A j k = 0) := by
  have hA : ∀ k, (0 : ℝ) ≤ A j k := fun k => (A j k).2
  have hsA : ∀ k, (0 : ℝ) ≤ (SignType.sign (A j k : ℝ) : ℝ) := fun k => by
    rcases eq_zero_or_pos (A j k) with h | h
    · simp [h]
    · simp [sign_pos (NNReal.coe_pos.mpr h)]
  have hzA : ∀ k, (SignType.sign (A j k : ℝ) : ℝ) = 0 ↔ (A j k : ℝ) = 0 := fun k => by
    rcases eq_zero_or_pos (A j k) with h | h
    · simp [h]
    · simp [sign_pos (NNReal.coe_pos.mpr h), h.ne']
  have hpos : ∀ k, max (SignType.sign (v k) : ℝ) 0 = 0 ↔ max (v k) 0 = 0 := fun k => by
    rw [max_eq_right_iff, max_eq_right_iff, ← sign_nonpos_iff (a := v k)]
    rcases SignType.trichotomy (SignType.sign (v k)) with h | h | h <;> simp [h]
  have hneg : ∀ k, max (-(SignType.sign (v k) : ℝ)) 0 = 0 ↔ max (-v k) 0 = 0 := fun k => by
    rw [max_eq_right_iff, max_eq_right_iff, neg_nonpos, neg_nonpos, ← sign_nonneg_iff (a := v k)]
    rcases SignType.trichotomy (SignType.sign (v k)) with h | h | h <;> simp [h]
  refine or_congr (sum_eq_zero_iff_of_zero_iff (fun k => mul_nonneg (le_max_right _ _) (hsA k))
    (fun k => mul_nonneg (le_max_right _ _) (hA k)) fun k => ?_)
    (sum_eq_zero_iff_of_zero_iff (fun k => mul_nonneg (le_max_right _ _) (hsA k))
    (fun k => mul_nonneg (le_max_right _ _) (hA k)) fun k => ?_)
  · rw [mul_eq_zero, mul_eq_zero, hpos k, hzA k]
  · rw [mul_eq_zero, mul_eq_zero, hneg k, hzA k]

private theorem sign_mem_admissibleSigns_iff (Γ : Matrix (Fin ns) (Fin nr) ℝ) (ν : Fin ns → ℝ) :
    (fun k => SignType.sign ((ν ᵥ* Γ) k)) ∈ admissibleSigns Γ A ↔
      ν ᵥ* Γ ∈ admissibleVectors Γ A := by
  simp only [admissibleSigns, admissibleVectors, mem_ofPred_eq]
  exact and_congr ⟨fun _ => ⟨ν, rfl⟩, fun _ => ⟨ν, rfl⟩⟩
    (forall_congr' fun j => sign_condition_iff (ν ᵥ* Γ) j)

-- Item 3: `sign (v Aᵀ) = sign (s ᾱ)` for an admissible vector `v` with `s = sign v`.
private theorem sign_reactant_eq (Γ : Matrix (Fin ns) (Fin nr) ℝ) {v : Fin nr → ℝ}
    (hv : v ∈ admissibleVectors Γ A) :
    (fun j => SignType.sign (∑ k, v k * A j k)) =
      fun j => SignType.sign
        (∑ k, (SignType.sign (v k) : ℝ) * (SignType.sign (A j k : ℝ) : ℝ)) := by
  funext j
  refine sign_sum_eq (fun k => ?_) (admissible_one_signed hv j)
  rw [sign_mul, sign_mul, sign_coe, sign_coe]

private theorem structuralSigns_subset (K : ReactantMonotoneKinetics A)
    (Γ : Matrix (Fin ns) (Fin nr) ℝ) {m : ℕ} (G : Matrix (Fin m) (Fin ns) ℝ) {x : Fin ns → ℝ}
    (hx : ∀ j, 0 < x j) : structuralSigns Γ A ⊆ stateSigns Γ (K.jacobian x) G := by
  rintro σ ⟨s, hs, rfl⟩
  obtain ⟨ν, rfl⟩ := hs.1
  have hv := (sign_mem_admissibleSigns_iff Γ ν).mp hs
  refine Or.inl ⟨ν, ?_⟩
  rw [← sign_reactant_eq Γ hv, sign_vecMul_jacobian K hv hx]

/-! ### Curves of steady states -/

-- The derivative along an open parameter set of a map that vanishes there is zero.
private theorem hasDerivAt_eq_zero_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {φ' : E} {I : Set ℝ} (hI : IsOpen I) {μ : ℝ} (hμ : μ ∈ I)
    (hφ : ∀ t ∈ I, φ t = 0) (hd : HasDerivAt φ φ' μ) : φ' = 0 :=
  hd.unique ((hasDerivAt_const μ (0 : E)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hI.mem_nhds hμ) hφ))

/-! ### The sign test -/

/-- **Structural sign test for steady-state sensitivities of chemical reaction networks.** Consider
a chemical reaction network with $n_s$ species and $n_r$ reactions, stoichiometry matrix
$\Gamma \in \mathbb{R}^{n_s \times n_r}$ and reactant stoichiometries $\alpha_{jk} \ge 0$ of species
$j$ in reaction $k$, forming $A = (\alpha_{jk})$. Its reaction rates
$R : \mathbb{R}^{n_s} \to \mathbb{R}^{n_r}$ are differentiable at every state $x$ with positive
coordinates, with Jacobian $R'(x)$, and satisfy the reactant-monotonicity axiom there:
$\partial R_k / \partial x_j (x) > 0$ exactly when $\alpha_{jk} > 0$, and
$\partial R_k / \partial x_j (x) = 0$ exactly when $\alpha_{jk} = 0$. Signs of vectors and matrices
are taken entrywise, the row space of $\Gamma$ consists of the products $\nu\Gamma$ for
$\nu \in \mathbb{R}^{n_s}$, $A_j$ is row $j$ of $A$ written as a column, $\partial_j R(x)$ is column
$j$ of $R'(x)$, $v^+$ and $v^-$ are the entrywise positive and negative parts of a vector $v$, and
$\bar\alpha = \operatorname{sign} A^\top \in \{0, 1\}^{n_r \times n_s}$ with columns $\bar\alpha_j$.
Let $\mathcal{V}_G$ be the set of vectors $v$ of the row space of $\Gamma$ with $v^+ A_j = 0$ or
$v^- A_j = 0$ for every species $j$, let $\mathcal{S}_G$ be the set of sign vectors
$s = \operatorname{sign} v$ of vectors $v$ of the row space of $\Gamma$ with $s^+ \bar\alpha_j = 0$
or $s^- \bar\alpha_j = 0$ for every species $j$, and let
$\Sigma_0 = \{\operatorname{sign}(s\bar\alpha) : s \in \mathcal{S}_G\}$. For a state $x$ and a
matrix $G$ with $n_s$ columns, let $\Sigma(x)$ be the set of the sign vectors
$\operatorname{sign}(vR'(x))$ for $v$ in the row space of $\Gamma$, together with the sign vectors
of the rows of $G$. Two sign vectors $\sigma, \pi \in \{-1, 0, 1\}^{n_s}$ are compatible when
$\mathrm{XNOR}(\exists i : \sigma_i \pi_i > 0,\ \exists j : \sigma_j \pi_j < 0)$ holds. Then:

1. for every state $x$ with positive coordinates, every nonnegative row vector
   $\rho \in \mathbb{R}^{n_r}$ and every species $j$, $\rho A_j = 0$ exactly when
   $\rho\,\partial_j R(x) = 0$, and $\rho A_j > 0$ exactly when $\rho\,\partial_j R(x) > 0$;
2. for every $v \in \mathcal{V}_G$ and every state $x$ with positive coordinates,
   $\operatorname{sign}(vR'(x)) = \operatorname{sign}(vA^\top)$, so
   $\{\operatorname{sign}(vA^\top) : v \in \mathcal{V}_G\} \subseteq \Sigma(x)$ for every matrix
   $G$;
3. for every vector $v$ of the row space of $\Gamma$, $\operatorname{sign} v \in \mathcal{S}_G$
   exactly when $v \in \mathcal{V}_G$, and then
   $\operatorname{sign}(vA^\top) = \operatorname{sign}(s\bar\alpha)$ for
   $s = \operatorname{sign} v$; so $\Sigma_0 \subseteq \Sigma(x)$ for every state $x$ with positive
   coordinates and every matrix $G$;
4. let $g : \mathbb{R}^{n_s} \to \mathbb{R}^m$ be constraints, let $I \subseteq \mathbb{R}$ be open,
   and let $x(\lambda)$, for $\lambda \in I$, be states with positive coordinates such that
   $\Gamma R(x(\lambda)) = 0$ and $g(x(\lambda)) = 0$, with derivative $S(\lambda) = dx/d\lambda$ at
   every $\lambda \in I$, and with $g$ differentiable at every $x(\lambda)$ with Jacobian
   $g'(x(\lambda))$; then for every $\lambda \in I$, $\Gamma R'(x(\lambda)) S(\lambda) = 0$ and
   $g'(x(\lambda)) S(\lambda) = 0$, and the sign vector $\operatorname{sign} S(\lambda)$ is
   compatible with every sign vector in $\Sigma(x(\lambda))$ formed with $G = g'(x(\lambda))$, in
   $\Sigma_0$, and among the sign vectors of the rows of $g'(x(\lambda))$.

The theorem does not require $g'$ to have entries of constant sign, which would make the rows of
$\operatorname{sign} g'(x(\lambda))$ independent of $\lambda$, nor any smoothness of the curve
beyond differentiability. Networks without species or without reactions, and $m = 0$ (no
constraints), are allowed.

Source: derived here from the repository page [Structural sign test for steady-state sensitivities
of chemical reaction networks](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/systems-biology/chemical-reaction-network-theory/sign-sensitivities-of-reaction-network-steady-states/structural-sign-test-for-steady-state-sensitivities-of-reaction-networks.md),
which credits [E. D. Sontag, *A technique for determining the signs of sensitivities of steady
states in chemical reaction networks* (arXiv:1312.7538; the main logical lemma (Section 2) and the
sign lemmas, proposition and corollary of Section 4)][sontag2013technique] (not read;
unverified). -/
theorem structural_sign_test (Γ : Matrix (Fin ns) (Fin nr) ℝ) (A : Matrix (Fin ns) (Fin nr) ℝ≥0)
    (K : ReactantMonotoneKinetics A) :
    (∀ x : Fin ns → ℝ, (∀ j, 0 < x j) → ∀ (ρ : Fin nr → ℝ≥0) (j : Fin ns),
      (∑ k, (ρ k : ℝ) * A j k = 0 ↔ ∑ k, (ρ k : ℝ) * K.jacobian x k j = 0) ∧
      (0 < ∑ k, (ρ k : ℝ) * A j k ↔ 0 < ∑ k, (ρ k : ℝ) * K.jacobian x k j)) ∧
    (∀ v ∈ admissibleVectors Γ A, ∀ x : Fin ns → ℝ, (∀ j, 0 < x j) →
      (fun j => SignType.sign ((v ᵥ* K.jacobian x) j)) =
        fun j => SignType.sign (∑ k, v k * A j k)) ∧
    (∀ (m : ℕ) (G : Matrix (Fin m) (Fin ns) ℝ) (x : Fin ns → ℝ), (∀ j, 0 < x j) →
      {σ | ∃ v ∈ admissibleVectors Γ A, σ = fun j => SignType.sign (∑ k, v k * A j k)} ⊆
        stateSigns Γ (K.jacobian x) G) ∧
    (∀ ν : Fin ns → ℝ, (fun k => SignType.sign ((ν ᵥ* Γ) k)) ∈ admissibleSigns Γ A ↔
      ν ᵥ* Γ ∈ admissibleVectors Γ A) ∧
    (∀ v ∈ admissibleVectors Γ A, (fun j => SignType.sign (∑ k, v k * A j k)) =
      fun j => SignType.sign
        (∑ k, (SignType.sign (v k) : ℝ) * (SignType.sign (A j k : ℝ) : ℝ))) ∧
    (∀ (m : ℕ) (G : Matrix (Fin m) (Fin ns) ℝ) (x : Fin ns → ℝ), (∀ j, 0 < x j) →
      structuralSigns Γ A ⊆ stateSigns Γ (K.jacobian x) G) ∧
    ∀ (m : ℕ) (g : (Fin ns → ℝ) → Fin m → ℝ) (g' : (Fin ns → ℝ) → Matrix (Fin m) (Fin ns) ℝ)
      (I : Set ℝ) (x S : ℝ → Fin ns → ℝ), IsOpen I →
      (∀ t ∈ I, ∀ j, 0 < x t j) → (∀ t ∈ I, Γ *ᵥ K.rate (x t) = 0 ∧ g (x t) = 0) →
      (∀ t ∈ I, HasDerivAt x (S t) t) →
      (∀ t ∈ I, HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (g' (x t))))
        (x t)) →
      ∀ t ∈ I, ((Γ * K.jacobian (x t)) *ᵥ S t = 0 ∧ g' (x t) *ᵥ S t = 0) ∧
        (∀ σ ∈ stateSigns Γ (K.jacobian (x t)) (g' (x t)),
          SignCompatible σ fun j => SignType.sign (S t j)) ∧
        ∀ σ ∈ structuralSigns Γ A ∪ {σ | ∃ i, σ = fun j => SignType.sign (g' (x t) i j)},
          SignCompatible σ fun j => SignType.sign (S t j) := by
  refine ⟨fun x hx ρ j => reactant_combination K hx ρ j,
    fun v hv x hx => sign_vecMul_jacobian K hv hx, ?_, sign_mem_admissibleSigns_iff Γ,
    fun v hv => sign_reactant_eq Γ hv, fun m G x hx => structuralSigns_subset K Γ G hx, ?_⟩
  · rintro m G x hx σ ⟨v, hv, rfl⟩
    obtain ⟨ν, rfl⟩ := hv.1
    exact Or.inl ⟨ν, by rw [sign_vecMul_jacobian K hv hx]⟩
  · intro m g g' I x S hI hpos hss hS hg t ht
    have hf : (Γ * K.jacobian (x t)) *ᵥ S t = 0 := by
      have h1 := HasFDerivAt.comp_hasDerivAt t (K.hasFDerivAt_rate (x t) (hpos t ht)) (hS t ht)
      have h2 := HasFDerivAt.comp_hasDerivAt t
        (LinearMap.toContinuousLinearMap (Matrix.toLin' Γ)).hasFDerivAt h1
      simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
        at h2
      rw [← Matrix.mulVec_mulVec]
      exact hasDerivAt_eq_zero_of_eq_zero hI ht (fun u hu => (hss u hu).1) h2
    have hgk : g' (x t) *ᵥ S t = 0 := by
      have hd := HasFDerivAt.comp_hasDerivAt t (hg t ht) (hS t ht)
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at hd
      exact hasDerivAt_eq_zero_of_eq_zero hI ht (fun u hu => (hss u hu).2) hd
    have hcompat : ∀ σ ∈ stateSigns Γ (K.jacobian (x t)) (g' (x t)),
        SignCompatible σ fun j => SignType.sign (S t j) := by
      rintro σ (⟨ν, rfl⟩ | ⟨i, rfl⟩)
      · apply signCompatible_of_dotProduct_eq_zero
        rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hf,
          dotProduct_zero]
      · exact signCompatible_of_dotProduct_eq_zero (congrFun hgk i)
    refine ⟨⟨hf, hgk⟩, hcompat, ?_⟩
    rintro σ (hσ | ⟨i, rfl⟩)
    · exact hcompat σ (structuralSigns_subset K Γ (g' (x t)) (hpos t ht) hσ)
    · exact hcompat _ (Or.inr ⟨i, rfl⟩)

end Domains.Biology.SystemsBiology.SteadyStateSignSensitivity
