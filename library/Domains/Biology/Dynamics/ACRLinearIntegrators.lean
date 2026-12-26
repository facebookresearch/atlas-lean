/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.DeficiencyOneTheorem
public import MathlibExt.Dynamics.PolynomialNetworks.MassAction
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.Calculus.DotProductGradient
import MathlibExt.Combinatorics.Digraph.TerminalComponent
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linear constrained integrators of mass-action systems

Let `N : ReactionNetwork S ρ` have finitely many species and reactions, reaction `r` going from
the complex `y_r = N.src r` to the complex `y'_r = N.prod r` with a real rate constant `κ_r`. The
complexes `C = N.complexes` index the complex matrix `Y` (its column at `c` is `c`), the Laplacian
`A(κ)` (its column at `c` collects the reactions leaving `c`) and the monomial vector
`Λ(x) = (x ^ c)_c`, and the mass-action field is `Y A(κ) Λ(x)`. For two complexes `y_i`, `y_j`,
the set `Γ_ij(κ)` holds the pairs `(γ̂, q)` with `A(κ)ᵀ Yᵀ γ̂ + q e_i = e_j`, and `Γ̂_ij(κ)` their
first components. For such a pair, the derivative of the linear function `x ↦ ⟨γ̂, x⟩` along the
mass-action system is `x ^ y_j - q x ^ y_i`, and every steady state `c` with `c ^ y_i ≠ 0` has
`c ^ (y_j - y_i) = q`.

## Main definitions

* `complexMatrix`, `laplacian`, `monomialVector`: the matrices `Y`, `A(κ)` and the vector `Λ(x)`.
* `monomialRatio x y y'`: `x ^ (y' - y)` with integer exponents.
* `integratorPreimage`, `integratorWeights`: the sets `Γ_ij(κ)` and `Γ̂_ij(κ)`.

## Main results

* `complexMatrix_mulVec_laplacian_mulVec`: `Y A(κ) Λ(x)` is the mass-action field.
* `dotProduct_massActionField_of_mem_integratorPreimage`: for `(γ̂, q) ∈ Γ_ij(κ)`,
  `⟨γ̂, f x⟩ = x ^ y_j - q x ^ y_i` at every real state `x`.
* `monomialRatio_eq_of_mem_integratorPreimage`: for `(γ̂, q) ∈ Γ_ij(κ)`, every steady state `c`
  with `c ^ y_i ≠ 0` has `c ^ (y_j - y_i) = q`.
* `forall_hasDerivWithinAt_dotProduct_iff`: `(β, q) ∈ Γ_ij(κ)` if and only if `⟨β, x(t)⟩` has
  derivative `x(t) ^ y_j - q x(t) ^ y_i` along every solution in the nonnegative orthant.
* `forall_hasDerivWithinAt_dotProduct_monomialRatio_iff`: the same with the factored derivative
  `x(t) ^ y_i (x(t) ^ (y_j - y_i) - q)`, along every solution in the nonnegative orthant with
  `x(t) ^ y_i ≠ 0`; where `x ^ y_i = 0` the factored form can differ from the derivative.
* `mk_mem_integratorPreimage_iff`: for `γ ∈ Γ_ij(κ)` and a steady state `c` with `c ^ y_i ≠ 0`,
  `(β, γ_{d+1}) ∈ Γ_ij(κ)` if and only if `β ∈ Γ̂_ij(κ)`.
* `add_mem_integratorWeights`, `laplacian_transpose_mulVec_eq_zero_iff`, `integratorWeights_eq`:
  `Γ̂_ij(κ)` is closed under adding vectors orthogonal to the stoichiometric subspace, and, when
  non-empty, is a translate of that orthogonal complement when the rate constants are positive,
  each linkage class contains exactly one terminal strong linkage class and a steady state has
  `c ^ y_i ≠ 0`.
* `integratorWeights_nonempty`: `Γ̂_ij(κ)` is non-empty for positive rate constants, deficiency
  at most one, non-terminal `y_i` and `y_j`, and a steady state with `c ^ y_i ≠ 0`.
* `mem_integratorPreimage_autocatalyticPair`: for the reactions `X₀ → 2X₀` and `X₁ → 2X₁` with
  `y_i = X₀`, `y_j = X₁` and `κ₁ ≠ 0`, both `((0, 1 / κ₁), 0)` and `((1, 1 / κ₁), -κ₀)` lie in
  `Γ_ij(κ)`, `(1, 1 / κ₁) ∈ Γ̂_ij(κ)`, and `⟨(1, 1 / κ₁), f x⟩ = κ₀ x₀ + x₁`.

## Implementation notes

* Complexes are indexed by the set `N.complexes` itself, which needs a `Fintype` instance.
  Parallel reactions and reactions from a complex to itself are allowed; the former add their rate
  constants in `A(κ)`, the latter do not enter it.
* Rate constants and states are arbitrary real numbers except where positivity is assumed.
* The definitions are not exposed; `complexMatrix_apply`, `laplacian_apply`,
  `monomialVector_apply`, `monomialRatio_def`, `mem_integratorPreimage_iff` and
  `mem_integratorWeights_iff` unfold them.
* The vector `laplacian N k *ᵥ z` agrees with the `lap` of
  `Domains.Biology.Biophysics.DeficiencyOneTheorem` for the source and product maps of the
  reactions; the matrix form is kept because the statements use its transpose.

## References

* [D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
  Concentration Robust systems with resilience to dynamical concentration disturbances*
  (§4.2 and Appendices A–D)][cappelletti2019hidden]
-/

public section

open Finset Matrix Set
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted

namespace Domains.Biology.Dynamics.ACRLinearIntegrators

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

section Definitions

variable (N : ReactionNetwork S ρ)

/-- **Complex matrix of a reaction network.** Let a reaction network have finitely many species
$S$, and let $C$ be its set of complexes: the vectors of nonnegative integers indexed by $S$ that
occur as the source or the product of a reaction. Its complex matrix $Y$ is the real matrix with
rows indexed by $S$ and columns indexed by $C$ whose column at a complex $z$ is $z$ itself, that
is, $Y_{sz} = z_s$.

Source: [D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
Concentration Robust systems with resilience to dynamical concentration disturbances* (§3, p. 4;
§A.2.1, p. 18)][cappelletti2019hidden], which numbers the complexes $y_1, \dots, y_m$ and the
columns of $Y$ in that order. -/
def complexMatrix : Matrix S N.complexes ℝ :=
  Matrix.of fun s c => (c.1 s : ℝ)

/-- **Laplacian of a mass-action system.** Let a reaction network have finitely many species and
finitely many reactions, reaction $r$ going from its source complex $y_r$ to its product complex
$y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set of complexes. Its Laplacian
$A(\kappa)$ is the real
matrix with rows and columns indexed by $C$ whose entry in row $z'$ and column $z$ is, for
$z' \neq z$, the sum of $\kappa_r$ over the reactions $r$ with $y_r = z$ and $y'_r = z'$, and, for
$z' = z$, minus the sum of $\kappa_r$ over the reactions $r$ with $y_r = z$ and $y'_r \neq z$. An
empty sum is $0$, and a reaction from a complex to itself enters neither sum.

Source: introduced here, for the matrix $A(\kappa)$ of [D. Cappelletti, A. Gupta and M. Khammash,
*A hidden integral structure endows Absolute Concentration Robust systems with resilience to
dynamical concentration disturbances* (§3, p. 4; §A.2.1, pp. 17–18)][cappelletti2019hidden], which
is defined there for numbered complexes $y_1, \dots, y_m$ and nonnegative rate constants
$\kappa_{il}$, positive exactly when a reaction goes from $y_i$ to $y_l \neq y_i$ and zero
otherwise, as the matrix with entries $A(\kappa)_{ij} = \kappa_{ji}$ for $i \neq j$ and
$A(\kappa)_{ii} = -\sum_{l} \kappa_{il}$. -/
def laplacian (k : ρ → ℝ) : Matrix N.complexes N.complexes ℝ :=
  Matrix.of fun c' c =>
    if c' = c then -∑ r with N.src r = c.1 ∧ N.prod r ≠ c.1, k r
    else ∑ r with N.src r = c.1 ∧ N.prod r = c'.1, k r

/-- **Monomial vector of a state.** Let a reaction network have finitely many species $S$ and set
of complexes $C$. For a real state $x \in \mathbb{R}^S$, $\Lambda(x)$ is the vector indexed by $C$
whose entry at a complex $z$ is the monomial $x^z = \prod_{s \in S} x_s^{z_s}$, with $0^0 = 1$.

Source: introduced here, for the vector $\Lambda(x)$ of [D. Cappelletti, A. Gupta and
M. Khammash, *A hidden integral structure endows Absolute Concentration Robust systems with
resilience to dynamical concentration disturbances* (§3, p. 4; §A.2.1,
p. 18)][cappelletti2019hidden], which is defined there for states in the nonnegative orthant, with
$0^0 = 1$ (§A.1, p. 17). -/
def monomialVector (x : S → ℝ) : N.complexes → ℝ :=
  fun c => ∏ s, x s ^ c.1 s

/-- **The preimage set $\Gamma_{ij}(\kappa)$.** Let a reaction network have finitely many species
$S$ and finitely many reactions, reaction $r$ going from its source complex $y_r$ to its product
complex $y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set of complexes. Let $Y$
be its complex matrix, with rows indexed by $S$ and the column at $z \in C$ equal to $z$, and let
$A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose entry in row $z'$ and
column $z \neq z'$ is the total rate constant of the reactions from $z$ to $z'$ and whose diagonal
entry at $z$ is minus the total rate constant of the reactions from $z$ to other complexes. For
complexes $y_i$ and $y_j$, write $e_z$ for the unit vector of $\mathbb{R}^C$ at $z$ and $d$ for
the number of species. Then $\Gamma_{ij}(\kappa)$ is the set of pairs
$\gamma = (\hat\gamma, \gamma_{d+1})$ with $\hat\gamma \in \mathbb{R}^S$ and
$\gamma_{d+1} \in \mathbb{R}$ such that

$$
A(\kappa)^\top Y^\top \hat\gamma + \gamma_{d+1} e_i = e_j .
$$

Source: introduced here, for the set $\Gamma_{ij}(\kappa)$ of [D. Cappelletti, A. Gupta and
M. Khammash, *A hidden integral structure endows Absolute Concentration Robust systems with
resilience to dynamical concentration disturbances* (§4.2, (7), p. 6)][cappelletti2019hidden],
which is defined there for nonnegative rate constants that are positive exactly on the reactions,
with $\gamma$ written as one vector of $\mathbb{R}^{d+1}$ and the condition as
$(A(\kappa)^\top Y^\top \mid e_i)\,\gamma = e_j$. -/
def integratorPreimage [Fintype N.complexes] (k : ρ → ℝ) (i j : N.complexes) :
    Set ((S → ℝ) × ℝ) :=
  {γ | (laplacian N k)ᵀ *ᵥ ((complexMatrix N)ᵀ *ᵥ γ.1) + γ.2 • Pi.single i 1 = Pi.single j 1}

/-- **The projected set $\hat\Gamma_{ij}(\kappa)$.** Let a reaction network have finitely many
species $S$ and finitely many reactions, reaction $r$ going from its source complex $y_r$ to its
product complex $y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set of complexes.
Let $Y$ be its complex matrix, with rows indexed by $S$ and the column at $z \in C$ equal to $z$,
and let $A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose entry in row
$z'$ and column $z \neq z'$ is the total rate constant of the reactions from $z$ to $z'$ and whose
diagonal entry at $z$ is minus the total rate constant of the reactions from $z$ to other
complexes. For complexes $y_i$ and $y_j$, with $e_z$ the unit vector of $\mathbb{R}^C$ at $z$,
$\hat\Gamma_{ij}(\kappa)$ is the set of $\hat\gamma \in \mathbb{R}^S$ for which some
$q \in \mathbb{R}$ satisfies $A(\kappa)^\top Y^\top \hat\gamma + q\, e_i = e_j$.

Source: introduced here, for the set $\hat\Gamma_{ij}(\kappa)$ of [D. Cappelletti, A. Gupta and
M. Khammash, *A hidden integral structure endows Absolute Concentration Robust systems with
resilience to dynamical concentration disturbances* (§4.2, p. 6; §C, (C.2),
p. 20)][cappelletti2019hidden], which is defined there for nonnegative rate constants that are
positive exactly on the reactions, by projecting the vectors of $\mathbb{R}^{d+1}$ that solve that
equation onto their first $d$ coordinates, $d$ the number of species. -/
def integratorWeights [Fintype N.complexes] (k : ρ → ℝ) (i j : N.complexes) : Set (S → ℝ) :=
  Prod.fst '' integratorPreimage N k i j

end Definitions

/-- **Monomial with integer exponents.** For a finite set $S$, a real vector $x \in \mathbb{R}^S$
and two vectors $y, y'$ of nonnegative integers indexed by $S$, $x^{y' - y}$ is the product over
$s \in S$ of the integer powers $x_s^{y'_s - y_s}$, where $x_s^0 = 1$ and a negative power of
$x_s = 0$ is read as $0$.

Source: introduced here, for the notation $v^w = \prod_i v_i^{w_i}$ of [D. Cappelletti, A. Gupta
and M. Khammash, *A hidden integral structure endows Absolute Concentration Robust systems with
resilience to dynamical concentration disturbances* (§A.1, p. 17)][cappelletti2019hidden], which
is defined there for real vectors $v$ and $w$ with equally many entries, with $0^0 = 1$. -/
noncomputable def monomialRatio (x : S → ℝ) (y y' : S → ℕ) : ℝ :=
  ∏ s, x s ^ ((y' s : ℤ) - y s)

section Unfolding

variable {N : ReactionNetwork S ρ}

omit [Fintype S] [Fintype ρ] in
-- Unfolds `complexMatrix`.
theorem complexMatrix_apply (s : S) (c : N.complexes) : complexMatrix N s c = (c.1 s : ℝ) := by
  rw [complexMatrix, Matrix.of_apply]

-- Unfolds `laplacian`.
theorem laplacian_apply (k : ρ → ℝ) (c' c : N.complexes) :
    laplacian N k c' c = if c' = c then -∑ r with N.src r = c.1 ∧ N.prod r ≠ c.1, k r
      else ∑ r with N.src r = c.1 ∧ N.prod r = c'.1, k r := by
  rw [laplacian, Matrix.of_apply]

omit [Fintype ρ] in
-- Unfolds `monomialVector`.
theorem monomialVector_apply (x : S → ℝ) (c : N.complexes) :
    monomialVector N x c = ∏ s, x s ^ c.1 s := by
  rw [monomialVector]

omit [Fintype ρ] in
-- Unfolds `monomialRatio`.
theorem monomialRatio_def (x : S → ℝ) (y y' : S → ℕ) :
    monomialRatio x y y' = ∏ s, x s ^ ((y' s : ℤ) - y s) := by
  rw [monomialRatio]

-- Unfolds membership in `integratorPreimage`.
theorem mem_integratorPreimage_iff [Fintype N.complexes] {k : ρ → ℝ} {i j : N.complexes}
    {γ : (S → ℝ) × ℝ} : γ ∈ integratorPreimage N k i j ↔
      (laplacian N k)ᵀ *ᵥ ((complexMatrix N)ᵀ *ᵥ γ.1) + γ.2 • Pi.single i 1 = Pi.single j 1 := by
  rw [integratorPreimage, Set.mem_ofPred_eq]

-- Unfolds membership in `integratorWeights`.
theorem mem_integratorWeights_iff [Fintype N.complexes] {k : ρ → ℝ} {i j : N.complexes}
    {β : S → ℝ} : β ∈ integratorWeights N k i j ↔ ∃ q, (β, q) ∈ integratorPreimage N k i j := by
  rw [integratorWeights]
  exact ⟨fun ⟨γ, hγ, hβ⟩ => ⟨γ.2, hβ ▸ hγ⟩, fun ⟨q, hq⟩ => ⟨(β, q), hq, rfl⟩⟩

end Unfolding

omit [Fintype ρ] in
/-- `x ^ (y' - y) * x ^ y = x ^ y'` when `x ^ y ≠ 0`. -/
private theorem monomialRatio_mul {x : S → ℝ} {y y' : S → ℕ} (h : ∏ s, x s ^ y s ≠ 0) :
    monomialRatio x y y' * ∏ s, x s ^ y s = ∏ s, x s ^ y' s := by
  rw [monomialRatio, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases hx : x s = 0
  · have hy : y s = 0 := by
      by_contra hy
      exact h (Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hx]; exact zero_pow hy))
    rw [hy, Nat.cast_zero, sub_zero, pow_zero, mul_one, zpow_natCast]
  · rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hx)]

section Basic

variable {N : ReactionNetwork S ρ}

/-- The source complex of a reaction, as a complex. -/
private def srcC (N : ReactionNetwork S ρ) (r : ρ) : N.complexes :=
  ⟨N.src r, ReactionNetwork.src_mem_complexes r⟩

/-- The product complex of a reaction, as a complex. -/
private def prodC (N : ReactionNetwork S ρ) (r : ρ) : N.complexes :=
  ⟨N.prod r, ReactionNetwork.prod_mem_complexes r⟩

/-- An entry of `A(κ)` as one sum over the reactions. -/
private theorem laplacian_apply_eq_sum (k : ρ → ℝ) (c' c : N.complexes) :
    laplacian N k c' c = ∑ r, if srcC N r = c then
      k r * ((if prodC N r = c' then 1 else 0) - (if c' = c then 1 else 0)) else 0 := by
  classical
  have hsrc : ∀ r, srcC N r = c ↔ N.src r = c.1 := fun r => Subtype.ext_iff
  have hprod : ∀ r, prodC N r = c' ↔ N.prod r = c'.1 := fun r => Subtype.ext_iff
  simp only [laplacian, Matrix.of_apply]
  split_ifs with hcc
  · subst hcc
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : N.src r = c'.1 <;> by_cases h2 : N.prod r = c'.1 <;>
      simp [hsrc, hprod, h1, h2]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : N.src r = c.1 <;> by_cases h2 : N.prod r = c'.1 <;>
      simp [hsrc, hprod, h1, h2]

variable [Fintype N.complexes]

/-- `A(κ) z` as a sum over the reactions. -/
private theorem laplacian_mulVec (k : ρ → ℝ) (z : N.complexes → ℝ) :
    laplacian N k *ᵥ z = ∑ r, (k r * z (srcC N r)) •
      (Pi.single (prodC N r) 1 - Pi.single (srcC N r) 1 : N.complexes → ℝ) := by
  classical
  funext c'
  simp only [Matrix.mulVec, dotProduct, laplacian_apply_eq_sum, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.single_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (srcC N r)]
  · split_ifs <;> simp_all
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- `A(κ)ᵀ u` at a complex, as a sum over the reactions leaving it. -/
private theorem laplacian_transpose_mulVec_apply (k : ρ → ℝ) (u : N.complexes → ℝ)
    (c : N.complexes) :
    ((laplacian N k)ᵀ *ᵥ u) c =
      ∑ r, if srcC N r = c then k r * (u (prodC N r) - u c) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, laplacian_apply_eq_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp
  · simp

omit [Fintype ρ] [Fintype N.complexes] in
/-- `Yᵀ h` at a complex. -/
private theorem complexMatrix_transpose_mulVec_apply (h : S → ℝ) (c : N.complexes) :
    ((complexMatrix N)ᵀ *ᵥ h) c = ∑ s, (c.1 s : ℝ) * h s := by
  simp [Matrix.mulVec, dotProduct, complexMatrix]

/-- **The mass-action field in matrix form.** Let a reaction network have finitely many species
$S$ and finitely many reactions, reaction $r$ going from its source complex $y_r$ to its product
complex $y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set of complexes. Let $Y$
be its complex matrix, with rows indexed by $S$ and the column at $z \in C$ equal to $z$; let
$A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose entry in row $z'$ and
column $z \neq z'$ is the total rate constant of the reactions from $z$ to $z'$ and whose diagonal
entry at $z$ is minus the total rate constant of the reactions from $z$ to other complexes; and
for a real state $x \in \mathbb{R}^S$ let $\Lambda(x)$ be the vector of the monomials
$x^z = \prod_{s} x_s^{z_s}$ over $z \in C$, with $0^0 = 1$. Then

$$
Y A(\kappa) \Lambda(x) = \sum_r \kappa_r \, x^{y_r} \, (y'_r - y_r),
$$

the mass-action vector field of the network at $x$.

Source: [D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
Concentration Robust systems with resilience to dynamical concentration disturbances* (§3, p. 4;
§A.2.1, p. 18)][cappelletti2019hidden], which states it there along solutions in the nonnegative
orthant, for nonnegative rate constants between numbered complexes that are positive exactly on
the reactions, with no reaction from a complex to itself. -/
theorem complexMatrix_mulVec_laplacian_mulVec (k : ρ → ℝ) (x : S → ℝ) :
    complexMatrix N *ᵥ (laplacian N k *ᵥ monomialVector N x) = N.massActionField k x := by
  classical
  rw [laplacian_mulVec, Matrix.mulVec_sum]
  funext s
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, ReactionNetwork.massActionField]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Matrix.mulVec, dotProduct, complexMatrix, Pi.single_apply, monomialVector, srcC, prodC]

variable {k : ρ → ℝ} {i j : N.complexes}

/-- **Pairing with the mass-action field.** Let a reaction network have finitely many species $S$
and finitely many reactions, reaction $r$ going from its source complex $y_r$ to its product
complex $y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set of complexes. Let $Y$
be its complex matrix, with rows indexed by $S$ and the column at $z \in C$ equal to $z$, and let
$A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose entry in row $z'$ and
column $z \neq z'$ is the total rate constant of the reactions from $z$ to $z'$ and whose diagonal
entry at $z$ is minus the total rate constant of the reactions from $z$ to other complexes. Let
$y_i, y_j \in C$, let $e_z$ be the unit vector of $\mathbb{R}^C$ at $z$, and suppose
$\beta \in \mathbb{R}^S$ and $q \in \mathbb{R}$ satisfy
$A(\kappa)^\top Y^\top \beta + q\, e_i = e_j$. Then at every real state $x \in \mathbb{R}^S$,

$$
\langle \beta, f(x) \rangle = x^{y_j} - q \, x^{y_i},
$$

where $f(x) = \sum_r \kappa_r \, x^{y_r} (y'_r - y_r)$ is the mass-action vector field and
$x^z = \prod_s x_s^{z_s}$, with $0^0 = 1$.

Source: [D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
Concentration Robust systems with resilience to dynamical concentration disturbances* (§4.2, (8),
p. 6; §D.1, proof of Theorem D.2, p. 23)][cappelletti2019hidden], which states it there along
solutions in the nonnegative orthant, for nonnegative rate constants that are positive exactly on
the reactions. -/
theorem dotProduct_massActionField_of_mem_integratorPreimage {β : S → ℝ} {q : ℝ}
    (hγ : (β, q) ∈ integratorPreimage N k i j) (x : S → ℝ) :
    β ⬝ᵥ N.massActionField k x = monomialVector N x j - q * monomialVector N x i := by
  classical
  have h : (laplacian N k)ᵀ *ᵥ ((complexMatrix N)ᵀ *ᵥ β) =
      Pi.single j 1 - q • Pi.single i 1 := eq_sub_of_add_eq hγ
  rw [← complexMatrix_mulVec_laplacian_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, h, sub_dotProduct, smul_dotProduct,
    single_dotProduct, single_dotProduct, one_mul, one_mul, smul_eq_mul]

/-- **Steady states fix the monomial ratio.** Let a reaction network have finitely many species
$S$ and finitely many reactions, reaction $r$ going from its source complex $y_r$ to its product
complex $y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set of complexes. Let $Y$
be its complex matrix, with rows indexed by $S$ and the column at $z \in C$ equal to $z$, and let
$A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose entry in row $z'$ and
column $z \neq z'$ is the total rate constant of the reactions from $z$ to $z'$ and whose diagonal
entry at $z$ is minus the total rate constant of the reactions from $z$ to other complexes. Let
$y_i, y_j \in C$, let $e_z$ be the unit vector of $\mathbb{R}^C$ at $z$, and suppose
$\hat\gamma \in \mathbb{R}^S$ and $\gamma_{d+1} \in \mathbb{R}$, with $d$ the number of species,
satisfy $A(\kappa)^\top Y^\top \hat\gamma + \gamma_{d+1} e_i = e_j$. Let $c \in \mathbb{R}^S$ be a
steady state, a real state at which the mass-action vector field
$\sum_r \kappa_r \, c^{y_r} (y'_r - y_r)$ vanishes, where $c^{y} = \prod_s c_s^{y_s}$ with
$0^0 = 1$, and suppose $c^{y_i} \neq 0$. Then $c^{y_j - y_i} = \gamma_{d+1}$, where
$c^{y_j - y_i} = \prod_s c_s^{(y_j)_s - (y_i)_s}$ is a product of integer powers with a negative
power of $0$ read as $0$.

Source: [D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
Concentration Robust systems with resilience to dynamical concentration disturbances* (§D.1,
Theorem D.2, (D.2), p. 23)][cappelletti2019hidden], which states it there for steady states in
the nonnegative orthant and nonnegative rate constants that are positive exactly on the
reactions. -/
theorem monomialRatio_eq_of_mem_integratorPreimage {γ : (S → ℝ) × ℝ}
    (hγ : γ ∈ integratorPreimage N k i j) {c : S → ℝ} (hc : N.massActionField k c = 0)
    (hci : monomialVector N c i ≠ 0) : monomialRatio c i.1 j.1 = γ.2 := by
  have h := dotProduct_massActionField_of_mem_integratorPreimage (β := γ.1) (q := γ.2) hγ c
  rw [hc, dotProduct_zero] at h
  have hmul : monomialRatio c i.1 j.1 * monomialVector N c i = monomialVector N c j :=
    monomialRatio_mul hci
  have hj : monomialVector N c j = γ.2 * monomialVector N c i := by linarith
  apply mul_right_cancel₀ hci
  rw [hmul]
  exact hj

/-- Along any curve solving the mass-action equation at `t`, a pair of `Γ_ij(κ)` gives the
derivative `x(t) ^ y_j - q x(t) ^ y_i`. -/
private theorem hasDerivWithinAt_dotProduct_of_mem {β : S → ℝ} {q : ℝ}
    (hγ : (β, q) ∈ integratorPreimage N k i j) {x : ℝ → S → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (N.massActionField k (x t)) s t) :
    HasDerivWithinAt (fun τ => β ⬝ᵥ x τ)
      (monomialVector N (x t) j - q * monomialVector N (x t) i) s t := by
  rw [← dotProduct_massActionField_of_mem_integratorPreimage hγ]
  exact Real.hasDerivWithinAt_dotProduct β hx

omit [Fintype ρ] in
/-- Monomials of distinct complexes are linearly independent on the positive orthant. -/
private theorem eq_zero_of_forall_pos_dotProduct {a : N.complexes → ℝ}
    (h : ∀ x : S → ℝ, (∀ s, 0 < x s) → a ⬝ᵥ monomialVector N x = 0) : a = 0 := by
  classical
  set P : MvPolynomial S ℝ :=
    ∑ c, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm c.1) (a c) with hPdef
  have hP : P = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite 0) ?_
    intro x hx
    have hx' : ∀ s, 0 < x s := fun s => hx s (Set.mem_univ s)
    rw [map_zero, ← h x hx', hPdef, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun s => pow_zero (x s))]
    simp [monomialVector]
  funext c₀
  have h0 := congrArg
    (fun p : MvPolynomial S ℝ => p.coeff (Finsupp.equivFunOnFinite.symm c₀.1)) hP
  rw [hPdef, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero,
    Finset.sum_eq_single c₀] at h0
  · simpa [MvPolynomial.coeff_monomial] using h0
  · intro c _ hc
    have hne : Finsupp.equivFunOnFinite.symm c.1 ≠ Finsupp.equivFunOnFinite.symm c₀.1 :=
      fun he => hc (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective he))
    simp [MvPolynomial.coeff_monomial, Ne.symm hne]
  · simp

/-- The pairing identity at every positive state forces membership in `Γ_ij(κ)`. -/
private theorem mem_of_forall_pos {β : S → ℝ} {q : ℝ}
    (h : ∀ x : S → ℝ, (∀ s, 0 < x s) →
      β ⬝ᵥ N.massActionField k x = monomialVector N x j - q * monomialVector N x i) :
    (β, q) ∈ integratorPreimage N k i j := by
  classical
  have key := eq_zero_of_forall_pos_dotProduct (N := N)
    (a := (laplacian N k)ᵀ *ᵥ ((complexMatrix N)ᵀ *ᵥ β) + q • Pi.single i 1 - Pi.single j 1)
    (fun x hx => by
      rw [sub_dotProduct, add_dotProduct, Matrix.mulVec_transpose, Matrix.mulVec_transpose,
        ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
        complexMatrix_mulVec_laplacian_mulVec, h x hx, smul_dotProduct, single_dotProduct,
        single_dotProduct, one_mul, one_mul, smul_eq_mul]
      ring)
  exact sub_eq_zero.1 key

omit [Fintype N.complexes] in
/-- A solution of the mass-action equation started at a positive state stays positive on some
interval `[0, T)` with `T > 0`. -/
private theorem exists_pos_solution {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃ α : ℝ → S → ℝ, ∃ T : ℝ, 0 < T ∧ α 0 = x₀ ∧ (∀ t ∈ Set.Ico 0 T, ∀ s, 0 < α t s) ∧
      ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt α (N.massActionField k (α t)) (Set.Ico 0 T) t := by
  have hf : ContDiffAt ℝ 1 (N.massActionField k) x₀ :=
    ((N.massActionField_contDiff k).of_le le_top).contDiffAt
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hU : IsOpen {y : S → ℝ | ∀ s, 0 < y s} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun s => isOpen_lt continuous_const (continuous_apply s)
  have hmem : α ⁻¹' {y : S → ℝ | ∀ s, 0 < y s} ∈ nhds (0 : ℝ) :=
    (hα 0 (by simp [hε])).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by rw [Set.mem_ofPred_eq, hα0]; exact hx₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have hsub : ∀ t ∈ Set.Ico 0 (min δ ε), t ∈ Set.Ioo (0 - ε) (0 + ε) ∧ ∀ s, 0 < α t s := by
    intro t ht
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2, min_le_right δ ε]⟩, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left δ ε]
  exact ⟨α, min δ ε, lt_min hδ hε, hα0, fun t ht => (hsub t ht).2,
    fun t ht => (hα t (hsub t ht).1).hasDerivWithinAt⟩

/-- **Linear functions with derivative $x^{y_j} - q\,x^{y_i}$.** Let a reaction network have
finitely many species $S$ and finitely many reactions, reaction $r$ going from its source complex
$y_r$ to its product complex $y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set
of complexes. Let $Y$ be its complex matrix, with rows indexed by $S$ and the column at $z \in C$
equal to $z$, and let $A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose
entry in row $z'$ and column $z \neq z'$ is the total rate constant of the reactions from $z$ to
$z'$ and whose diagonal entry at $z$ is minus the total rate constant of the reactions from $z$ to
other complexes. Let $f(x) = \sum_r \kappa_r \, x^{y_r} (y'_r - y_r)$ be the mass-action vector
field, where $x^{z} = \prod_s x_s^{z_s}$ with $0^0 = 1$, let $y_i, y_j \in C$, and let $e_z$ be
the unit vector of $\mathbb{R}^C$ at $z$. For $\beta \in \mathbb{R}^S$ and $q \in \mathbb{R}$,
$A(\kappa)^\top Y^\top \beta + q\, e_i = e_j$ holds if and only if the following holds for every
$T \in \mathbb{R}$ and every $x : \mathbb{R} \to \mathbb{R}^S$ that takes values in the
nonnegative orthant on $[0, T)$ and has derivative $f(x(t))$ within $[0, T)$ at each
$t \in [0, T)$, one-sided at $t = 0$: the function $t \mapsto \langle \beta, x(t) \rangle$ has
derivative $x(t)^{y_j} - q\, x(t)^{y_i}$ within $[0, T)$ at each $t \in [0, T)$.

Source: derived here, in the pair form of the ATLAS roadmap page *Linear constrained integrators of
mass-action systems with absolute concentration robustness* (Theorem, item 1), for the
characterization of linear integrators in [D. Cappelletti, A. Gupta and M. Khammash, *A hidden
integral structure endows Absolute Concentration Robust systems with resilience to dynamical
concentration disturbances* (§D.1, Theorem D.2, (D.3), p. 23)][cappelletti2019hidden], which is
stated there for nonnegative rate constants that are positive exactly on the reactions, with $q$ the
last coordinate of a fixed solution of the equation, the derivative written as
$x(t)^{y_i}(x(t)^{y_j - y_i} - q)$, and, in place of the equation for $(\beta, q)$, the condition
that the equation hold for $\beta$ with some last coordinate. -/
theorem forall_hasDerivWithinAt_dotProduct_iff {β : S → ℝ} {q : ℝ} :
    (∀ (x : ℝ → S → ℝ) (T : ℝ), (∀ t ∈ Ico 0 T, 0 ≤ x t) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt x (N.massActionField k (x t)) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun τ => β ⬝ᵥ x τ)
        (monomialVector N (x t) j - q * monomialVector N (x t) i) (Ico 0 T) t) ↔
    (β, q) ∈ integratorPreimage N k i j := by
  -- Sufficiency is the pairing identity along the solution. For necessity, a solution started at
  -- a positive state `x₀` (Picard–Lindelöf; the field is smooth) gives the pairing identity at
  -- `x₀` by comparing derivatives at time `0`; `mem_of_forall_pos` turns the identity at every
  -- positive state into membership, through the linear independence of distinct monomials on
  -- the positive orthant.
  refine ⟨fun H => mem_of_forall_pos fun x₀ hx₀ => ?_,
    fun hγ x T _ hx t ht => hasDerivWithinAt_dotProduct_of_mem hγ (hx t ht)⟩
  obtain ⟨α, T, hT, hα0, hpos, hsol⟩ := exists_pos_solution (N := N) (k := k) hx₀
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have h1 := H α T (fun t ht s => (hpos t ht s).le) hsol 0 h0
  have h2 := Real.hasDerivWithinAt_dotProduct β (hsol 0 h0)
  have := (uniqueDiffOn_Ico 0 T 0 h0).eq_deriv _ h2 h1
  rwa [hα0] at this

/-- **Linear functions with derivative $x^{y_i}(x^{y_j - y_i} - q)$.** Let a reaction network have
finitely many species $S$ and finitely many reactions, reaction $r$ going from its source complex
$y_r$ to its product complex $y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set
of complexes. Let $Y$ be its complex matrix, with rows indexed by $S$ and the column at $z \in C$
equal to $z$, and let $A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose
entry in row $z'$ and column $z \neq z'$ is the total rate constant of the reactions from $z$ to
$z'$ and whose diagonal entry at $z$ is minus the total rate constant of the reactions from $z$ to
other complexes. Let $f(x) = \sum_r \kappa_r \, x^{y_r} (y'_r - y_r)$ be the mass-action vector
field, where $x^{z} = \prod_s x_s^{z_s}$ with $0^0 = 1$, let $y_i, y_j \in C$, let $e_z$ be the
unit vector of $\mathbb{R}^C$ at $z$, and let $x^{y_j - y_i} = \prod_s x_s^{(y_j)_s - (y_i)_s}$ be
the product of integer powers with a negative power of $0$ read as $0$. For $\beta \in \mathbb{R}^S$
and $q \in \mathbb{R}$, $A(\kappa)^\top Y^\top \beta + q\, e_i = e_j$ holds if and only if the
following holds for every $T \in \mathbb{R}$ and every $x : \mathbb{R} \to \mathbb{R}^S$ that
takes values in the nonnegative orthant with $x(t)^{y_i} \neq 0$ on $[0, T)$ and has derivative
$f(x(t))$ within $[0, T)$ at each $t \in [0, T)$, one-sided at $t = 0$: the function
$t \mapsto \langle \beta, x(t) \rangle$ has derivative $x(t)^{y_i}\,(x(t)^{y_j - y_i} - q)$ within
$[0, T)$ at each $t \in [0, T)$.

The condition $x(t)^{y_i} \neq 0$ cannot be left out. For the two reactions $X_0 \to 2X_0$ and
$X_1 \to 2X_1$ with rate constants $1$, $y_i = X_0$, $y_j = X_1$ and $(\beta, q) = ((0, 1), 0)$,
which satisfies the equation, the solution $x(t) = (0, e^t)$ makes the derivative of
$t \mapsto \langle \beta, x(t) \rangle$ at $t = 0$ equal to $1$, while
$x(0)^{y_i}\,(x(0)^{y_j - y_i} - q) = 0$.

Source: the ATLAS roadmap page *Linear constrained integrators of mass-action systems with absolute
concentration robustness* (Theorem, item 1), for the form with the pair $(\beta, q)$, and
[D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
Concentration Robust systems with resilience to dynamical concentration disturbances* (§D.1,
Theorem D.2, (D.3), p. 23)][cappelletti2019hidden], which states it there for nonnegative rate
constants that are positive exactly on the reactions, with $q$ the last coordinate of a fixed
solution of the equation and, in place of the equation for $(\beta, q)$, the condition that the
equation hold for $\beta$ with some last coordinate; the condition $x(t)^{y_i} \neq 0$ is added
here. -/
theorem forall_hasDerivWithinAt_dotProduct_monomialRatio_iff {β : S → ℝ} {q : ℝ} :
    (∀ (x : ℝ → S → ℝ) (T : ℝ), (∀ t ∈ Ico 0 T, 0 ≤ x t) →
      (∀ t ∈ Ico 0 T, monomialVector N (x t) i ≠ 0) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt x (N.massActionField k (x t)) (Ico 0 T) t) →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun τ => β ⬝ᵥ x τ)
        (monomialVector N (x t) i * (monomialRatio (x t) i.1 j.1 - q)) (Ico 0 T) t) ↔
    (β, q) ∈ integratorPreimage N k i j := by
  -- Where `x ^ y_i ≠ 0`, the factored expression equals `x ^ y_j - q x ^ y_i`; necessity uses a
  -- solution started at each positive state, along which `x ^ y_i` stays positive.
  have hfac : ∀ x : S → ℝ, monomialVector N x i ≠ 0 →
      monomialVector N x i * (monomialRatio x i.1 j.1 - q) =
        monomialVector N x j - q * monomialVector N x i := fun x hx => by
    have hmul : monomialRatio x i.1 j.1 * monomialVector N x i = monomialVector N x j :=
      monomialRatio_mul hx
    rw [mul_sub, mul_comm (monomialVector N x i), hmul]
    ring
  refine ⟨fun H => mem_of_forall_pos fun x₀ hx₀ => ?_, fun hγ x T _ hxi hx t ht => ?_⟩
  · obtain ⟨α, T, hT, hα0, hpos, hsol⟩ := exists_pos_solution (N := N) (k := k) hx₀
    have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    have hne : ∀ t ∈ Ico 0 T, monomialVector N (α t) i ≠ 0 := fun t ht =>
      Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (hpos t ht s).ne'
    have h1 := H α T (fun t ht s => (hpos t ht s).le) hne hsol 0 h0
    have h2 := Real.hasDerivWithinAt_dotProduct β (hsol 0 h0)
    have := (uniqueDiffOn_Ico 0 T 0 h0).eq_deriv _ h2 h1
    have hne0 : monomialVector N x₀ i ≠ 0 := hα0 ▸ hne 0 h0
    rw [hα0] at this
    rw [this, hfac _ hne0]
  · rw [hfac _ (hxi t ht)]
    exact hasDerivWithinAt_dotProduct_of_mem hγ (hx t ht)

/-- **A steady state fixes the last coordinate.** Let a reaction network have finitely many
species $S$ and finitely many reactions, reaction $r$ going from its source complex $y_r$ to its
product complex $y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set of complexes.
Let $Y$ be its complex matrix, with rows indexed by $S$ and the column at $z \in C$ equal to $z$,
and let $A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose entry in row
$z'$ and column $z \neq z'$ is the total rate constant of the reactions from $z$ to $z'$ and whose
diagonal entry at $z$ is minus the total rate constant of the reactions from $z$ to other
complexes. Let $y_i, y_j \in C$, let $e_z$ be the unit vector of $\mathbb{R}^C$ at $z$, and let
$\Gamma_{ij}(\kappa)$ be the set of pairs $(\hat\gamma, q) \in \mathbb{R}^S \times \mathbb{R}$
with $A(\kappa)^\top Y^\top \hat\gamma + q\, e_i = e_j$ and $\hat\Gamma_{ij}(\kappa)$ the set of
their first components. Suppose $(\hat\gamma, \gamma_{d+1}) \in \Gamma_{ij}(\kappa)$, with $d$ the
number of species, and let $c \in \mathbb{R}^S$ be a steady state, a real state at which the
mass-action vector field $\sum_r \kappa_r \, c^{y_r} (y'_r - y_r)$ vanishes, with
$c^{y_i} \neq 0$, where $c^{y} = \prod_s c_s^{y_s}$ with $0^0 = 1$. Then for every
$\beta \in \mathbb{R}^S$, $(\beta, \gamma_{d+1}) \in \Gamma_{ij}(\kappa)$ if and only if
$\beta \in \hat\Gamma_{ij}(\kappa)$.

Source: the ATLAS roadmap page *Linear constrained integrators of mass-action systems with absolute
concentration robustness* (Theorem, item 1), for the equivalence, which it states for a steady
state with $c^{y_i} > 0$, and (C.5) of [D. Cappelletti, A. Gupta and M. Khammash, *A hidden
integral structure endows Absolute Concentration Robust systems with resilience to dynamical
concentration disturbances* (§C, Proposition C.2, p. 20)][cappelletti2019hidden], which states
there, for $i \neq j$, nonnegative rate constants that are positive exactly on the reactions and a
steady state in the nonnegative orthant with $c^{y_i} > 0$, that every element of
$\Gamma_{ij}(\kappa)$ has last coordinate $c^{y_j - y_i}$. -/
theorem mk_mem_integratorPreimage_iff {γ : (S → ℝ) × ℝ} (hγ : γ ∈ integratorPreimage N k i j)
    {c : S → ℝ} (hc : N.massActionField k c = 0) (hci : monomialVector N c i ≠ 0) (β : S → ℝ) :
    (β, γ.2) ∈ integratorPreimage N k i j ↔ β ∈ integratorWeights N k i j := by
  refine ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
  rintro ⟨γ', hγ', rfl⟩
  have e : γ'.2 = γ.2 := (monomialRatio_eq_of_mem_integratorPreimage hγ' hc hci).symm.trans
    (monomialRatio_eq_of_mem_integratorPreimage hγ hc hci)
  have hγ'' : γ' = (γ'.1, γ.2) := Prod.ext rfl e
  rw [← hγ'']
  exact hγ'

/-- A vector orthogonal to the stoichiometric subspace lies in the kernel of `A(κ)ᵀ Yᵀ`. -/
private theorem transpose_mulVec_eq_zero_of_orthogonal {h : S → ℝ}
    (hh : ∀ v ∈ N.stoichiometricSubspace, h ⬝ᵥ v = 0) :
    (laplacian N k)ᵀ *ᵥ ((complexMatrix N)ᵀ *ᵥ h) = 0 := by
  funext c
  rw [laplacian_transpose_mulVec_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  split_ifs with hr
  · have hv := hh _ (Submodule.subset_span ⟨r, rfl⟩)
    rw [complexMatrix_transpose_mulVec_apply, complexMatrix_transpose_mulVec_apply, ← hr,
      ← Finset.sum_sub_distrib]
    simp only [dotProduct] at hv
    have : ∑ s, (((prodC N r).1 s : ℝ) * h s - ((srcC N r).1 s : ℝ) * h s) =
        ∑ s, h s * ((N.prod r s : ℝ) - N.src r s) :=
      Finset.sum_congr rfl fun s _ => by simp only [prodC, srcC]; ring
    rw [this, hv, mul_zero]
  · rfl

/-- **Adding a vector orthogonal to the stoichiometric subspace.** Let a reaction network have
finitely many species $S$ and finitely many reactions, reaction $r$ going from its source complex
$y_r$ to its product complex $y'_r$ with a real rate constant $\kappa_r$, and let $C$ be its set
of complexes. Let $Y$ be its complex matrix, with rows indexed by $S$ and the column at $z \in C$
equal to $z$, and let $A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose
entry in row $z'$ and column $z \neq z'$ is the total rate constant of the reactions from $z$ to
$z'$ and whose diagonal entry at $z$ is minus the total rate constant of the reactions from $z$ to
other complexes. Let $y_i, y_j \in C$, let $e_z$ be the unit vector of $\mathbb{R}^C$ at $z$, and
let $\hat\Gamma_{ij}(\kappa)$ be the set of $\hat\gamma \in \mathbb{R}^S$ for which some
$q \in \mathbb{R}$ satisfies $A(\kappa)^\top Y^\top \hat\gamma + q\, e_i = e_j$. Let $\mathcal S$ be
the stoichiometric subspace, the span of the reaction vectors $y'_r - y_r$. If
$\hat\gamma \in \hat\Gamma_{ij}(\kappa)$ and $h \in \mathbb{R}^S$ satisfies
$\langle h, v \rangle = 0$ for every $v \in \mathcal S$, then
$\hat\gamma + h \in \hat\Gamma_{ij}(\kappa)$.

Source: [D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
Concentration Robust systems with resilience to dynamical concentration disturbances* (§4.2, (9),
p. 6; §C, Proposition C.2, (C.4), p. 20)][cappelletti2019hidden], which states it there for
$i \neq j$ and nonnegative rate constants that are positive exactly on the reactions. -/
theorem add_mem_integratorWeights {ξ : S → ℝ} (hξ : ξ ∈ integratorWeights N k i j)
    {h : S → ℝ} (hh : ∀ v ∈ N.stoichiometricSubspace, h ⬝ᵥ v = 0) :
    ξ + h ∈ integratorWeights N k i j := by
  obtain ⟨γ, hγ, rfl⟩ := hξ
  refine ⟨(γ.1 + h, γ.2), ?_, rfl⟩
  have h0 := transpose_mulVec_eq_zero_of_orthogonal (k := k) hh
  simp only [integratorPreimage, Set.mem_ofPred_eq, Matrix.mulVec_add, h0, add_zero] at hγ ⊢
  exact hγ

section Terminal

omit [Fintype S] [Fintype ρ] [Fintype N.complexes] in
/-- Terminality passes along directed reaction paths. -/
private theorem isTerminalComplex_of_reflTransGen {y y' : S → ℕ} (hy : IsTerminalComplex N y)
    (h : Relation.ReflTransGen N.Reacts y y') : IsTerminalComplex N y' :=
  fun y'' h' => (hy y'' (h.trans h')).trans h

omit [Fintype S] [Fintype ρ] [Fintype N.complexes] in
/-- From every complex a directed reaction path leads to a terminal complex; corollary of
`Digraph.exists_reachable_terminalComponent` on the reaction digraph of the complexes. -/
private theorem exists_reflTransGen_isTerminalComplex [Finite ρ] (c : N.complexes) :
    ∃ t, Relation.ReflTransGen N.Reacts c.1 t ∧ IsTerminalComplex N t := by
  let G : Digraph N.complexes := ⟨fun a b => N.Reacts a.1 b.1⟩
  -- Paths of `G` are reaction paths of the underlying vectors, and a reaction path that starts at
  -- a complex stays among the complexes.
  have hdown {a b : N.complexes} (h : Relation.ReflTransGen G.Adj a b) :
      Relation.ReflTransGen N.Reacts a.1 b.1 :=
    h.lift Subtype.val fun _ _ hab => hab
  have hup (a : N.complexes) {t : S → ℕ} (h : Relation.ReflTransGen N.Reacts a.1 t) :
      ∃ b : N.complexes, b.1 = t ∧ Relation.ReflTransGen G.Adj a b := by
    induction h with
    | refl => exact ⟨a, rfl, .refl⟩
    | tail _ hst ih =>
      obtain ⟨b, rfl, hab⟩ := ih
      exact ⟨⟨_, hst.right_mem⟩, rfl, hab.tail hst⟩
  obtain ⟨C, hC, v, hvC, hcv⟩ := G.exists_reachable_terminalComponent c
  -- Each vertex of the terminal component `C` reaches exactly the vertices of `C`.
  have hreach := ((Digraph.isTerminalComponent_iff G C).1 hC).2
  refine ⟨v.1, hdown hcv, fun t' ht' => ?_⟩
  obtain ⟨w, rfl, hvw⟩ := hup v ht'
  have hwC : w ∈ C := (hreach v hvC).subset hvw
  have hwv : v ∈ {u | Relation.ReflTransGen G.Adj w u} := (hreach w hwC).symm.subset hvC
  exact hdown hwv

/-! ### Copied helpers -/

-- Adapted from the private `sum_lap_finset` of `Domains.Biology.Biophysics.DeficiencyOneTheorem`,
-- here for the matrix `A(κ)`.
/-- The sum of `A(κ) w` over a set `P` of complexes, as a sum over the reactions. -/
private theorem sum_laplacian_mulVec (k : ρ → ℝ) (w : N.complexes → ℝ)
    (P : Finset N.complexes) :
    ∑ d ∈ P, (laplacian N k *ᵥ w) d = ∑ r, k r * w (srcC N r) *
      ((if prodC N r ∈ P then 1 else 0) - (if srcC N r ∈ P then 1 else 0)) := by
  classical
  rw [laplacian_mulVec]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [Pi.single_apply]

/-- With positive rate constants, a vector in the kernel of `A(κ)` is nonpositive at every
non-terminal complex. -/
private theorem nonpos_of_laplacian_mulVec_eq_zero {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {w : N.complexes → ℝ} (hw : laplacian N k *ᵥ w = 0) {c : N.complexes}
    (hc : ¬ IsTerminalComplex N c.1) : w c ≤ 0 := by
  -- Sum `A(κ) w` over the set `P` of non-terminal complexes where `w > 0`: every reaction
  -- contributes a nonpositive term, so each term vanishes and `P` is closed under reactions; a
  -- terminal complex reached from `c` would then lie in `P`. This is the support part of the
  -- source's Theorem B.1 (p. 19).
  classical
  by_contra hpos
  push Not at hpos
  set P : Finset N.complexes := univ.filter fun d => ¬ IsTerminalComplex N d.1 ∧ 0 < w d
    with hP
  have hmem : ∀ d, d ∈ P ↔ ¬ IsTerminalComplex N d.1 ∧ 0 < w d := by simp [hP]
  have hsum := sum_laplacian_mulVec k w P
  rw [hw] at hsum
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
  have hterm : ∀ r ∈ (univ : Finset ρ), k r * w (srcC N r) *
      ((if prodC N r ∈ P then 1 else 0) - (if srcC N r ∈ P then 1 else 0)) ≤ 0 := by
    intro r _
    have hkr := hk r
    by_cases hs : srcC N r ∈ P <;> by_cases ht : prodC N r ∈ P <;> simp only [hs, ht, ↓reduceIte]
    · simp
    · have := ((hmem _).1 hs).2
      nlinarith
    · have hnt : ¬ IsTerminalComplex N (srcC N r).1 := fun h =>
        ((hmem _).1 ht).1 (isTerminalComplex_of_reflTransGen h
          (Relation.ReflTransGen.single (ReactionNetwork.reacts_src_prod r)))
      have : w (srcC N r) ≤ 0 := by
        by_contra hlt
        exact hs ((hmem _).2 ⟨hnt, lt_of_not_ge hlt⟩)
      nlinarith
    · simp
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 hsum.symm
  have hclosed : ∀ r, srcC N r ∈ P → prodC N r ∈ P := by
    intro r hs
    by_contra ht
    have h0 := hzero r (mem_univ r)
    simp only [hs, ht, ↓reduceIte] at h0
    have := ((hmem _).1 hs).2
    have := hk r
    nlinarith
  have hpath : ∀ t, Relation.ReflTransGen N.Reacts c.1 t → ∃ d ∈ P, d.1 = t := by
    intro t ht
    induction ht with
    | refl => exact ⟨c, (hmem c).2 ⟨hc, hpos⟩, rfl⟩
    | tail _ hbt ih =>
      obtain ⟨d, hd, hdb⟩ := ih
      obtain ⟨r, hr1, hr2⟩ := hbt
      have hsrc : srcC N r = d := Subtype.ext (hr1.trans hdb.symm)
      exact ⟨prodC N r, hclosed r (hsrc ▸ hd), hr2⟩
  obtain ⟨t, hct, htt⟩ := exists_reflTransGen_isTerminalComplex (N := N) c
  obtain ⟨d, hd, rfl⟩ := hpath t hct
  exact ((hmem d).1 hd).1 htt

/-- With positive rate constants, a vector in the kernel of `A(κ)` vanishes at every
non-terminal complex. -/
private theorem eq_zero_of_laplacian_mulVec_eq_zero {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {w : N.complexes → ℝ} (hw : laplacian N k *ᵥ w = 0) {c : N.complexes}
    (hc : ¬ IsTerminalComplex N c.1) : w c = 0 := by
  have h1 := nonpos_of_laplacian_mulVec_eq_zero hk hw hc
  have h2 := nonpos_of_laplacian_mulVec_eq_zero hk (w := -w)
    (by rw [Matrix.mulVec_neg, hw, neg_zero]) hc
  rw [Pi.neg_apply, neg_nonpos] at h2
  exact le_antisymm h1 h2

omit [Fintype S] [Fintype ρ] [Fintype N.complexes] in
/-- The two complexes of a reaction lie in the same linkage class. -/
private theorem prodC_mem_supp {θ : N.linkageGraph.ConnectedComponent} {r : ρ}
    (hr : srcC N r ∈ θ.supp) : prodC N r ∈ θ.supp := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hr ⊢
  exact (ReactionNetwork.linkageClassOf_prod r).trans hr

/-- Maximum principle: a vector `u` with `A(κ)ᵀ u = 0` that is maximal over a linkage class at
`d₀` keeps the value `u d₀` at every complex reachable from `d₀`. -/
private theorem exists_eq_of_isMax {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {u : N.complexes → ℝ}
    (hu : (laplacian N k)ᵀ *ᵥ u = 0) {θ : N.linkageGraph.ConnectedComponent}
    {d₀ : N.complexes} (hd₀ : d₀ ∈ θ.supp) (hmax : ∀ d ∈ θ.supp, u d ≤ u d₀) {t : S → ℕ}
    (ht : Relation.ReflTransGen N.Reacts d₀.1 t) : ∃ d ∈ θ.supp, d.1 = t ∧ u d = u d₀ := by
  induction ht with
  | refl => exact ⟨d₀, hd₀, rfl, rfl⟩
  | tail _ hbt ih =>
    obtain ⟨d, hd, hdb, hud⟩ := ih
    obtain ⟨r, hr1, hr2⟩ := hbt
    have hsrc : srcC N r = d := Subtype.ext (hr1.trans hdb.symm)
    have hharm := congrFun hu d
    rw [laplacian_transpose_mulVec_apply, Pi.zero_apply] at hharm
    have hle : ∀ r' ∈ (univ : Finset ρ),
        (if srcC N r' = d then k r' * (u (prodC N r') - u d) else 0) ≤ 0 := by
      intro r' _
      split_ifs with h'
      · have := hmax _ (prodC_mem_supp (h' ▸ hd))
        have := hk r'
        nlinarith
      · exact le_rfl
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hharm r (mem_univ r)
    simp only [hsrc, ↓reduceIte] at h0
    have hkr := (hk r).ne'
    have hpr : u (prodC N r) = u d := by
      have := (mul_eq_zero.1 h0).resolve_left hkr
      linarith
    exact ⟨prodC N r, prodC_mem_supp (hsrc ▸ hd), hr2, hpr.trans hud⟩

/-- With positive rate constants and one terminal strong linkage class in each linkage class, a
vector `u` with `A(κ)ᵀ u = 0` takes equal values at the two complexes of every reaction. -/
private theorem eq_of_transpose_mulVec_eq_zero {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    (hT : OneTerminalClassPerLinkageClass N) {u : N.complexes → ℝ}
    (hu : (laplacian N k)ᵀ *ᵥ u = 0) (r : ρ) : u (prodC N r) = u (srcC N r) := by
  -- Maximum principle on the linkage class of the reaction: `u` keeps its maximum and its minimum
  -- along the paths to the class's terminal complexes, which are joined by directed paths, so the
  -- maximum equals the minimum. The source proves (C.7) by counting dimensions instead, using its
  -- Theorem B.1 together with Theorem B.2 (p. 21).
  classical
  set θ := N.linkageGraph.connectedComponentMk (srcC N r) with hθ
  set L : Finset N.complexes := univ.filter fun d => d ∈ θ.supp with hL
  have hmemL : ∀ d, d ∈ L ↔ d ∈ θ.supp := by simp [hL]
  have hsrcθ : srcC N r ∈ θ.supp := SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.2 rfl
  have hprodθ : prodC N r ∈ θ.supp := prodC_mem_supp hsrcθ
  have hne : L.Nonempty := ⟨_, (hmemL _).2 hsrcθ⟩
  obtain ⟨c₁, hc₁, hmax⟩ := Finset.exists_max_image L u hne
  obtain ⟨c₂, hc₂, hmin⟩ := Finset.exists_max_image L (fun d => -u d) hne
  have hc₁θ := (hmemL _).1 hc₁
  have hc₂θ := (hmemL _).1 hc₂
  have hmax' : ∀ d ∈ θ.supp, u d ≤ u c₁ := fun d hd => hmax d ((hmemL _).2 hd)
  have hmin' : ∀ d ∈ θ.supp, (-u) d ≤ (-u) c₂ := fun d hd => hmin d ((hmemL _).2 hd)
  have hu' : (laplacian N k)ᵀ *ᵥ (-u) = 0 := by rw [Matrix.mulVec_neg, hu, neg_zero]
  obtain ⟨t₁, h₁t, ht₁⟩ := exists_reflTransGen_isTerminalComplex (N := N) c₁
  obtain ⟨t₂, h₂t, ht₂⟩ := exists_reflTransGen_isTerminalComplex (N := N) c₂
  obtain ⟨d₁, hd₁, rfl, -⟩ := exists_eq_of_isMax hk hu hc₁θ hmax' h₁t
  obtain ⟨d₂, hd₂, rfl, hud₂⟩ := exists_eq_of_isMax hk hu' hc₂θ hmin' h₂t
  have h12 := (hT θ).2 d₁ hd₁ d₂ hd₂ ht₁ ht₂
  obtain ⟨d, -, hdd₂, hud⟩ := exists_eq_of_isMax hk hu hc₁θ hmax' (h₁t.trans h12)
  have hdeq : d = d₂ := Subtype.ext hdd₂
  subst hdeq
  have hmm : u c₁ = u c₂ := by
    simp only [Pi.neg_apply, neg_inj] at hud₂
    rw [← hud, hud₂]
  have hp1 := hmax' _ hprodθ
  have hs1 := hmax' _ hsrcθ
  have hp2 := hmin' _ hprodθ
  have hs2 := hmin' _ hsrcθ
  simp only [Pi.neg_apply, neg_le_neg_iff] at hp2 hs2
  linarith

end Terminal

/-- **The kernel of $A(\kappa)^\top Y^\top$.** Let a reaction network have finitely many species
$S$ and finitely many reactions, reaction $r$ going from its source complex $y_r$ to its product
complex $y'_r$ with a positive rate constant $\kappa_r$, and let $C$ be its set of complexes. Let
$Y$ be its complex matrix, with rows indexed by $S$ and the column at $z \in C$ equal to $z$, and
let $A(\kappa)$ be its Laplacian, with rows and columns indexed by $C$, whose entry in row $z'$
and column $z \neq z'$ is the total rate constant of the reactions from $z$ to $z'$ and whose
diagonal entry at $z$ is minus the total rate constant of the reactions from $z$ to other
complexes. Call a complex terminal when every complex reached from it along a directed path of
reactions has a directed path of reactions back to it, and call linkage classes the connected
components of the undirected graph on $C$ in which two distinct complexes are adjacent when a
reaction goes from one to the other. Suppose every linkage class contains a terminal complex and
any two terminal complexes of one linkage class are joined by a directed path of reactions, that
is, every linkage class contains exactly one terminal strong linkage class. Then for
$h \in \mathbb{R}^S$, $A(\kappa)^\top Y^\top h = 0$ if and only if $\langle h, v \rangle = 0$
for every $v$ in the stoichiometric subspace $\mathcal S$, the span of the reaction vectors
$y'_r - y_r$.

Source: [D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
Concentration Robust systems with resilience to dynamical concentration disturbances* (§C,
Proposition C.2, (C.7), p. 20)][cappelletti2019hidden], which states it there for nonnegative rate
constants that are positive exactly on the reactions, inside a proposition that also assumes
$\hat\Gamma_{ij}(\kappa)$ non-empty for two distinct complexes $y_i$, $y_j$. -/
theorem laplacian_transpose_mulVec_eq_zero_iff (hk : ∀ r, 0 < k r)
    (hT : OneTerminalClassPerLinkageClass N) (h : S → ℝ) :
    (laplacian N k)ᵀ *ᵥ ((complexMatrix N)ᵀ *ᵥ h) = 0 ↔
      ∀ v ∈ N.stoichiometricSubspace, h ⬝ᵥ v = 0 := by
  refine ⟨fun hh v hv => ?_, transpose_mulVec_eq_zero_of_orthogonal⟩
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, rfl⟩ := hv
    have := eq_of_transpose_mulVec_eq_zero hk hT hh r
    rw [complexMatrix_transpose_mulVec_apply, complexMatrix_transpose_mulVec_apply] at this
    simp only [dotProduct, prodC, srcC] at this ⊢
    rw [← sub_eq_zero] at this
    rw [← this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  | zero => exact dotProduct_zero h
  | add u w _ _ hu hw => rw [dotProduct_add, hu, hw, add_zero]
  | smul a u _ hu => rw [dotProduct_smul, hu, smul_zero]

/-- **$\hat\Gamma_{ij}(\kappa)$ as a translate of $\mathcal S^\perp$.** Let a reaction network have
finitely many species $S$ and finitely many reactions, reaction $r$ going from its source complex
$y_r$ to its product complex $y'_r$ with a positive rate constant $\kappa_r$, and let $C$ be its
set of complexes. Let $Y$ be its complex matrix, with rows indexed by $S$ and the column at
$z \in C$ equal to $z$, and let $A(\kappa)$ be its Laplacian, with rows and columns indexed by
$C$, whose entry in row $z'$ and column $z \neq z'$ is the total rate constant of the reactions
from $z$ to $z'$ and whose diagonal entry at $z$ is minus the total rate constant of the reactions
from $z$ to other complexes. Let $y_i, y_j \in C$, let $e_z$ be the unit vector of
$\mathbb{R}^C$ at $z$, and let $\hat\Gamma_{ij}(\kappa)$ be the set of $\hat\gamma \in \mathbb{R}^S$
for which some $q \in \mathbb{R}$ satisfies $A(\kappa)^\top Y^\top \hat\gamma + q\, e_i = e_j$.
Call a complex terminal when every complex reached from it along a directed path of reactions has
a directed path of reactions back to it, and call linkage classes the connected components of the
undirected graph on $C$ in which two distinct complexes are adjacent when a reaction goes from one
to the other. Suppose every linkage class contains a terminal complex and any two terminal
complexes of one linkage class are joined by a directed path of reactions, that is, each of the
linkage classes contains exactly one terminal strong linkage class. Suppose also that some steady
state $c \in \mathbb{R}^S$, a real state at which the mass-action vector field
$\sum_r \kappa_r \, c^{y_r} (y'_r - y_r)$ vanishes, has $c^{y_i} \neq 0$, where
$c^{y} = \prod_s c_s^{y_s}$ with $0^0 = 1$. Then for every $\hat\gamma \in \hat\Gamma_{ij}(\kappa)$,

$$
\hat\Gamma_{ij}(\kappa) = \{\hat\gamma + h : h \in \mathcal S^\perp\},
$$

where $\mathcal S^\perp$ is the set of $h \in \mathbb{R}^S$ with $\langle h, v \rangle = 0$ for
every $v$ in the stoichiometric subspace $\mathcal S$, the span of the reaction vectors
$y'_r - y_r$.

Source: [D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
Concentration Robust systems with resilience to dynamical concentration disturbances* (§C,
Proposition C.2, (C.6) and (C.7), p. 20)][cappelletti2019hidden], which states it there for
$i \neq j$ and a steady state in the nonnegative orthant with $c^{y_i} > 0$. -/
theorem integratorWeights_eq (hk : ∀ r, 0 < k r) (hT : OneTerminalClassPerLinkageClass N)
    {c : S → ℝ} (hc : N.massActionField k c = 0) (hci : monomialVector N c i ≠ 0)
    {ξ : S → ℝ} (hξ : ξ ∈ integratorWeights N k i j) :
    integratorWeights N k i j =
      {β | ∃ h, (∀ v ∈ N.stoichiometricSubspace, h ⬝ᵥ v = 0) ∧ β = ξ + h} := by
  ext β
  refine ⟨fun hβ => ⟨β - ξ, ?_, (add_sub_cancel ξ β).symm⟩, ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := hβ
    obtain ⟨γ', hγ', rfl⟩ := hξ
    have e : γ.2 = γ'.2 :=
      (monomialRatio_eq_of_mem_integratorPreimage hγ hc hci).symm.trans
        (monomialRatio_eq_of_mem_integratorPreimage hγ' hc hci)
    rw [← laplacian_transpose_mulVec_eq_zero_iff hk hT, Matrix.mulVec_sub, Matrix.mulVec_sub,
      eq_sub_of_add_eq hγ, eq_sub_of_add_eq hγ', e, sub_self]
  · rintro ⟨h, hh, rfl⟩
    exact add_mem_integratorWeights hξ hh

/-- A vector orthogonal to the kernel of a real matrix lies in the range of its transpose. -/
private theorem exists_transpose_mulVec_eq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) {v : n → ℝ} (hv : ∀ w, M *ᵥ w = 0 → v ⬝ᵥ w = 0) : ∃ b, Mᵀ *ᵥ b = v := by
  classical
  have hmem : WithLp.toLp 2 v ∈ (LinearMap.ker (Matrix.toEuclideanLin M))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.toLpLin_apply] at hw
    have hw' : M *ᵥ WithLp.ofLp w = 0 := by simpa using congrArg WithLp.ofLp hw
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa using hv _ hw'
  rw [LinearMap.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hmem
  obtain ⟨b, hb⟩ := hmem
  refine ⟨WithLp.ofLp b, ?_⟩
  have := congrArg WithLp.ofLp hb
  simpa [Matrix.toLpLin_apply, Matrix.conjTranspose_eq_transpose_of_trivial] using this

/-- **$\hat\Gamma_{ij}(\kappa)$ is non-empty in deficiency at most one.** Let a reaction network
have finitely many species $S$ and finitely many reactions, reaction $r$ going from its source
complex $y_r$ to its product complex $y'_r$ with a positive rate constant $\kappa_r$, and let $C$
be its set of complexes. Let $Y$ be its complex matrix, with rows indexed by $S$ and the column at
$z \in C$ equal to $z$, and let $A(\kappa)$ be its Laplacian, with rows and columns indexed by
$C$, whose entry in row $z'$ and column $z \neq z'$ is the total rate constant of the reactions
from $z$ to $z'$ and whose diagonal entry at $z$ is minus the total rate constant of the reactions
from $z$ to other complexes. Let $y_i, y_j \in C$, let $e_z$ be the unit vector of
$\mathbb{R}^C$ at $z$, and let $\hat\Gamma_{ij}(\kappa)$ be the set of $\hat\gamma \in \mathbb{R}^S$
for which some $q \in \mathbb{R}$ satisfies $A(\kappa)^\top Y^\top \hat\gamma + q\, e_i = e_j$.
Call a complex terminal when every complex reached from it along a directed path of reactions has
a directed path of reactions back to it, and let the deficiency be
$\delta = m - \ell - \dim \mathcal S$, where $m$ is the number of complexes, $\ell$ is the
number of linkage classes (the connected components of the undirected graph on $C$ in which two
distinct complexes are adjacent when a reaction goes from one to the other) and $\mathcal S$ is
the stoichiometric subspace, the span of the reaction vectors $y'_r - y_r$. Suppose
$\delta \leq 1$, neither $y_i$ nor $y_j$ is terminal, and some steady state $c \in \mathbb{R}^S$,
a real state at which the mass-action vector field $\sum_r \kappa_r \, c^{y_r} (y'_r - y_r)$
vanishes, has $c^{y_i} \neq 0$, where $c^{y} = \prod_s c_s^{y_s}$ with $0^0 = 1$. Then
$\hat\Gamma_{ij}(\kappa)$ is non-empty.

Source: [D. Cappelletti, A. Gupta and M. Khammash, *A hidden integral structure endows Absolute
Concentration Robust systems with resilience to dynamical concentration disturbances* (§D.1,
Theorem D.1, pp. 22–23)][cappelletti2019hidden], which states it there for two distinct
complexes $y_i$, $y_j$, deficiency $\delta = 1$ and a steady state in the nonnegative orthant. -/
theorem integratorWeights_nonempty (hk : ∀ r, 0 < k r) (hi : ¬ IsTerminalComplex N i.1)
    (hj : ¬ IsTerminalComplex N j.1) (hδ : N.deficiency ≤ 1) {c : S → ℝ}
    (hc : N.massActionField k c = 0) (hci : monomialVector N c i ≠ 0) :
    (integratorWeights N k i j).Nonempty := by
  -- As in the source's proof of Theorem D.1: `ker Y ∩ span {e_{y'_r} - e_{y_r}}` has dimension
  -- the deficiency (`card_sub_card_sub_finrank_eq_finrank_ker_inf`), so at most one, and it holds
  -- `A(κ) Λ(c) ≠ 0`; kernel vectors of `A(κ)` vanish at `y_i` and `y_j`, so `e_j - q e_i` with
  -- `q = c^{y_j} / c^{y_i}` pairs to zero with every vector of `ker (Y A(κ))` and lies in the range
  -- of its transpose.
  classical
  set Δ : Submodule ℝ (N.complexes → ℝ) := Submodule.span ℝ (Set.range fun r =>
    (Pi.single (prodC N r) 1 - Pi.single (srcC N r) 1 : N.complexes → ℝ)) with hΔ
  have hdim : Module.finrank ℝ ↥(LinearMap.ker (complexMatrix N).mulVecLin ⊓ Δ) ≤ 1 := by
    have key := N.card_sub_card_sub_finrank_eq_finrank_ker_inf (K := N.complexes) Subtype.val
      (srcC N) (prodC N) (fun _ => rfl) (fun _ => rfl) N.linkageGraph (fun c c' => by
        simp only [ReactionNetwork.linkageGraph_adj, ReactionNetwork.Reacts, srcC, prodC,
          Subtype.ext_iff, ← exists_or])
    have hdef : N.deficiency = (Fintype.card N.complexes : ℤ) -
        Nat.card N.linkageGraph.ConnectedComponent - Module.finrank ℝ N.stoichiometricSubspace := by
      rw [ReactionNetwork.deficiency, ReactionNetwork.numLinkageClasses, Nat.card_eq_fintype_card]
    have h2 : ((Module.finrank ℝ ↥(LinearMap.ker (complexMatrix N).mulVecLin ⊓ Δ) : ℕ) : ℤ) =
        N.deficiency := by
      rw [hdef, key]
      rfl
    have : (Module.finrank ℝ ↥(LinearMap.ker (complexMatrix N).mulVecLin ⊓ Δ) : ℤ) ≤ 1 :=
      h2 ▸ hδ
    exact_mod_cast this
  have hAΔ : ∀ z, laplacian N k *ᵥ z ∈ Δ := fun z => by
    rw [laplacian_mulVec]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hAΛ : laplacian N k *ᵥ monomialVector N c ≠ 0 := fun h =>
    hci (eq_zero_of_laplacian_mulVec_eq_zero hk h hi)
  have hYAΛ : complexMatrix N *ᵥ (laplacian N k *ᵥ monomialVector N c) = 0 := by
    rw [complexMatrix_mulVec_laplacian_mulVec]
    exact hc
  set q := monomialVector N c j / monomialVector N c i with hq
  have hv : ∀ w, (complexMatrix N * laplacian N k) *ᵥ w = 0 →
      (Pi.single j 1 - q • Pi.single i 1 : N.complexes → ℝ) ⬝ᵥ w = 0 := by
    intro w hw
    rw [← Matrix.mulVec_mulVec] at hw
    have hmemw : laplacian N k *ᵥ w ∈ LinearMap.ker (complexMatrix N).mulVecLin ⊓ Δ :=
      ⟨by simpa using hw, hAΔ w⟩
    have hmemΛ : laplacian N k *ᵥ monomialVector N c ∈
        LinearMap.ker (complexMatrix N).mulVecLin ⊓ Δ := ⟨by simpa using hYAΛ, hAΔ _⟩
    obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.1 hdim
    obtain ⟨a, ha⟩ := hv₀ ⟨_, hmemΛ⟩
    obtain ⟨b, hb⟩ := hv₀ ⟨_, hmemw⟩
    have ha' : laplacian N k *ᵥ monomialVector N c = a • (v₀ : N.complexes → ℝ) :=
      (congrArg Subtype.val ha).symm
    have hb' : laplacian N k *ᵥ w = b • (v₀ : N.complexes → ℝ) := (congrArg Subtype.val hb).symm
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hAΛ (by rw [ha', zero_smul])
    have hker : laplacian N k *ᵥ (w - (b / a) • monomialVector N c) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ha', hb', smul_smul, div_mul_cancel₀ _ ha0,
        sub_self]
    have hwi := eq_zero_of_laplacian_mulVec_eq_zero hk hker hi
    have hwj := eq_zero_of_laplacian_mulVec_eq_zero hk hker hj
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hwi hwj
    rw [sub_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul,
      smul_eq_mul, hwi, hwj, hq]
    field_simp
    ring
  obtain ⟨β, hβ⟩ := exists_transpose_mulVec_eq _ hv
  refine ⟨β, (β, q), ?_, rfl⟩
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at hβ
  change (laplacian N k)ᵀ *ᵥ ((complexMatrix N)ᵀ *ᵥ β) + q • Pi.single i 1 = Pi.single j 1
  rw [hβ, sub_add_cancel]

end Basic

section Example

/-- **Two separate autocatalytic reactions.** Consider a reaction network with two species $X_0$
and $X_1$ and two reactions, $X_0 \to 2X_0$ with a real rate constant $\kappa_0$ and
$X_1 \to 2X_1$ with a real rate constant $\kappa_1 \neq 0$. Its complexes, the sources and
products of the reactions, are $X_0$, $2X_0$, $X_1$ and $2X_1$. Let $Y$ be its complex matrix, with
rows indexed by the species and the column at a complex $z$ equal to $z$; let $A(\kappa)$ be its
Laplacian, with rows and columns indexed by the complexes, whose entry in row $z'$ and column
$z \neq z'$ is the total rate constant of the reactions from $z$ to $z'$ and whose diagonal entry
at $z$ is minus the total rate constant of the reactions from $z$ to other complexes; let $e_z$ be
the unit vector at the complex $z$; let $f(x) = \sum_r \kappa_r \, x^{y_r} (y'_r - y_r)$ be the
mass-action vector field, where reaction $r$ goes from $y_r$ to $y'_r$ and
$x^z = x_0^{z_0} x_1^{z_1}$ with $0^0 = 1$; let $y_i = X_0$ and $y_j = X_1$; and let
$\hat\Gamma_{ij}(\kappa)$ be the set of $\hat\gamma \in \mathbb{R}^2$ for which some
$q \in \mathbb{R}$ satisfies $A(\kappa)^\top Y^\top \hat\gamma + q\, e_i = e_j$. Then the two pairs
$(\hat\gamma, q) = ((0, 1/\kappa_1), 0)$ and $(\hat\gamma, q) = ((1, 1/\kappa_1), -\kappa_0)$ both
satisfy that equation, the vector $(1, 1/\kappa_1)$ lies in $\hat\Gamma_{ij}(\kappa)$, and at every
real state $x$

$$
\langle (1, 1/\kappa_1), f(x) \rangle = \kappa_0 x_0 + x_1 .
$$

Source: the ATLAS roadmap page *Linear constrained integrators of mass-action systems with absolute
concentration robustness* (Theorem, item 1, its example of two reactions), for the pairs
$(\hat\gamma, q)$ that satisfy the equation $A(\kappa)^\top Y^\top \hat\gamma + q\, e_i = e_j$,
which form the set $\Gamma_{ij}(\kappa)$ of [D. Cappelletti, A. Gupta and M. Khammash, *A hidden
integral structure endows Absolute Concentration Robust systems with resilience to dynamical
concentration disturbances* (§4.2, (7), p. 6)][cappelletti2019hidden], defined there for nonnegative
rate constants that are positive exactly on the reactions. -/
theorem mem_integratorPreimage_autocatalyticPair {N : ReactionNetwork (Fin 2) (Fin 2)}
    [Fintype N.complexes] (hsrc : N.src = ![![1, 0], ![0, 1]])
    (hprod : N.prod = ![![2, 0], ![0, 2]]) {i j : N.complexes} (hi : i.1 = ![1, 0])
    (hj : j.1 = ![0, 1]) {κ : Fin 2 → ℝ} (hκ : κ 1 ≠ 0) :
    (![0, 1 / κ 1], 0) ∈ integratorPreimage N κ i j ∧
      (![1, 1 / κ 1], -κ 0) ∈ integratorPreimage N κ i j ∧
      ![1, 1 / κ 1] ∈ integratorWeights N κ i j ∧
      ∀ x : Fin 2 → ℝ, ![1, 1 / κ 1] ⬝ᵥ N.massActionField κ x = κ 0 * x 0 + x 1 := by
  -- Both pairs are instances of `(a, 1 / κ₁)` with last coordinate `-κ₀ a`, checked at each of the
  -- four complexes; the pairing identity then gives the last claim.
  have key : ∀ a : ℝ, (![a, 1 / κ 1], -(κ 0 * a)) ∈ integratorPreimage N κ i j := by
    intro a
    obtain ⟨src, prod⟩ := N
    dsimp only at hsrc hprod
    subst hsrc hprod
    funext c
    obtain ⟨c, hc⟩ := c
    rw [Pi.add_apply, Pi.smul_apply, laplacian_transpose_mulVec_apply, Pi.single_apply,
      Pi.single_apply, smul_eq_mul]
    rcases ReactionNetwork.mem_complexes.1 hc with ⟨r, hr | hr⟩ <;> fin_cases r <;> subst hr <;>
      simp [Fin.sum_univ_two, srcC, prodC, complexMatrix_transpose_mulVec_apply,
        Subtype.ext_iff, hi, hj, funext_iff, Fin.forall_fin_two] <;>
      field_simp <;> ring
  have h1 := key 1
  rw [mul_one] at h1
  refine ⟨by simpa using key 0, h1, ⟨_, h1, rfl⟩, fun x => ?_⟩
  rw [dotProduct_massActionField_of_mem_integratorPreimage h1]
  simp [monomialVector, hi, hj, Fin.prod_univ_two]
  ring

end Example

end Domains.Biology.Dynamics.ACRLinearIntegrators
