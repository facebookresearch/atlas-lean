/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.RealExponent
public import MathlibExt.LinearAlgebra.Matrix.HurwitzUnstable
public import MathlibExt.LinearAlgebra.Matrix.Irreducible
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Unstable cores of Child-Selection matrices

A chemical reaction network on the species $M$ with reactions $E$ has nonnegative real reactant
coefficients $s^j_m$, product coefficients $\tilde s^j_m$ and stoichiometric matrix
$S_{mj} = \tilde s^j_m - s^j_m$; concentrations evolve by $\dot x = S r(x)$ for a kinetic model
$r$. A $k$-Child-Selection triple pairs $k$ species bijectively with $k$ reactions of which they are
reactants, and its Child-Selection matrix is the corresponding $k \times k$ submatrix of $S$ with
the columns in the order of the species. This module defines these notions, kinetic models,
parameter-rich kinetic models, unstable cores and unstable-positive and unstable-negative
feedbacks after [Vassena and Stadler][vassena2023unstable], and proves their elementary properties:
Michaelis–Menten (for nonnegative reactant coefficients) and generalized mass-action kinetics are
kinetic models, parameter-rich on consistent networks; the determinant of a Child-Selection
matrix; the irreducibility of unstable cores; the real positive eigenvalues of feedbacks; and the
instability of the elementary Cauchy–Binet components of unstable-positive feedbacks.

## Main definitions

* `stoichiometricMatrix`, `IsConsistent`: the stoichiometric matrix, and networks with a strictly
  positive kernel vector.
* `reactivity`, `IsKineticModel`, `jacobian`, `AdmitsInstability`, `IsReactivityPattern`,
  `IsParameterRich`: reactivity matrices, kinetic models, Jacobians, instability, and parameter
  richness.
* `michaelisMenten`, `generalizedMassAction`: two parametrized kinetic models.
* `ChildSelection`, `ChildSelection.matrix`, `ChildSelection.component`: Child-Selection triples,
  their matrices and their elementary Cauchy–Binet components; with linear orders on the species
  and the reactions, `ChildSelection.stoichiometricSubmatrix` and `ChildSelection.permutation`.
* `ChildSelection.IsUnstableCore`, `ChildSelection.IsDUnstableCore`,
  `ChildSelection.IsUnstablePositiveFeedback`, `ChildSelection.IsUnstableNegativeFeedback`.

## Main results

* `isKineticModel_michaelisMenten`, `isKineticModel_generalizedMassAction`,
  `isParameterRich_michaelisMenten`, `isParameterRich_generalizedMassAction`: both kinetics are
  kinetic models (with differentiability on the positive orthant) and parameter-rich on consistent
  networks, Michaelis–Menten kinetics for nonnegative reactant coefficients.
* `ChildSelection.det_matrix`: $\det S[\boldsymbol\kappa] = \operatorname{sgn}(J)
  \det S[\kappa, E_\kappa]$.
* `ChildSelection.IsUnstableCore.isSupportIrreducible`: unstable cores are irreducible.
* `ChildSelection.IsUnstablePositiveFeedback.existsUnique_pos_mem_spectrum`,
  `ChildSelection.IsUnstableNegativeFeedback.not_pos_mem_spectrum`: an unstable-positive feedback
  has exactly one real positive eigenvalue, and an unstable-negative feedback has none;
  `ChildSelection.IsUnstableCore.rootMultiplicity_eq_one`: these eigenvalues are simple.
* `ChildSelection.IsUnstablePositiveFeedback.neg_one_pow_mul_det_component_pos`,
  `ChildSelection.IsUnstablePositiveFeedback.isHurwitzUnstable_component`: for reactivities with
  $R_{J(m) m} > 0$, the elementary Cauchy–Binet component of an unstable-positive feedback has
  determinant of sign $(-1)^{k-1}$ and is Hurwitz-unstable.

## Implementation notes

Networks are `MathlibExt.Biology.Dynamics.RealExponentNetwork`s, with real coefficients; the
results that need the source's nonnegativity of the coefficients take it as a hypothesis. A
Child-Selection triple is a set $\kappa$ of species with an injective map from $\kappa$ to the
reactions; its reaction set is the image. Partial derivatives are derivatives along coordinate
lines (`reactivity`). Kinetic models are asked to be differentiable on the positive orthant.
Hurwitz and D-instability are `Matrix.IsHurwitzUnstable` and `Matrix.IsDUnstable`.

## References

* [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
  reaction networks*][vassena2023unstable]
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ChildSelectionUnstableCores

open MathlibExt.Biology.Dynamics (RealExponentNetwork)
open MetaMathlibExt.Matrix (IsSupportIrreducible isSupportIrreducible_iff_cut)
open Matrix (IsHurwitzUnstable IsDUnstable)
open Polynomial Finset

variable {M E : Type*}

/-! ### Reaction networks and kinetic models -/

section Networks

/-- **The stoichiometric matrix.** The $M \times E$ matrix $S_{mj} = \tilde s^j_m - s^j_m$ of a
reaction network with real reactant coefficients $s^j_m$ and product coefficients $\tilde s^j_m$:
its column $j$ is the reaction vector of $j$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (§2, equation (2), p. 5)][vassena2023unstable], where the coefficients are
nonnegative (§2, p. 4). -/
def stoichiometricMatrix (N : RealExponentNetwork M E) : Matrix M E ℝ :=
  Matrix.of fun m j => N.reactionVector j m

/-- **Consistent networks.** A reaction network is *consistent* if its stoichiometric matrix has
a kernel vector all of whose entries are positive.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (§2, p. 5)][vassena2023unstable]. -/
def IsConsistent [Fintype E] (N : RealExponentNetwork M E) : Prop :=
  ∃ v : E → ℝ, (∀ j, 0 < v j) ∧ (stoichiometricMatrix N).mulVec v = 0

/-- **Reactivity matrices.** For rate functions $r$ and concentrations $x$, the $E \times M$
matrix of partial derivatives $R_{jm} = \partial r_j / \partial x_m (x)$, each taken along the
coordinate line of $x_m$ through $x$, with the value $0$ where that derivative does not exist.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (equation (4), p. 5)][vassena2023unstable]. -/
noncomputable def reactivity [DecidableEq M] (r : (M → ℝ) → E → ℝ) (x : M → ℝ) :
    Matrix E M ℝ :=
  fun j m => deriv (fun t => r (Function.update x m t) j) (x m)

/-- **Kinetic models.** A family $r(x; p)$ of rate functions, depending on parameters $p$, is a
*kinetic model* for a reaction network if, for every $p$: $r(\cdot; p)$ is differentiable on the
positive orthant; $r_j(x; p) \ge 0$ for $x \ge 0$; $r_j(x; p) > 0$ implies $x_m > 0$ for every
reactant $m$ of $j$ (every $m$ with $s^j_m > 0$); on the nonnegative orthant, $r_j$ depends only on
the concentrations of the reactants of $j$; and $\partial r_j / \partial x_m > 0$ at every
$x > 0$ for every reactant $m$ of $j$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 1 and the paragraph before it, p. 5, and the parametric kinetic
models of p. 6)][vassena2023unstable]. Definition 1 asks differentiability on the nonnegative
orthant; it is asked here on the positive orthant only. Its third condition, that
$\partial r_j / \partial x_m$ vanishes when $m$ is not a reactant of $j$, is stated here in the
form of that paragraph: the rate depends only on the concentrations of the reactants. -/
def IsKineticModel [DecidableEq M] {P : Type*} (N : RealExponentNetwork M E)
    (r : P → (M → ℝ) → E → ℝ) : Prop :=
  ∀ p, DifferentiableOn ℝ (r p) {x | ∀ m, 0 < x m} ∧
    (∀ x, 0 ≤ x → ∀ j, 0 ≤ r p x j) ∧
    (∀ x, 0 ≤ x → ∀ j, 0 < r p x j → ∀ m, 0 < N.src j m → 0 < x m) ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ j, (∀ m, 0 < N.src j m → x m = y m) → r p x j = r p y j) ∧
    ∀ x, (∀ m, 0 < x m) → ∀ j m, 0 < N.src j m → 0 < reactivity (r p) x j m

/-- **Jacobian matrices.** For rate functions $r$, the matrix $G(x) = S R(x)$, with $S$ the
stoichiometric matrix and $R(x)$ the reactivity matrix: the Jacobian of the vector field
$x \mapsto S r(x)$ where $r$ is differentiable.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (equation (5), p. 6)][vassena2023unstable]. -/
noncomputable def jacobian [Fintype E] [DecidableEq M] (N : RealExponentNetwork M E)
    (r : (M → ℝ) → E → ℝ) (x : M → ℝ) : Matrix M M ℝ :=
  stoichiometricMatrix N * reactivity r x

/-- **Networks that admit instability.** A reaction network with rate functions $r(x; p)$
*admits instability* if for some parameters $p$ there is a positive equilibrium $\bar x$ of
$\dot x = S r(x; p)$ whose Jacobian $G(\bar x)$ is Hurwitz-unstable.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 2, p. 6)][vassena2023unstable], where $r$ is a kinetic model. -/
def AdmitsInstability [Fintype M] [Fintype E] [DecidableEq M] {P : Type*}
    (N : RealExponentNetwork M E) (r : P → (M → ℝ) → E → ℝ) : Prop :=
  ∃ p x, (∀ m, 0 < x m) ∧ (stoichiometricMatrix N).mulVec (r p x) = 0 ∧
    (jacobian N (r p) x).IsHurwitzUnstable

/-- **Reactivity patterns.** An $E \times M$ matrix $R$ has the *reactivity pattern* of a reaction
network if $R_{jm} > 0$ when $m$ is a reactant of $j$ ($s^j_m > 0$) and $R_{jm} = 0$ otherwise.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 3, p. 6)][vassena2023unstable]. -/
def IsReactivityPattern (N : RealExponentNetwork M E) (R : Matrix E M ℝ) : Prop :=
  ∀ j m, (0 < N.src j m → 0 < R j m) ∧ (¬ 0 < N.src j m → R j m = 0)

/-- **Parameter-rich rate functions.** A family $r(x; p)$ of rate functions is *parameter-rich*
for a reaction network if for every positive concentration vector $\bar x$ and every matrix $R$ with
the reactivity pattern of the network there are parameters $p$ for which $\bar x$ is an equilibrium
of $\dot x = S r(x; p)$ and $R$ is the reactivity matrix of $r(\cdot; p)$ at $\bar x$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 3 and the paragraph after it, p. 6)][vassena2023unstable], where
parameter richness is defined for kinetic models. -/
def IsParameterRich [Fintype E] [DecidableEq M] {P : Type*} (N : RealExponentNetwork M E)
    (r : P → (M → ℝ) → E → ℝ) : Prop :=
  ∀ x : M → ℝ, (∀ m, 0 < x m) → ∀ R : Matrix E M ℝ, IsReactivityPattern N R →
    ∃ p, (stoichiometricMatrix N).mulVec (r p x) = 0 ∧ reactivity (r p) x = R

/-- **Parameters of Michaelis–Menten kinetics.** Rate constants $a_j > 0$ and constants
$b_{jm} \ge 0$.

Source: introduced here, for the parameters $a_j$ and $b_{jm}$ of Michaelis–Menten kinetics in
[N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical reaction
networks* (equation (7), p. 6)][vassena2023unstable], whose proof of Lemma 5 (Supplementary
Material, p. 23) chooses positive values of both. -/
structure MichaelisMentenParams (M E : Type*) where
  /-- The rate constants $a_j$. -/
  a : E → ℝ
  /-- The constants $b_{jm}$. -/
  b : E → M → ℝ
  /-- The rate constants are positive. -/
  a_pos : ∀ j, 0 < a j
  /-- The constants $b_{jm}$ are nonnegative. -/
  b_nonneg : ∀ j m, 0 ≤ b j m

/-- **Michaelis–Menten kinetics.** The rates

$$r_j(x) = a_j \prod_{m \in M} \left(\frac{x_m}{1 + b_{jm} x_m}\right)^{s^j_m},$$

with $s^j_m$ the reactant coefficients and real powers, meant for nonnegative concentrations
$x$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (equation (7), p. 6)][vassena2023unstable]. -/
noncomputable def michaelisMenten [Fintype M] (N : RealExponentNetwork M E)
    (q : MichaelisMentenParams M E) (x : M → ℝ) (j : E) : ℝ :=
  q.a j * ∏ m, (x m / (1 + q.b j m * x m)) ^ N.src j m

/-- **Parameters of generalized mass-action kinetics.** Rate constants $a_j > 0$ and real
exponents $c_{jm} \ge 0$ with $c_{jm} > 0$ exactly when $m$ is a reactant of $j$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (equation (9) and the paragraph before it, p. 7)][vassena2023unstable], where
the rate constants are positive in the proof of Lemma 6 (p. 7). -/
structure GeneralizedMassActionParams (N : RealExponentNetwork M E) where
  /-- The rate constants $a_j$. -/
  a : E → ℝ
  /-- The exponents $c_{jm}$. -/
  c : E → M → ℝ
  /-- The rate constants are positive. -/
  a_pos : ∀ j, 0 < a j
  /-- The exponents are nonnegative. -/
  c_nonneg : ∀ j m, 0 ≤ c j m
  /-- The exponent $c_{jm}$ is positive exactly when $m$ is a reactant of $j$. -/
  c_pos_iff : ∀ j m, 0 < c j m ↔ 0 < N.src j m

/-- **Generalized mass-action kinetics.** The rates $r_j(x) = a_j \prod_{m \in M} x_m^{c_{jm}}$,
with real exponents $c_{jm}$, meant for nonnegative concentrations $x$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (equation (9), p. 7)][vassena2023unstable]. -/
noncomputable def generalizedMassAction [Fintype M] (N : RealExponentNetwork M E)
    (q : GeneralizedMassActionParams N) (x : M → ℝ) (j : E) : ℝ :=
  q.a j * ∏ m, x m ^ q.c j m

/-- The derivative along a coordinate line of a constant times a product of functions of the
coordinates. -/
private theorem hasDerivAt_mul_prod_update [Fintype M] [DecidableEq M] (F : M → ℝ → ℝ)
    (x : M → ℝ) (m : M) {d : ℝ} (hF : HasDerivAt (F m) d (x m)) (a : ℝ) :
    HasDerivAt (fun t => a * ∏ n, F n (Function.update x m t n))
      (a * (∏ n ∈ univ.erase m, F n (x n)) * d) (x m) := by
  have hfun : (fun t => a * ∏ n, F n (Function.update x m t n)) =
      fun t => (a * ∏ n ∈ univ.erase m, F n (x n)) * F m t := by
    funext t
    rw [← mul_prod_erase univ _ (mem_univ m), Function.update_self, mul_comm (F m t), mul_assoc]
    congr 2
    refine prod_congr rfl fun n hn => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hn)]
  rw [hfun]
  exact hF.const_mul _

/-- A constant times a product of differentiable functions of the coordinates is differentiable. -/
private theorem differentiableAt_mul_prod [Fintype M] (F : M → ℝ → ℝ) (x : M → ℝ)
    (hF : ∀ m, DifferentiableAt ℝ (F m) (x m)) (a : ℝ) :
    DifferentiableAt ℝ (fun y : M → ℝ => a * ∏ m, F m (y m)) x := by
  classical
  have h := HasFDerivAt.finsetProd (u := univ) (g := fun m (y : M → ℝ) => F m (y m))
    (fun m _ => ((hF m).comp x (differentiable_apply m x)).hasFDerivAt)
  exact h.differentiableAt.const_mul a

/-- The derivative of `t ↦ (t / (1 + b t)) ^ s` at a positive point. -/
private theorem hasDerivAt_michaelisMentenFactor {b s t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    HasDerivAt (fun u => (u / (1 + b * u)) ^ s)
      (1 / (1 + b * t) ^ 2 * s * (t / (1 + b * t)) ^ (s - 1)) t := by
  have hden : 0 < 1 + b * t := by have := mul_nonneg hb ht.le; linarith
  have h1 : HasDerivAt (fun u => 1 + b * u) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add 1
  have hg : HasDerivAt (fun u => u / (1 + b * u)) (1 / (1 + b * t) ^ 2) t := by
    convert (hasDerivAt_id' t).div h1 hden.ne' using 1
    ring
  exact hg.rpow_const (Or.inl (div_pos ht hden).ne')

/-- **Generalized mass action is a kinetic model.** On every reaction network, generalized
mass-action kinetics is a kinetic model in the sense of `IsKineticModel`, which asks
differentiability only on the positive orthant.

Source: derived here, for the generalized mass-action kinetics of [N. Vassena and P. F. Stadler,
*Unstable Cores are the source of instability in chemical reaction networks* (equation (9),
p. 7)][vassena2023unstable], whose Definition 1 (p. 5) asks differentiability on the nonnegative
orthant. -/
theorem isKineticModel_generalizedMassAction [Fintype M] [Finite E] [DecidableEq M]
    (N : RealExponentNetwork M E) : IsKineticModel N (generalizedMassAction N) := by
  have := Fintype.ofFinite E
  intro q
  have hc0 : ∀ j m, ¬ 0 < N.src j m → q.c j m = 0 := fun j m hs =>
    le_antisymm (not_lt.mp fun hc => hs ((q.c_pos_iff j m).mp hc)) (q.c_nonneg j m)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [differentiableOn_pi]
    intro j x hx
    exact (differentiableAt_mul_prod (fun m t => t ^ q.c j m) x
      (fun m => (Real.hasDerivAt_rpow_const (Or.inl (hx m).ne')).differentiableAt)
      (q.a j)).differentiableWithinAt
  · intro x hx j
    exact mul_nonneg (q.a_pos j).le (prod_nonneg fun m _ => Real.rpow_nonneg (hx m) _)
  · intro x hx j hpos m hs
    by_contra hxm
    have hxm0 : x m = 0 := le_antisymm (not_lt.mp hxm) (hx m)
    have hzero : ∏ n, x n ^ q.c j n = 0 := prod_eq_zero (mem_univ m)
      (by rw [hxm0, Real.zero_rpow ((q.c_pos_iff j m).mpr hs).ne'])
    simp only [generalizedMassAction, hzero, mul_zero, lt_irrefl] at hpos
  · intro x y _ _ j hxy
    simp only [generalizedMassAction]
    congr 1
    refine prod_congr rfl fun m _ => ?_
    by_cases hs : 0 < N.src j m
    · rw [hxy m hs]
    · rw [hc0 j m hs, Real.rpow_zero, Real.rpow_zero]
  · intro x hx j m hs
    have hderiv := hasDerivAt_mul_prod_update (fun n t => t ^ q.c j n) x m
      (Real.hasDerivAt_rpow_const (Or.inl (hx m).ne')) (q.a j)
    simp only [reactivity, generalizedMassAction]
    rw [hderiv.deriv]
    exact mul_pos (mul_pos (q.a_pos j) (prod_pos fun n _ => Real.rpow_pos_of_pos (hx n) _))
      (mul_pos ((q.c_pos_iff j m).mpr hs) (Real.rpow_pos_of_pos (hx m) _))

/-- **Michaelis–Menten kinetics is a kinetic model.** On every reaction network with nonnegative
reactant coefficients, Michaelis–Menten kinetics is a kinetic model in the sense of
`IsKineticModel`, which asks differentiability only on the positive orthant.

Source: derived here. [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability
in chemical reaction networks* (p. 6)][vassena2023unstable] gives Michaelis–Menten kinetics,
equation (7), as an example of a kinetic model in the sense of its Definition 1 (p. 5), which asks
differentiability on the nonnegative orthant. -/
theorem isKineticModel_michaelisMenten [Fintype M] [Finite E] [DecidableEq M]
    {N : RealExponentNetwork M E} (hsrc : ∀ j m, 0 ≤ N.src j m) :
    IsKineticModel N (michaelisMenten N) := by
  have := Fintype.ofFinite E
  intro q
  have hden : ∀ j m (t : ℝ), 0 ≤ t → 0 < 1 + q.b j m * t := fun j m t ht => by
    have := mul_nonneg (q.b_nonneg j m) ht
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [differentiableOn_pi]
    intro j x hx
    exact (differentiableAt_mul_prod (fun m t => (t / (1 + q.b j m * t)) ^ N.src j m) x
      (fun m => (hasDerivAt_michaelisMentenFactor (q.b_nonneg j m) (hx m)).differentiableAt)
      (q.a j)).differentiableWithinAt
  · intro x hx j
    exact mul_nonneg (q.a_pos j).le (prod_nonneg fun m _ =>
      Real.rpow_nonneg (div_nonneg (hx m) (hden j m _ (hx m)).le) _)
  · intro x hx j hpos m hs
    by_contra hxm
    have hxm0 : x m = 0 := le_antisymm (not_lt.mp hxm) (hx m)
    have hzero : ∏ n, (x n / (1 + q.b j n * x n)) ^ N.src j n = 0 := prod_eq_zero (mem_univ m)
      (by rw [hxm0, zero_div, Real.zero_rpow hs.ne'])
    simp only [michaelisMenten, hzero, mul_zero, lt_irrefl] at hpos
  · intro x y _ _ j hxy
    simp only [michaelisMenten]
    congr 1
    refine prod_congr rfl fun m _ => ?_
    by_cases hs : 0 < N.src j m
    · rw [hxy m hs]
    · rw [le_antisymm (not_lt.mp hs) (hsrc j m), Real.rpow_zero, Real.rpow_zero]
  · intro x hx j m hs
    have hd := hden j m (x m) (hx m).le
    have hderiv := hasDerivAt_mul_prod_update (fun n t => (t / (1 + q.b j n * t)) ^ N.src j n) x
      m (hasDerivAt_michaelisMentenFactor (q.b_nonneg j m) (hx m)) (q.a j)
    simp only [reactivity, michaelisMenten]
    rw [hderiv.deriv]
    exact mul_pos (mul_pos (q.a_pos j) (prod_pos fun n _ =>
        Real.rpow_pos_of_pos (div_pos (hx n) (hden j n _ (hx n).le)) _))
      (mul_pos (mul_pos (by positivity) hs) (Real.rpow_pos_of_pos (div_pos (hx m) hd) _))

-- The value of the partial derivative of generalized mass action at the chosen parameters.
private theorem gma_algebra {v P x y R : ℝ} (hP : P ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : v ≠ 0) : v / (y * P) * P * (x * R / v * (y / x)) = R := by
  field_simp

-- The value of the partial derivative of Michaelis–Menten kinetics at the chosen parameters.
private theorem mm_algebra {w P x D R s y : ℝ} (hP : P ≠ 0) (hx : x ≠ 0) (hD : D ≠ 0)
    (hR : R ≠ 0) (hw : w ≠ 0) (hs : s ≠ 0) (hy : y ≠ 0) (hDeq : D = w * s / (x * R)) :
    w / (y * P) * P * (1 / D ^ 2 * s * (y / (x / D))) = R := by
  have h1 : w / (y * P) * P * (1 / D ^ 2 * s * (y / (x / D))) = w * s / (x * D) := by
    field_simp
  rw [h1, hDeq]
  field_simp

/-- **Generalized mass action is parameter-rich on consistent networks.** On every consistent
reaction network, generalized mass-action kinetics is parameter-rich.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Lemma 6 and its proof, p. 7)][vassena2023unstable], stated there for
consistent networks, the standing assumption of §2 (p. 5), with nonnegative coefficients
(§2, p. 4). -/
theorem isParameterRich_generalizedMassAction [Fintype M] [Fintype E] [DecidableEq M]
    {N : RealExponentNetwork M E} (hN : IsConsistent N) :
    IsParameterRich N (generalizedMassAction N) := by
  obtain ⟨v, hv, hSv⟩ := hN
  intro x hx R hR
  have hR0 : ∀ j m, 0 ≤ R j m := fun j m => by
    by_cases hs : 0 < N.src j m
    · exact ((hR j m).1 hs).le
    · exact ((hR j m).2 hs).symm.le
  let c : E → M → ℝ := fun j m => x m * R j m / v j
  have hc0 : ∀ j m, 0 ≤ c j m := fun j m =>
    div_nonneg (mul_nonneg (hx m).le (hR0 j m)) (hv j).le
  have hprod : ∀ j, 0 < ∏ m, x m ^ c j m := fun j =>
    prod_pos fun m _ => Real.rpow_pos_of_pos (hx m) _
  let q : GeneralizedMassActionParams N :=
    { a := fun j => v j / ∏ m, x m ^ c j m
      c := c
      a_pos := fun j => div_pos (hv j) (hprod j)
      c_nonneg := hc0
      c_pos_iff := fun j m => by
        constructor
        · intro hcm
          by_contra hs
          have : c j m = 0 := by simp [c, (hR j m).2 hs]
          linarith
        · intro hs
          exact div_pos (mul_pos (hx m) ((hR j m).1 hs)) (hv j) }
  have hrate : generalizedMassAction N q x = v := by
    funext j
    exact div_mul_cancel₀ (v j) (hprod j).ne'
  refine ⟨q, by rw [hrate, hSv], ?_⟩
  funext j m
  have hderiv := hasDerivAt_mul_prod_update (fun n t => t ^ c j n) x m
    (Real.hasDerivAt_rpow_const (Or.inl (hx m).ne')) (v j / ∏ n, x n ^ c j n)
  simp only [reactivity, generalizedMassAction, q]
  rw [hderiv.deriv]
  have hsplit := (mul_prod_erase univ (fun n => x n ^ c j n) (mem_univ m)).symm
  have hxm := Real.rpow_pos_of_pos (hx m) (c j m)
  have herase : 0 < ∏ n ∈ univ.erase m, x n ^ c j n :=
    prod_pos fun n _ => Real.rpow_pos_of_pos (hx n) _
  rw [hsplit, Real.rpow_sub_one (hx m).ne']
  exact gma_algebra herase.ne' (hx m).ne' hxm.ne' (hv j).ne'

/-- **Michaelis–Menten kinetics is parameter-rich on consistent networks.** On every consistent
reaction network with nonnegative reactant coefficients, Michaelis–Menten kinetics is
parameter-rich.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Lemma 5, p. 7, and its proof in the Supplementary Material,
p. 23)][vassena2023unstable], stated there for consistent networks, the standing assumption of §2
(p. 5), with nonnegative coefficients (§2, p. 4). -/
theorem isParameterRich_michaelisMenten [Fintype M] [Fintype E] [DecidableEq M]
    {N : RealExponentNetwork M E} (hsrc : ∀ j m, 0 ≤ N.src j m) (hN : IsConsistent N) :
    IsParameterRich N (michaelisMenten N) := by
  obtain ⟨v, hv, hSv⟩ := hN
  intro x hx R hR
  have hR0 : ∀ j m, 0 ≤ R j m := fun j m => by
    by_cases hs : 0 < N.src j m
    · exact ((hR j m).1 hs).le
    · exact ((hR j m).2 hs).symm.le
  -- Scale the flux so that every quotient below is at least `1`.
  let ratio : E → M → ℝ := fun j m =>
    if 0 < N.src j m then x m * R j m / (v j * N.src j m) else 0
  have hratio0 : ∀ j m, 0 ≤ ratio j m := fun j m => by
    by_cases hs : 0 < N.src j m
    · simp only [ratio, hs, ↓reduceIte]
      exact div_nonneg (mul_nonneg (hx m).le (hR0 j m)) (mul_pos (hv j) hs).le
    · simp only [ratio, hs, ↓reduceIte, le_refl]
  let τ : ℝ := 1 + ∑ j, ∑ m, ratio j m
  have hsum0 : 0 ≤ ∑ j, ∑ m, ratio j m := sum_nonneg fun j _ => sum_nonneg fun m _ => hratio0 j m
  have hτpos : 0 < τ := by simp only [τ]; linarith
  have hτ : ∀ j m, 0 < N.src j m → x m * R j m ≤ τ * v j * N.src j m := by
    intro j m hs
    have h1 : ratio j m ≤ ∑ j, ∑ m, ratio j m :=
      (single_le_sum (fun m _ => hratio0 j m) (mem_univ m)).trans
        (single_le_sum (f := fun j => ∑ m, ratio j m)
          (fun j _ => sum_nonneg fun m _ => hratio0 j m) (mem_univ j))
    have h2 : x m * R j m / (v j * N.src j m) ≤ τ := by
      have : ratio j m = x m * R j m / (v j * N.src j m) := by simp [ratio, hs]
      simp only [τ]
      linarith
    rw [div_le_iff₀ (mul_pos (hv j) hs)] at h2
    linarith
  let w : E → ℝ := fun j => τ * v j
  have hw : ∀ j, 0 < w j := fun j => mul_pos hτpos (hv j)
  -- `1 + b_jm x_m` is chosen as `w_j s_jm / (x_m R_jm)` for the reactants.
  let β : E → M → ℝ := fun j m =>
    if 0 < N.src j m then (w j * N.src j m / (x m * R j m) - 1) / x m else 0
  have hβ : ∀ j m, 0 < N.src j m → 1 + β j m * x m = w j * N.src j m / (x m * R j m) := by
    intro j m hs
    simp only [β, hs, ↓reduceIte]
    field_simp [(hx m).ne']
    ring
  have hβ0 : ∀ j m, 0 ≤ β j m := by
    intro j m
    by_cases hs : 0 < N.src j m
    · simp only [β, hs, ↓reduceIte]
      refine div_nonneg ?_ (hx m).le
      have hRpos := (hR j m).1 hs
      rw [sub_nonneg, le_div_iff₀ (mul_pos (hx m) hRpos), one_mul]
      exact hτ j m hs
    · exact (show β j m = 0 from ite_eq_right_of_eq_false _ _ (eq_false hs)).symm.le
  have hden : ∀ j m, 0 < 1 + β j m * x m := fun j m => by
    have := mul_nonneg (hβ0 j m) (hx m).le
    linarith
  have hfac : ∀ j m, 0 < x m / (1 + β j m * x m) := fun j m => div_pos (hx m) (hden j m)
  have hprod : ∀ j, 0 < ∏ m, (x m / (1 + β j m * x m)) ^ N.src j m := fun j =>
    prod_pos fun m _ => Real.rpow_pos_of_pos (hfac j m) _
  let q : MichaelisMentenParams M E :=
    { a := fun j => w j / ∏ m, (x m / (1 + β j m * x m)) ^ N.src j m
      b := β
      a_pos := fun j => div_pos (hw j) (hprod j)
      b_nonneg := hβ0 }
  have hrate : michaelisMenten N q x = w := by
    funext j
    exact div_mul_cancel₀ (w j) (hprod j).ne'
  refine ⟨q, ?_, ?_⟩
  · rw [hrate]
    have : w = τ • v := by funext j; simp [w]
    rw [this, Matrix.mulVec_smul, hSv, smul_zero]
  funext j m
  have hderiv := hasDerivAt_mul_prod_update (fun n t => (t / (1 + β j n * t)) ^ N.src j n) x m
    (hasDerivAt_michaelisMentenFactor (hβ0 j m) (hx m))
    (w j / ∏ n, (x n / (1 + β j n * x n)) ^ N.src j n)
  simp only [reactivity, michaelisMenten, q]
  rw [hderiv.deriv]
  have hsplit :=
    (mul_prod_erase univ (fun n => (x n / (1 + β j n * x n)) ^ N.src j n) (mem_univ m)).symm
  have herase : 0 < ∏ n ∈ univ.erase m, (x n / (1 + β j n * x n)) ^ N.src j n :=
    prod_pos fun n _ => Real.rpow_pos_of_pos (hfac j n) _
  rw [hsplit, Real.rpow_sub_one (hfac j m).ne']
  by_cases hs : 0 < N.src j m
  · exact mm_algebra herase.ne' (hx m).ne' (hden j m).ne' ((hR j m).1 hs).ne' (hw j).ne'
      hs.ne' (Real.rpow_pos_of_pos (hfac j m) _).ne' (hβ j m hs)
  · rw [le_antisymm (not_lt.mp hs) (hsrc j m), (hR j m).2 hs]
    simp

end Networks

/-! ### Child-Selection triples -/

/-- **Child-Selection triples.** A *$k$-Child-Selection triple* of a reaction network is a set
$\kappa$ of $k$ species together with an injective map $J$ from $\kappa$ to the reactions that
sends each $m \in \kappa$ to a reaction $J(m)$ of which $m$ is a reactant ($s^{J(m)}_m > 0$); the
reactions $E_\kappa = J(\kappa)$ then correspond bijectively to the species of $\kappa$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 7, p. 8)][vassena2023unstable], where $J$ is a bijection from
$\kappa$ onto $E_\kappa$. -/
structure ChildSelection (N : RealExponentNetwork M E) where
  /-- The species $\kappa$. -/
  species : Finset M
  /-- The Child-Selection map $J$ on $\kappa$. -/
  select : species → E
  /-- $J$ is injective. -/
  injective : Function.Injective select
  /-- Every species $m \in \kappa$ is a reactant of $J(m)$. -/
  isReactant : ∀ m, 0 < N.src (select m) m

namespace ChildSelection

variable {N : RealExponentNetwork M E} (κ : ChildSelection N)

/-- **The Child-Selection matrix.** The $k \times k$ matrix
$S[\boldsymbol\kappa]_{ml} = \tilde s^{J(l)}_m - s^{J(l)}_m$ for $m, l \in \kappa$: the columns
of the stoichiometric matrix at the reactions $J(l)$, restricted to the rows of $\kappa$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (equation (12), p. 8)][vassena2023unstable]. -/
def matrix : Matrix κ.species κ.species ℝ :=
  fun m l => stoichiometricMatrix N m (κ.select l)

/-- **Elementary Cauchy–Binet components.** For a reactivity matrix $R$, the matrix
$G[\boldsymbol\kappa] = S[\boldsymbol\kappa] R[\boldsymbol\kappa]$, where $R[\boldsymbol\kappa]$ is
the diagonal matrix with entries $R_{J(m) m}$ for $m \in \kappa$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 10, equation (15), p. 9)][vassena2023unstable]. -/
def component [DecidableEq M] (R : Matrix E M ℝ) : Matrix κ.species κ.species ℝ :=
  κ.matrix * Matrix.diagonal fun m => R (κ.select m) m

/-- **The reactions of a Child-Selection triple.** The set $E_\kappa = J(\kappa)$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 7, p. 8)][vassena2023unstable]. -/
def reactions : Finset E :=
  univ.map ⟨κ.select, κ.injective⟩

/-- **The number of reactions of a Child-Selection triple.** For a Child-Selection triple
$\boldsymbol\kappa = (\kappa, E_\kappa, J)$, $|E_\kappa| = |\kappa|$. Corollary of
`Finset.card_map`.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 7, p. 8)][vassena2023unstable], where $|\kappa| = |E_\kappa| = k$ is
part of the definition. -/
theorem card_reactions : κ.reactions.card = κ.species.card := by
  rw [reactions, Finset.card_map, Finset.card_univ, Fintype.card_coe]

section Ordered

variable [LinearOrder M] [LinearOrder E]

/-- **The selected submatrix of the stoichiometric matrix.** For linearly ordered species and
reactions, the $k \times k$ submatrix $S[\kappa, E_\kappa]$ of the stoichiometric matrix with the
rows of $\kappa$ and the columns of $E_\kappa$, both in increasing order.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (§4, p. 8)][vassena2023unstable]. -/
def stoichiometricSubmatrix : Matrix (Fin κ.species.card) (Fin κ.species.card) ℝ :=
  fun a b => stoichiometricMatrix N (κ.species.orderEmbOfFin rfl a)
    (κ.reactions.orderEmbOfFin κ.card_reactions b)

/-- **Positions of selected reactions.** For linearly ordered species and reactions, and the
species at position $a$ of $\kappa$ in increasing order, the position in $E_\kappa$, in increasing
order, of the reaction it selects.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (§4, the remark after Definition 7, p. 8)][vassena2023unstable]. -/
noncomputable def positionMap (a : Fin κ.species.card) : Fin κ.species.card :=
  (κ.reactions.orderIsoOfFin κ.card_reactions).symm
    ⟨κ.select (κ.species.orderIsoOfFin rfl a), mem_map_of_mem _ (mem_univ _)⟩

/-- **The reaction at the selected position.** For linearly ordered species and reactions, the
reaction of $E_\kappa$ at the position `positionMap a`, in increasing order, is the reaction
selected by the species at position $a$ of $\kappa$. Corollary of `OrderIso.apply_symm_apply`.

Source: derived here. -/
theorem orderEmbOfFin_positionMap (a : Fin κ.species.card) :
    κ.reactions.orderEmbOfFin κ.card_reactions (κ.positionMap a) =
      κ.select (κ.species.orderIsoOfFin rfl a) := by
  rw [← Finset.coe_orderIsoOfFin_apply, positionMap, OrderIso.apply_symm_apply]

theorem positionMap_injective : Function.Injective κ.positionMap := by
  intro a a' h
  have h' := congrArg (κ.reactions.orderEmbOfFin κ.card_reactions) h
  rw [orderEmbOfFin_positionMap, orderEmbOfFin_positionMap] at h'
  exact (κ.species.orderIsoOfFin rfl).injective (κ.injective h')

/-- **The Child-Selection bijection as a permutation.** For linearly ordered species and
reactions, the permutation of $\{0, \dots, k - 1\}$ that sends the position of a species $m$ in
$\kappa$ to the position of $J(m)$ in $E_\kappa$, both sets in increasing order.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (§4, the remark after Definition 7, p. 8)][vassena2023unstable]. -/
noncomputable def permutation : Equiv.Perm (Fin κ.species.card) :=
  Equiv.ofBijective κ.positionMap (Finite.injective_iff_bijective.mp κ.positionMap_injective)

/-- **The determinant of a Child-Selection matrix.** Let the species and the reactions be
linearly ordered, let $S[\kappa, E_\kappa]$ be the submatrix of the stoichiometric matrix with the
rows of $\kappa$ and the columns of $E_\kappa$ in increasing order, and let $\operatorname{sgn}(J)$
be the sign of the permutation of positions that the Child-Selection bijection $J$ induces
(`ChildSelection.permutation`). Then

$$\det S[\boldsymbol\kappa] = \operatorname{sgn}(J) \det S[\kappa, E_\kappa].$$

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (equation (13), p. 8)][vassena2023unstable]. -/
theorem det_matrix :
    κ.matrix.det = Equiv.Perm.sign κ.permutation * κ.stoichiometricSubmatrix.det := by
  let e : Fin κ.species.card ≃ κ.species := (κ.species.orderIsoOfFin rfl).toEquiv
  rw [← Matrix.det_submatrix_equiv_self e κ.matrix, ← Matrix.det_permute']
  congr 1
  ext a b
  change stoichiometricMatrix N (κ.species.orderIsoOfFin rfl a : M)
      (κ.select (κ.species.orderIsoOfFin rfl b)) =
    stoichiometricMatrix N (κ.species.orderEmbOfFin rfl a)
      (κ.reactions.orderEmbOfFin κ.card_reactions (κ.positionMap b))
  rw [Finset.coe_orderIsoOfFin_apply, orderEmbOfFin_positionMap]

end Ordered

/-! ### Unstable cores and feedbacks -/

section Cores

variable [DecidableEq M]

/-- **Unstable cores.** A Child-Selection triple $\boldsymbol\kappa$ is an *unstable core* if its
Child-Selection matrix $S[\boldsymbol\kappa]$ is Hurwitz-unstable and none of its proper principal
submatrices is Hurwitz-unstable.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 14, p. 10)][vassena2023unstable]. -/
def IsUnstableCore : Prop :=
  κ.matrix.IsHurwitzUnstable ∧ ∀ s : Finset κ.species, s ≠ univ →
    ¬ (κ.matrix.submatrix (Subtype.val : s → κ.species) Subtype.val).IsHurwitzUnstable

/-- **D-unstable cores.** A Child-Selection triple $\boldsymbol\kappa$ is a *D-unstable core* if its
Child-Selection matrix $S[\boldsymbol\kappa]$ is D-unstable and none of its proper principal
submatrices is D-unstable.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 16, p. 10)][vassena2023unstable]. -/
def IsDUnstableCore : Prop :=
  κ.matrix.IsDUnstable ∧ ∀ s : Finset κ.species, s ≠ univ →
    ¬ (κ.matrix.submatrix (Subtype.val : s → κ.species) Subtype.val).IsDUnstable

/-- **Unstable-positive feedbacks.** A $k$-Child-Selection triple $\boldsymbol\kappa$ is an
*unstable-positive feedback* if it is an unstable core and the sign of $\det S[\boldsymbol\kappa]$
is $(-1)^{k-1}$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 18, p. 11)][vassena2023unstable]. -/
def IsUnstablePositiveFeedback : Prop :=
  κ.IsUnstableCore ∧ 0 < (-1) ^ (κ.species.card + 1) * κ.matrix.det

/-- **Unstable-negative feedbacks.** A $k$-Child-Selection triple $\boldsymbol\kappa$ is an
*unstable-negative feedback* if it is an unstable core and the sign of $\det S[\boldsymbol\kappa]$
is $(-1)^k$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Definition 18, p. 11)][vassena2023unstable]. -/
def IsUnstableNegativeFeedback : Prop :=
  κ.IsUnstableCore ∧ 0 < (-1) ^ κ.species.card * κ.matrix.det

end Cores

end ChildSelection

/-! ### Matrices without Hurwitz-unstable proper principal submatrices -/

section CoreMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The characteristic polynomial of a principal submatrix, indexed by a subtype, does not depend
on how the index set is presented. -/
private theorem charpoly_submatrix_congr (A : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p]
    (s : Finset ι) (hs : ∀ i, p i ↔ i ∈ s) :
    (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val).charpoly =
      (A.submatrix (Subtype.val : s → ι) Subtype.val).charpoly := by
  let e : {i // p i} ≃ s := Equiv.subtypeEquivRight hs
  rw [← Matrix.charpoly_reindex e]
  congr 1

/-- A Hurwitz-unstable matrix has a nonempty index type. -/
private theorem card_pos_of_isHurwitzUnstable {A : Matrix ι ι ℝ} (h : A.IsHurwitzUnstable) :
    0 < Fintype.card ι := by
  by_contra hk
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
  exact Matrix.not_isHurwitzUnstable_of_isEmpty A h

/-- If no proper principal submatrix is Hurwitz-unstable, every non-constant coefficient of the
characteristic polynomial is nonnegative. -/
private theorem coeff_charpoly_nonneg_of_core {A : Matrix ι ι ℝ}
    (hcore : ∀ s : Finset ι, s ≠ univ →
      ¬ (A.submatrix (Subtype.val : s → ι) Subtype.val).IsHurwitzUnstable)
    {i : ℕ} (hi : 0 < i) : 0 ≤ A.charpoly.coeff i := by
  rcases lt_trichotomy i (Fintype.card ι) with hlt | heq | hgt
  · have hk : Fintype.card ι - i ≤ Fintype.card ι := Nat.sub_le _ i
    have hcoeff := A.charpoly_coeff_eq_sum_minors (Fintype.card ι - i) hk
    rw [Nat.sub_sub_self hlt.le] at hcoeff
    rw [hcoeff, mul_sum]
    refine sum_nonneg fun s hs => ?_
    have hcard : s.card = Fintype.card ι - i := (mem_powersetCard.mp hs).2
    have hne : s ≠ univ := by
      rintro rfl
      rw [card_univ] at hcard
      omega
    have := Matrix.neg_one_pow_mul_det_nonneg_of_not_isHurwitzUnstable (hcore s hne)
    rwa [Fintype.card_coe, hcard] at this
  · rw [heq, ← Matrix.charpoly_natDegree_eq_dim A, A.charpoly_monic.coeff_natDegree]
    exact zero_le_one
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim])]

/-- Under the same hypothesis, for a nonempty index type, the characteristic polynomial is
strictly increasing on `[0, ∞)`. -/
private theorem eval_charpoly_lt_of_core {A : Matrix ι ι ℝ}
    (hcore : ∀ s : Finset ι, s ≠ univ →
      ¬ (A.submatrix (Subtype.val : s → ι) Subtype.val).IsHurwitzUnstable)
    (hn : 0 < Fintype.card ι) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    A.charpoly.eval a < A.charpoly.eval b := by
  rw [eval_eq_sum_range, eval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, ← sub_pos,
    ← sum_sub_distrib]
  have hterm : ∀ i ∈ range (Fintype.card ι + 1),
      0 ≤ A.charpoly.coeff i * b ^ i - A.charpoly.coeff i * a ^ i := by
    intro i _
    rw [← mul_sub]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · exact mul_nonneg (coeff_charpoly_nonneg_of_core hcore hi)
        (sub_nonneg.mpr (pow_le_pow_left₀ ha hab.le i))
  refine lt_of_lt_of_le ?_ (single_le_sum hterm (mem_range.mpr (Nat.lt_succ_self _)))
  rw [← Matrix.charpoly_natDegree_eq_dim A, A.charpoly_monic.coeff_natDegree, one_mul, one_mul,
    sub_pos, Matrix.charpoly_natDegree_eq_dim]
  exact pow_lt_pow_left₀ hab ha hn.ne'

/-- Under the same hypothesis, for a nonempty index type, every positive root of the
characteristic polynomial is simple. -/
private theorem rootMultiplicity_eq_one_of_core {A : Matrix ι ι ℝ}
    (hcore : ∀ s : Finset ι, s ≠ univ →
      ¬ (A.submatrix (Subtype.val : s → ι) Subtype.val).IsHurwitzUnstable)
    (hn : 0 < Fintype.card ι) {μ : ℝ} (hμ : 0 < μ) (hroot : A.charpoly.IsRoot μ) :
    A.charpoly.rootMultiplicity μ = 1 := by
  have hne : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hpos : 0 < A.charpoly.derivative.eval μ := by
    have hdeg : A.charpoly.derivative.natDegree < Fintype.card ι := by
      have := natDegree_derivative_le A.charpoly
      rw [Matrix.charpoly_natDegree_eq_dim] at this
      omega
    rw [eval_eq_sum_range' hdeg]
    have hterm : ∀ i ∈ range (Fintype.card ι), 0 ≤ A.charpoly.derivative.coeff i * μ ^ i := by
      intro i _
      rw [coeff_derivative]
      exact mul_nonneg (mul_nonneg (coeff_charpoly_nonneg_of_core hcore (Nat.succ_pos i))
        (by positivity)) (by positivity)
    refine lt_of_lt_of_le ?_ (single_le_sum hterm (mem_range.mpr (Nat.sub_lt hn one_pos)))
    have hk : Fintype.card ι - 1 + 1 = Fintype.card ι := by omega
    rw [coeff_derivative, hk, ← Matrix.charpoly_natDegree_eq_dim A,
      A.charpoly_monic.coeff_natDegree, one_mul]
    positivity
  have h1 : ¬ 1 < A.charpoly.rootMultiplicity μ := by
    rw [one_lt_rootMultiplicity_iff_isRoot hne]
    exact fun h => hpos.ne' h.2
  have h0 : 0 < A.charpoly.rootMultiplicity μ := (rootMultiplicity_pos hne).mpr hroot
  omega

/-- A Hurwitz-unstable matrix none of whose proper principal submatrices is Hurwitz-unstable is
irreducible. -/
private theorem isSupportIrreducible_of_core {A : Matrix ι ι ℝ} (hA : A.IsHurwitzUnstable)
    (hcore : ∀ s : Finset ι, s ≠ univ →
      ¬ (A.submatrix (Subtype.val : s → ι) Subtype.val).IsHurwitzUnstable) :
    IsSupportIrreducible A := by
  classical
  rw [isSupportIrreducible_iff_cut]
  intro s hs hsc
  by_contra hno
  push Not at hno
  -- `A` is block triangular for the cut `sᶜ`, `s`: `A i j = 0` for `i ∉ s` and `j ∈ s`.
  let b : ι → Bool := fun i => decide (i ∉ s)
  have hbt : A.BlockTriangular b := by
    intro i j hij
    have hi : i ∉ s := by
      by_contra hi
      simp only [b, hi, not_true_eq_false, decide_false] at hij
      revert hij
      cases decide (j ∉ s) <;> decide
    have hj : j ∈ s := by
      by_contra hj
      simp only [b, hj, not_false_eq_true, decide_true] at hij
      revert hij
      cases decide (i ∉ s) <;> decide
    exact hno i hi j hj
  obtain ⟨μ, hμ, hre⟩ := hA
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hbt.charpoly,
    Polynomial.map_prod, IsRoot, eval_prod, prod_eq_zero_iff] at hμ
  obtain ⟨a, -, ha⟩ := hμ
  have hunst : ∀ t : Finset ι, (∀ i, b i = a ↔ i ∈ t) →
      (A.submatrix (Subtype.val : t → ι) Subtype.val).IsHurwitzUnstable := by
    intro t ht
    refine ⟨μ, ?_, hre⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
      ← charpoly_submatrix_congr A (fun i => b i = a) t ht]
    exact ha
  cases a with
  | true =>
    refine hcore (univ.filter (· ∉ s)) ?_ (hunst _ fun i => by simp [b])
    intro hu
    obtain ⟨j, hj⟩ := hs
    have : j ∈ univ.filter (· ∉ s) := by rw [hu]; exact mem_univ j
    exact (mem_filter.mp this).2 hj
  | false =>
    refine hcore (univ.filter (· ∈ s)) ?_ (hunst _ fun i => by simp [b])
    intro hu
    obtain ⟨i, hi⟩ := hsc
    have : i ∈ univ.filter (· ∈ s) := by rw [hu]; exact mem_univ i
    exact hi (mem_filter.mp this).2

end CoreMatrices

namespace ChildSelection

variable {N : RealExponentNetwork M E} [DecidableEq M] {κ : ChildSelection N}

/-- **Unstable cores are irreducible.** The Child-Selection matrix of an unstable core is
irreducible: each index reaches every other along nonzero off-diagonal entries.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Observation 15, p. 10)][vassena2023unstable]. -/
theorem IsUnstableCore.isSupportIrreducible (h : κ.IsUnstableCore) :
    IsSupportIrreducible κ.matrix :=
  isSupportIrreducible_of_core h.1 h.2

/-- **Real positive eigenvalues of unstable cores are simple.** Every real positive eigenvalue of
the Child-Selection matrix of an unstable core is a simple root of its characteristic
polynomial.

Source: derived here. -/
theorem IsUnstableCore.rootMultiplicity_eq_one (h : κ.IsUnstableCore) {μ : ℝ} (hμ : 0 < μ)
    (hspec : μ ∈ spectrum ℝ κ.matrix) : κ.matrix.charpoly.rootMultiplicity μ = 1 :=
  rootMultiplicity_eq_one_of_core h.2 (card_pos_of_isHurwitzUnstable h.1) hμ
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec)

/-- **Unstable-positive feedbacks have exactly one real positive eigenvalue.** The
Child-Selection matrix of an unstable-positive feedback has exactly one positive real
eigenvalue.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Lemma 20, p. 11)][vassena2023unstable]. -/
theorem IsUnstablePositiveFeedback.existsUnique_pos_mem_spectrum
    (h : κ.IsUnstablePositiveFeedback) : ∃! μ : ℝ, 0 < μ ∧ μ ∈ spectrum ℝ κ.matrix := by
  have h2 := h.2
  rw [← Fintype.card_coe] at h2
  obtain ⟨μ, hμ, hspec⟩ := Matrix.exists_pos_mem_spectrum_of_neg_one_pow_succ_mul_det_pos h2
  have hn := card_pos_of_isHurwitzUnstable h.1.1
  refine ⟨μ, ⟨hμ, hspec⟩, fun ν ⟨hν, hνspec⟩ => ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hspec hνspec
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := eval_charpoly_lt_of_core h.1.2 hn hν.le hlt
    rw [hνspec.eq_zero, hspec.eq_zero] at this
    exact lt_irrefl 0 this
  · have := eval_charpoly_lt_of_core h.1.2 hn hμ.le hgt
    rw [hνspec.eq_zero, hspec.eq_zero] at this
    exact lt_irrefl 0 this

/-- **Unstable-negative feedbacks have no real positive eigenvalue.** The Child-Selection matrix
of an unstable-negative feedback has no positive real eigenvalue.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Lemma 20, p. 11)][vassena2023unstable]. -/
theorem IsUnstableNegativeFeedback.not_pos_mem_spectrum (h : κ.IsUnstableNegativeFeedback)
    {μ : ℝ} (hμ : 0 < μ) : μ ∉ spectrum ℝ κ.matrix := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  intro hroot
  have h0 : 0 < κ.matrix.charpoly.eval 0 := by
    rw [Matrix.eval_zero_charpoly, Fintype.card_coe]
    exact h.2
  have := eval_charpoly_lt_of_core h.1.2 (card_pos_of_isHurwitzUnstable h.1.1) le_rfl hμ
  rw [hroot.eq_zero] at this
  exact lt_asymm h0 this

/-- **The determinant of an elementary component of an unstable-positive feedback.** If
$\boldsymbol\kappa$ is a $k$-Child-Selection triple that is an unstable-positive feedback, then
for every reactivity matrix $R$ with $R_{J(m) m} > 0$ for all $m \in \kappa$, the elementary
Cauchy–Binet component $G[\boldsymbol\kappa] = S[\boldsymbol\kappa] R[\boldsymbol\kappa]$
satisfies $\operatorname{sign} \det G[\boldsymbol\kappa] = (-1)^{k-1}$.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Observation 19, p. 11)][vassena2023unstable]. -/
theorem IsUnstablePositiveFeedback.neg_one_pow_mul_det_component_pos
    (h : κ.IsUnstablePositiveFeedback) {R : Matrix E M ℝ}
    (hR : ∀ m : κ.species, 0 < R (κ.select m) m) :
    0 < (-1) ^ (κ.species.card + 1) * (κ.component R).det := by
  have hprod : 0 < ∏ m : κ.species, R (κ.select m) m := prod_pos fun m _ => hR m
  rw [ChildSelection.component, Matrix.det_mul, Matrix.det_diagonal, ← mul_assoc]
  exact mul_pos h.2 hprod

/-- **The elementary components of an unstable-positive feedback are Hurwitz-unstable.** If
$\boldsymbol\kappa$ is an unstable-positive feedback, then for every reactivity matrix $R$ with
$R_{J(m) m} > 0$ for all $m \in \kappa$, the elementary Cauchy–Binet component
$G[\boldsymbol\kappa] = S[\boldsymbol\kappa] R[\boldsymbol\kappa]$ is Hurwitz-unstable.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Observation 19, p. 11)][vassena2023unstable]. -/
theorem IsUnstablePositiveFeedback.isHurwitzUnstable_component
    (h : κ.IsUnstablePositiveFeedback) {R : Matrix E M ℝ}
    (hR : ∀ m : κ.species, 0 < R (κ.select m) m) : (κ.component R).IsHurwitzUnstable := by
  have hdet := h.neg_one_pow_mul_det_component_pos hR
  rw [← Fintype.card_coe] at hdet
  obtain ⟨μ, hμ, hspec⟩ := Matrix.exists_pos_mem_spectrum_of_neg_one_pow_succ_mul_det_pos hdet
  exact Matrix.isHurwitzUnstable_of_pos_mem_spectrum hμ hspec

end ChildSelection

end Domains.Biology.Dynamics.ChildSelectionUnstableCores
