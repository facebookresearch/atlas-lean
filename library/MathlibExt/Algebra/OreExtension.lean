/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finsupp.SMul

import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Finsupp.Ext
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NoncommRing

/-!
# Ore skew-polynomial rings

Let `R` be a ring, `σ : R →+* R` a unital ring endomorphism and `δ` a left `σ`-derivation of
`R`: an additive map with `δ (a * b) = σ a * δ b + δ a * b`. The Ore extension
`OreExtension R σ δ`, often written `R[∂; σ, δ]`, is the free left `R`-module `ℕ →₀ R` of finite
sums `∑ aₖ ∂ᵏ`, with the multiplication determined by the commutation rule
`∂ * a = σ a * ∂ + δ a`.

## Main definitions

* `SigmaDerivation σ`: left `σ`-derivations.
* `OreExtension R σ δ`: the Ore extension, with its ring structure `OreExtension.instRing`, the
  constants `OreExtension.C`, the variable `OreExtension.X` (the element `∂`) and the elements
  `OreExtension.monomial k a = a ∂ᵏ` of the free module.
* `OreExtension.natDegree`: the degree in `∂`.

## Main results

* `OreExtension.eq_mul_iff`: the multiplication of `OreExtension R σ δ` is the only biadditive
  and associative multiplication of the free module for which constants act by the module
  structure, `∂ᵏ` is the `k`-th power of `∂`, and `∂ * a = σ a * ∂ + δ a`; such a
  multiplication is automatically unital.
* `OreExtension.isDomain_and_natDegree_mul`: for a domain `R` and an injective `σ`, the Ore
  extension is a domain and the degree of a product of nonzero elements is the sum of the degrees.
* `OreExtension.X_mul_C_X_specializations`: the commutation rules of differential, shift,
  difference and `q`-dilation operators with polynomial coefficients.

## Implementation notes

Write `θ : (ℕ →₀ R) →+ (ℕ →₀ R)` for the map `∑ bₖ ∂ᵏ ↦ ∑ (σ bₖ ∂ᵏ⁺¹ + δ bₖ ∂ᵏ)`, left
multiplication by `∂`. The product is `(∑ aⱼ ∂ʲ) * q = ∑ aⱼ • θʲ q`. Associativity follows from
the commutation rule `θ (b • y) = σ b • θ y + δ b • y`, which gives `θ x * r = θ (x * r)`, and
from `(a • x) * r = a • (x * r)`, by induction on the first factor.

## References

* F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate
  identities", *Journal of Symbolic Computation* 26 (1998), 187–227, read in the authors' copy
  on the INRIA SpecFun web site: §1.1, equations (1.1)–(1.4) (p. 192); Table 2 (p. 194); §1.2,
  Definition 1.1 (p. 194) and Proposition 1.1 (p. 195), credited there to P. M. Cohn, *Free Rings
  and Their Relations* (1971), p. 35.
-/

@[expose] public section

open Finsupp

/-- **Left σ-derivations.** Let $R$ be a semiring (for example a ring) and
$\sigma : R \to R$ a unital ring endomorphism.
A left $\sigma$-derivation of $R$ is an additive map $\delta : R \to R$ such that
$\delta(ab) = \sigma(a)\,\delta(b) + \delta(a)\,b$ for all $a, b \in R$.

Source: introduced here, for the $\sigma$-derivations of F. Chyzak and B. Salvy,
"Non-commutative elimination in Ore algebras proves multivariate identities", *Journal of
Symbolic Computation* 26 (1998), 187–227, read in the authors' copy on the INRIA SpecFun web
site: Definition 1.1 and equation (1.9) (§1.2, p. 194), which are stated there for an integral
domain $A$, of characteristic $0$ by the article's convention (§1.2, p. 194). -/
structure SigmaDerivation {R : Type*} [Semiring R] (σ : R →+* R) extends R →+ R where
  map_mul' (a b : R) : toFun (a * b) = σ a * toFun b + toFun a * b

namespace SigmaDerivation

section Semiring

variable {R : Type*} [Semiring R] {σ : R →+* R}

instance : FunLike (SigmaDerivation σ) R R where
  coe δ := δ.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨⟨_, _⟩, _⟩, _⟩
    rcases g with ⟨⟨⟨_, _⟩, _⟩, _⟩
    congr

instance : AddMonoidHomClass (SigmaDerivation σ) R R where
  map_add δ := δ.map_add'
  map_zero δ := δ.map_zero'

@[simp]
theorem toAddMonoidHom_apply (δ : SigmaDerivation σ) (a : R) : δ.toAddMonoidHom a = δ a := rfl

theorem map_mul (δ : SigmaDerivation σ) (a b : R) : δ (a * b) = σ a * δ b + δ a * b :=
  δ.map_mul' a b

@[simp]
theorem map_one_eq_zero [IsLeftCancelAdd R] (δ : SigmaDerivation σ) : δ 1 = 0 := by
  have h := δ.map_mul 1 1
  rw [one_mul, σ.map_one, one_mul, mul_one] at h
  simpa using h

instance : Zero (SigmaDerivation σ) :=
  ⟨{ toAddMonoidHom := 0
     map_mul' := fun _ _ => by simp }⟩

@[simp]
theorem zero_apply (a : R) : (0 : SigmaDerivation σ) a = 0 := rfl

-- The derivative `d/dx` of `K[x]`, a left `σ`-derivation for `σ = id`.
noncomputable def polynomialDerivative (K : Type*) [CommSemiring K] :
    SigmaDerivation (RingHom.id (Polynomial K)) where
  toAddMonoidHom := Polynomial.derivative.toAddMonoidHom
  map_mul' a b := by
    simp only [AddMonoidHom.toFun_eq_coe, LinearMap.toAddMonoidHom_coe, Polynomial.derivative_mul,
      RingHom.id_apply]
    ring

@[simp]
theorem polynomialDerivative_apply (K : Type*) [CommSemiring K] (p : Polynomial K) :
    polynomialDerivative K p = Polynomial.derivative p := rfl

end Semiring

section Ring

variable {R : Type*} [Ring R]

-- The forward difference `σ - id`, a left `σ`-derivation for every `σ`.
def forwardDifference (σ : R →+* R) : SigmaDerivation σ where
  toFun a := σ a - a
  map_zero' := by simp
  map_add' a b := by
    change σ (a + b) - (a + b) = σ a - a + (σ b - b)
    rw [map_add]
    abel
  map_mul' a b := by
    rw [_root_.map_mul]
    noncomm_ring

@[simp]
theorem forwardDifference_apply (σ : R →+* R) (a : R) : forwardDifference σ a = σ a - a := rfl

end Ring

end SigmaDerivation

/-- **Ore skew-polynomial ring.** Let $R$ be a ring, $\sigma : R \to R$ a unital ring
endomorphism and $\delta$ a left $\sigma$-derivation of $R$. The Ore skew-polynomial ring
$R[\partial; \sigma, \delta]$ is the free left $R$-module $\bigoplus_{k \ge 0} R\,\partial^k$
of finite sums $\sum_k a_k \partial^k$ (here the finitely supported sequences $\mathbb{N} \to R$),
with the multiplication
$\bigl(\sum_j a_j \partial^j\bigr) \cdot q = \sum_j a_j\, \theta^j(q)$, where $\theta$ is the
additive map with $\theta(b\,\partial^k) = \sigma(b)\,\partial^{k+1} + \delta(b)\,\partial^k$
for $b \in R$.

Source: introduced here, for the skew polynomial ring $A[\partial; \sigma, \delta]$ of
F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate
identities", *Journal of Symbolic Computation* 26 (1998), 187–227, read in the authors' copy on
the INRIA SpecFun web site: Definition 1.1 (§1.2, p. 194), which is stated there for an integral
domain $A$, of characteristic $0$ by the article's convention (§1.2, p. 194), with the product
defined by associativity from the commutation rule (1.8). -/
def OreExtension (R : Type*) [Ring R] (σ : R →+* R) (_δ : SigmaDerivation σ) : Type _ := ℕ →₀ R

namespace OreExtension

section Ring

variable {R : Type*} [Ring R] (σ : R →+* R) (δ : SigmaDerivation σ)

noncomputable instance : AddCommGroup (OreExtension R σ δ) :=
  inferInstanceAs (AddCommGroup (ℕ →₀ R))

noncomputable instance : Module R (OreExtension R σ δ) := inferInstanceAs (Module R (ℕ →₀ R))

instance : FunLike (OreExtension R σ δ) ℕ R := inferInstanceAs (FunLike (ℕ →₀ R) ℕ R)

-- Left multiplication by `∂`: `∑ bₖ ∂ᵏ ↦ ∑ (σ bₖ ∂ᵏ⁺¹ + δ bₖ ∂ᵏ)`.
noncomputable def shiftOp : (ℕ →₀ R) →+ (ℕ →₀ R) :=
  Finsupp.liftAddHom fun k => (Finsupp.singleAddHom (k + 1)).comp σ.toAddMonoidHom +
    (Finsupp.singleAddHom k).comp δ.toAddMonoidHom

theorem shiftOp_single (k : ℕ) (b : R) :
    shiftOp σ δ (single k b) = single (k + 1) (σ b) + single k (δ b) := by
  simp [shiftOp]

-- The commutation rule `∂ b = σ(b) ∂ + δ(b)` for left multiplication by `∂`.
theorem shiftOp_smul (b : R) (y : ℕ →₀ R) :
    shiftOp σ δ (b • y) = σ b • shiftOp σ δ y + δ b • y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' =>
    rw [smul_add, map_add, hy, hy', map_add, smul_add, smul_add]
    abel
  | single k c =>
    rw [smul_single, smul_eq_mul, shiftOp_single, shiftOp_single, smul_add, smul_single,
      smul_single, smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul,
      SigmaDerivation.map_mul, single_add]
    abel

-- The multiplication `p * q = ∑ⱼ pⱼ • θʲ q`, with `θ = shiftOp σ δ`.
noncomputable def mulAux (p q : ℕ →₀ R) : ℕ →₀ R :=
  p.sum fun j a => a • (shiftOp σ δ)^[j] q

theorem mulAux_single (j : ℕ) (a : R) (q : ℕ →₀ R) :
    mulAux σ δ (single j a) q = a • (shiftOp σ δ)^[j] q :=
  sum_single_index (zero_smul _ _)

theorem mulAux_zero_left (q : ℕ →₀ R) : mulAux σ δ 0 q = 0 := sum_zero_index

theorem mulAux_add_left (p p' q : ℕ →₀ R) :
    mulAux σ δ (p + p') q = mulAux σ δ p q + mulAux σ δ p' q :=
  sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem mulAux_zero_right (p : ℕ →₀ R) : mulAux σ δ p 0 = 0 := by
  simp [mulAux, iterate_map_zero]

theorem mulAux_add_right (p q q' : ℕ →₀ R) :
    mulAux σ δ p (q + q') = mulAux σ δ p q + mulAux σ δ p q' := by
  simp only [mulAux, iterate_map_add, smul_add]
  exact sum_add

theorem mulAux_smul_left (a : R) (x r : ℕ →₀ R) :
    mulAux σ δ (a • x) r = a • mulAux σ δ x r := by
  induction x using Finsupp.induction_linear with
  | zero => rw [smul_zero, mulAux_zero_left, smul_zero]
  | add x y hx hy => rw [smul_add, mulAux_add_left, mulAux_add_left, hx, hy, smul_add]
  | single k b => rw [smul_single, smul_eq_mul, mulAux_single, mulAux_single, mul_smul]

theorem mulAux_shiftOp (x r : ℕ →₀ R) :
    mulAux σ δ (shiftOp σ δ x) r = shiftOp σ δ (mulAux σ δ x r) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, mulAux_zero_left, map_zero]
  | add x y hx hy => rw [map_add, mulAux_add_left, mulAux_add_left, hx, hy, map_add]
  | single k b =>
    rw [shiftOp_single, mulAux_add_left, mulAux_single, mulAux_single, mulAux_single,
      shiftOp_smul, Function.iterate_succ_apply']

theorem mulAux_iterate_shiftOp (j : ℕ) (x r : ℕ →₀ R) :
    mulAux σ δ ((shiftOp σ δ)^[j] x) r = (shiftOp σ δ)^[j] (mulAux σ δ x r) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mulAux_shiftOp, ih]

theorem mulAux_assoc (p q r : ℕ →₀ R) :
    mulAux σ δ (mulAux σ δ p q) r = mulAux σ δ p (mulAux σ δ q r) := by
  induction p using Finsupp.induction_linear with
  | zero => rw [mulAux_zero_left, mulAux_zero_left, mulAux_zero_left]
  | add p p' hp hp' => rw [mulAux_add_left, mulAux_add_left, mulAux_add_left, hp, hp']
  | single j a =>
    rw [mulAux_single, mulAux_smul_left, mulAux_iterate_shiftOp, mulAux_single]

theorem iterate_shiftOp_single_one (j : ℕ) : (shiftOp σ δ)^[j] (single 0 1) = single j 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, shiftOp_single, map_one,
      SigmaDerivation.map_one_eq_zero, single_zero, add_zero]

theorem mulAux_one (p : ℕ →₀ R) : mulAux σ δ p (single 0 1) = p := by
  induction p using Finsupp.induction_linear with
  | zero => rw [mulAux_zero_left]
  | add p p' hp hp' => rw [mulAux_add_left, hp, hp']
  | single j a => rw [mulAux_single, iterate_shiftOp_single_one, smul_single, smul_eq_mul,
      mul_one]

theorem one_mulAux (p : ℕ →₀ R) : mulAux σ δ (single 0 1) p = p := by
  rw [mulAux_single, Function.iterate_zero, id, one_smul]

noncomputable instance instRing : Ring (OreExtension R σ δ) :=
  { (inferInstance : AddCommGroup (ℕ →₀ R)) with
    mul := fun p q => mulAux σ δ p q
    one := Finsupp.single 0 1
    left_distrib := mulAux_add_right σ δ
    right_distrib := mulAux_add_left σ δ
    zero_mul := mulAux_zero_left σ δ
    mul_zero := mulAux_zero_right σ δ
    mul_assoc := mulAux_assoc σ δ
    one_mul := one_mulAux σ δ
    mul_one := mulAux_one σ δ }

theorem mul_def (p q : OreExtension R σ δ) : p * q = mulAux σ δ p q := rfl

theorem one_def : (1 : OreExtension R σ δ) = (single 0 1 : ℕ →₀ R) := rfl

variable {σ δ}

-- The element `a ∂ᵏ` of the free module.
noncomputable def monomial (k : ℕ) (a : R) : OreExtension R σ δ := single k a

theorem monomial_zero (k : ℕ) : (monomial k 0 : OreExtension R σ δ) = 0 := single_zero k

theorem smul_monomial (c : R) (k : ℕ) (a : R) :
    c • (monomial k a : OreExtension R σ δ) = monomial k (c * a) :=
  smul_single c k a

theorem monomial_apply (k : ℕ) (a : R) (i : ℕ) :
    (monomial k a : OreExtension R σ δ) i = if k = i then a else 0 :=
  single_apply

theorem one_eq_monomial : (1 : OreExtension R σ δ) = monomial 0 1 := rfl

@[elab_as_elim]
theorem induction_linear {motive : OreExtension R σ δ → Prop} (p : OreExtension R σ δ)
    (zero : motive 0) (add : ∀ p q, motive p → motive q → motive (p + q))
    (monomial : ∀ k a, motive (monomial k a)) : motive p :=
  Finsupp.induction_linear (motive := motive) p zero add monomial

-- The constants, `a ↦ a ∂⁰`.
noncomputable def C : R →+* OreExtension R σ δ where
  toFun a := monomial 0 a
  map_one' := rfl
  map_mul' a b := by
    have h : mulAux σ δ (single 0 a) (single 0 b) = single 0 (a * b) := by
      rw [mulAux_single, Function.iterate_zero, id, smul_single, smul_eq_mul]
    exact h.symm
  map_zero' := single_zero 0
  map_add' a b := single_add 0 a b

-- The element `∂ = 1 ∂¹`.
noncomputable def X : OreExtension R σ δ := monomial 1 1

theorem C_apply (a : R) : (C a : OreExtension R σ δ) = monomial 0 a := rfl

theorem C_mul (a : R) (q : OreExtension R σ δ) : C a * q = a • q :=
  mulAux_single σ δ 0 a q

theorem X_mul_monomial (k : ℕ) (b : R) :
    (X : OreExtension R σ δ) * monomial k b = monomial (k + 1) (σ b) + monomial k (δ b) := by
  have h : mulAux σ δ (single 1 1) (single k b) = single (k + 1) (σ b) + single k (δ b) := by
    rw [mulAux_single, Function.iterate_one, one_smul, shiftOp_single]
  exact h

theorem X_mul_C (a : R) : (X : OreExtension R σ δ) * C a = C (σ a) * X + C (δ a) := by
  rw [C_apply, X_mul_monomial, C_mul, X, smul_monomial, mul_one, C_apply]

theorem X_pow (k : ℕ) : (X : OreExtension R σ δ) ^ k = monomial k 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ih, X_mul_monomial, map_one, SigmaDerivation.map_one_eq_zero, monomial_zero,
      add_zero]

theorem monomial_eq (k : ℕ) (a : R) : (monomial k a : OreExtension R σ δ) = C a * X ^ k := by
  rw [X_pow, C_mul, smul_monomial, mul_one]

/-- **Existence and uniqueness of the Ore multiplication.** Let $R$ be a ring,
$\sigma : R \to R$ a unital ring endomorphism and $\delta$ a left $\sigma$-derivation of $R$.
In the free left $R$-module $\bigoplus_{k \ge 0} R\,\partial^k$ of finite sums
$\sum_k a_k \partial^k$, write $a\partial^k$ for the element with coefficient $a$ at $k$ and
$0$ elsewhere, $\partial^k = 1\partial^k$, $\partial = \partial^1$ and $1 = \partial^0$. A map
$m$ from pairs of elements to elements is the multiplication of the Ore skew-polynomial ring
$R[\partial; \sigma, \delta]$ if and only if it is additive in each argument and associative, and
satisfies, for all $a \in R$, all elements $P$ and all $k \in \mathbb{N}$:
$m(a\partial^0, P) = aP$ (left multiplication by $a\partial^0$ is the module action of $a$),
$m(\partial, \partial^k) = \partial^{k+1}$, and
$m(\partial, a\partial^0) = \sigma(a)\partial + \delta(a)\partial^0$. In particular exactly one
such map exists, and $1$ is a two-sided identity for it (a consequence of the conditions, not an
assumption).

Source: F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate
identities", *Journal of Symbolic Computation* 26 (1998), 187–227, read in the authors' copy on
the INRIA SpecFun web site: Definition 1.1 (§1.2, p. 194) defines the product of
$A[\partial; \sigma, \delta]$ by associativity from the commutation rule (1.8), for an integral
domain $A$ of characteristic $0$; the existence and uniqueness of such a product are derived
here. -/
theorem eq_mul_iff (m : OreExtension R σ δ → OreExtension R σ δ → OreExtension R σ δ) :
    m = (fun p q => p * q) ↔
      (∀ p q r, m p (q + r) = m p q + m p r) ∧ (∀ p q r, m (p + q) r = m p r + m q r) ∧
      (∀ p q r, m (m p q) r = m p (m q r)) ∧
      (∀ (a : R) p, m (monomial 0 a) p = a • p) ∧
      (∀ k, m (monomial 1 1) (monomial k 1) = monomial (k + 1) 1) ∧
      ∀ a : R, m (monomial 1 1) (monomial 0 a) = monomial 1 (σ a) + monomial 0 (δ a) := by
  constructor
  · rintro rfl
    refine ⟨fun p q r => mul_add p q r, fun p q r => add_mul p q r,
      fun p q r => mul_assoc p q r, fun a p => C_mul a p,
      fun k => ?_, fun a => X_mul_monomial 0 a⟩
    change X * monomial k 1 = monomial (k + 1) 1
    rw [X_mul_monomial, map_one, SigmaDerivation.map_one_eq_zero, monomial_zero, add_zero]
  rintro ⟨hadd2, hadd1, hassoc, hC, hpow, hrel⟩
  have hzero1 (q : OreExtension R σ δ) : m 0 q = 0 := by
    simpa using hadd1 0 0 q
  have hzero2 (p : OreExtension R σ δ) : m p 0 = 0 := by
    simpa using hadd2 p 0 0
  have hmono (k : ℕ) (b : R) : m (monomial 0 b) (monomial k 1) = monomial k b := by
    rw [hC, smul_monomial, mul_one]
  -- Left multiplication by `∂` under `m` is left multiplication by `X`.
  have hX (y : OreExtension R σ δ) : m (monomial 1 1) y = X * y := by
    induction y using induction_linear with
    | zero => rw [hzero2, mul_zero]
    | add y y' hy hy' => rw [hadd2, hy, hy', mul_add]
    | monomial k b =>
      rw [X_mul_monomial, ← hmono k b, ← hassoc, hrel, hadd1, ← hmono 1 (σ b), hassoc, hpow,
        hmono, hmono]
  -- Left multiplication by `∂ʲ` under `m` is left multiplication by `X ^ j`.
  have hpowX (j : ℕ) (q : OreExtension R σ δ) : m (monomial j 1) q = X ^ j * q := by
    induction j with
    | zero => rw [hC, one_smul, pow_zero, one_mul]
    | succ j ih => rw [← hpow, hassoc, ih, hX, pow_succ', mul_assoc]
  funext p q
  induction p using induction_linear with
  | zero => rw [hzero1, zero_mul]
  | add p p' hp hp' => rw [hadd1, hp, hp', add_mul]
  | monomial j a =>
    rw [← hmono j a, hassoc, hpowX, hC, hmono, monomial_eq, mul_assoc, C_mul]

end Ring

section Degree

variable {R : Type*} [Ring R] {σ : R →+* R} (δ : SigmaDerivation σ)

-- The coefficients of `θ y`: `(θ y) (i + 1) = σ (y i) + δ (y (i + 1))`.
theorem shiftOp_apply_succ (y : ℕ →₀ R) (i : ℕ) :
    shiftOp σ δ y (i + 1) = σ (y i) + δ (y (i + 1)) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' =>
    rw [(shiftOp σ δ).map_add y y', Finsupp.add_apply, hy, hy', Finsupp.add_apply,
      Finsupp.add_apply, map_add σ, map_add δ]
    abel
  | single k b =>
    rw [shiftOp_single, Finsupp.add_apply]
    by_cases hk : k = i <;> by_cases h2 : k = i + 1 <;> simp [hk, h2]

-- If `y` vanishes above `n`, then `θʲ y` vanishes above `n + j` and has coefficient
-- `σʲ (y n)` at `n + j`.
theorem iterate_shiftOp_apply {y : ℕ →₀ R} {n : ℕ} (hy : ∀ i, n < i → y i = 0) (j : ℕ) :
    (∀ i, n + j < i → ((shiftOp σ δ)^[j] y) i = 0) ∧
      ((shiftOp σ δ)^[j] y) (n + j) = σ^[j] (y n) := by
  induction j with
  | zero => exact ⟨fun i hi => hy i (by simpa using hi), by simp⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [Function.iterate_succ_apply', shiftOp_apply_succ, ih1 i' (by omega),
        ih1 (i' + 1) (by omega), map_zero, map_zero, add_zero]
    · rw [Function.iterate_succ_apply', ← add_assoc, shiftOp_apply_succ, ih2,
        ih1 (n + j + 1) (by omega), map_zero, add_zero, Function.iterate_succ_apply']

theorem mulAux_apply (p q : ℕ →₀ R) (i : ℕ) :
    mulAux σ δ p q i = p.sum fun j a => a * ((shiftOp σ δ)^[j] q) i := by
  unfold mulAux
  rw [Finsupp.sum_apply]
  rfl

-- The leading coefficient of a product: if `p` vanishes above `m` and `q` above `n`, then
-- `p * q` vanishes above `m + n` and has coefficient `p m * σᵐ (q n)` at `m + n`.
theorem mulAux_apply_add_of_le {p q : ℕ →₀ R} {m n : ℕ} (hp : ∀ i, m < i → p i = 0)
    (hq : ∀ i, n < i → q i = 0) :
    (∀ i, m + n < i → mulAux σ δ p q i = 0) ∧ mulAux σ δ p q (m + n) = p m * σ^[m] (q n) := by
  have hle : ∀ j ∈ p.support, j ≤ m := fun j hj => by
    by_contra h
    exact Finsupp.mem_support_iff.mp hj (hp j (not_le.mp h))
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [mulAux_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    change p j * ((shiftOp σ δ)^[j] q) i = 0
    rw [(iterate_shiftOp_apply δ hq j).1 i (by have := hle j hj; omega), mul_zero]
  · rw [mulAux_apply, Finsupp.sum, Finset.sum_eq_single m]
    · change p m * ((shiftOp σ δ)^[m] q) (m + n) = _
      rw [add_comm m n, (iterate_shiftOp_apply δ hq m).2]
    · intro j hj hjm
      change p j * ((shiftOp σ δ)^[j] q) (m + n) = 0
      rw [(iterate_shiftOp_apply δ hq j).1 (m + n) (by have := hle j hj; omega), mul_zero]
    · intro hm
      change p m * _ = 0
      rw [Finsupp.notMem_support_iff.mp hm, zero_mul]

-- The largest index of a nonzero coefficient, `0` for `0`.
private theorem exists_degree (p : ℕ →₀ R) :
    (∀ i, p.support.sup id < i → p i = 0) ∧ (p ≠ 0 → p (p.support.sup id) ≠ 0) := by
  refine ⟨fun i hi => ?_, fun hp => ?_⟩
  · by_contra hne
    exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)) (not_le.mpr hi)
  · obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup _ (Finsupp.support_nonempty_iff.mpr hp) id
    rw [hsup]
    exact Finsupp.mem_support_iff.mp hk

private theorem sup_support_eq_of {p : ℕ →₀ R} {n : ℕ} (h1 : p n ≠ 0) (h2 : ∀ i, n < i → p i = 0) :
    p.support.sup id = n := by
  refine le_antisymm (Finset.sup_le fun i hi => ?_)
    (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h1))
  by_contra hlt
  exact Finsupp.mem_support_iff.mp hi (h2 i (not_le.mp hlt))

theorem mulAux_ne_zero_and_degree [NoZeroDivisors R] (hσ : Function.Injective σ)
    {p q : ℕ →₀ R} (hp : p ≠ 0) (hq : q ≠ 0) :
    mulAux σ δ p q ≠ 0 ∧
      (mulAux σ δ p q).support.sup id = p.support.sup id + q.support.sup id := by
  obtain ⟨h1, h2⟩ := mulAux_apply_add_of_le δ (exists_degree p).1 (exists_degree q).1
  have hσq : σ^[p.support.sup id] (q (q.support.sup id)) ≠ 0 := by
    intro h
    rw [← Function.iterate_fixed (f := σ) (map_zero σ) (p.support.sup id)] at h
    exact (exists_degree q).2 hq ((hσ.iterate _) h)
  have hc : mulAux σ δ p q (p.support.sup id + q.support.sup id) ≠ 0 := by
    rw [h2]
    exact mul_ne_zero ((exists_degree p).2 hp) hσq
  exact ⟨fun h => hc (by rw [h]; rfl), sup_support_eq_of hc h1⟩

variable {δ}

/-- **Degree in ∂.** For an element $P = \sum_k a_k \partial^k$ of the Ore skew-polynomial ring
$R[\partial; \sigma, \delta]$, its degree $\deg P$ is the largest $k$ with $a_k \ne 0$, and $0$ for
$P = 0$.

Source: introduced here, for the degree in $\partial$ of F. Chyzak and B. Salvy,
"Non-commutative elimination in Ore algebras proves multivariate identities", *Journal of
Symbolic Computation* 26 (1998), 187–227, read in the authors' copy on the INRIA SpecFun web
site: §1.2, after Definition 1.1 (p. 194), where it is defined as in the commutative case. -/
def natDegree (p : OreExtension R σ δ) : ℕ := (show ℕ →₀ R from p).support.sup id

/-- **Ore extensions of domains by injective endomorphisms are domains.**
Let $R$ be a domain, $\sigma : R \to R$ an
injective unital ring endomorphism and $\delta$ a left $\sigma$-derivation of $R$. Then the Ore
skew-polynomial ring $R[\partial; \sigma, \delta]$ is a domain, and
$\deg(PQ) = \deg P + \deg Q$ for all nonzero $P, Q \in R[\partial; \sigma, \delta]$, where $\deg$
is the degree in $\partial$.

Source: F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate
identities", *Journal of Symbolic Computation* 26 (1998), 187–227, read in the authors' copy on
the INRIA SpecFun web site: Proposition 1.1 (§1.2, p. 195), credited there to P. M. Cohn, *Free
Rings and Their Relations* (1971), p. 35, states that $A[\partial; \sigma, \delta]$ is an integral
domain for an integral domain $A$ of characteristic $0$ and any ring endomorphism $\sigma$ of $A$,
"due to the existence of a degree function". The statement for an injective $\sigma$ and the
degree formula, from the leading coefficient $a_m \sigma^m(b_n)$ of the product of
$a_m\partial^m + \cdots$ and $b_n\partial^n + \cdots$, are derived here. -/
theorem isDomain_and_natDegree_mul [IsDomain R] (hσ : Function.Injective σ) :
    IsDomain (OreExtension R σ δ) ∧ ∀ p q : OreExtension R σ δ, p ≠ 0 → q ≠ 0 →
      natDegree (p * q) = natDegree p + natDegree q := by
  have : NoZeroDivisors (OreExtension R σ δ) :=
    ⟨fun {p q} h => by
      by_contra hc
      push Not at hc
      exact (mulAux_ne_zero_and_degree δ hσ hc.1 hc.2).1 h⟩
  have : Nontrivial (OreExtension R σ δ) :=
    ⟨⟨1, 0, fun h => (Finsupp.single_ne_zero.mpr (one_ne_zero (α := R)))
      (show (single 0 1 : ℕ →₀ R) = 0 from h)⟩⟩
  exact ⟨NoZeroDivisors.to_isDomain _, fun p q hp hq =>
    (mulAux_ne_zero_and_degree δ hσ hp hq).2⟩

end Degree

section Specializations

/-- **Differential, shift, difference and q-dilation operators.** Let $K$ be a commutative ring,
$x$ the variable of the polynomial ring $K[x]$, and $q \in K$. In the Ore skew-polynomial rings
$K[x][\partial; \sigma, \delta]$ of $K[x]$:

1. for $\sigma = \mathrm{id}$ and $\delta = d/dx$ (differential operators),
   $\partial x = x\partial + 1$;
2. for $\sigma(f)(x) = f(x + 1)$ and $\delta = 0$ (shift operators), $\partial x = (x + 1)\partial$;
3. for $\sigma(f)(x) = f(x + 1)$ and $\delta(f)(x) = f(x + 1) - f(x)$ (forward-difference
   operators), $\partial x = (x + 1)\partial + 1$;
4. for $\sigma(f)(x) = f(qx)$ and $\delta = 0$ ($q$-dilation operators), $\partial x = qx\partial$.

Source: F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate
identities", *Journal of Symbolic Computation* 26 (1998), 187–227, read in the authors' copy on
the INRIA SpecFun web site: Table 2 (p. 194), its rows "Differentiation", "Shift",
"Difference" and "q-Dilation", stated there for coefficients in a field containing
$\mathbb{Q}(X)$ (p. 195), with the commutation rules (1.1)–(1.3) (§1.1, p. 192); the statement
for $K[x]$ over a commutative ring $K$ is derived here. -/
theorem X_mul_C_X_specializations (K : Type*) [CommRing K] (q : K) :
    (X * C Polynomial.X : OreExtension (Polynomial K) (RingHom.id (Polynomial K))
        (SigmaDerivation.polynomialDerivative K)) = C Polynomial.X * X + 1 ∧
      (X * C Polynomial.X : OreExtension (Polynomial K)
        (Polynomial.compRingHom (Polynomial.X + 1 : Polynomial K)) 0) =
        C (Polynomial.X + 1) * X ∧
      (X * C Polynomial.X : OreExtension (Polynomial K)
        (Polynomial.compRingHom (Polynomial.X + 1 : Polynomial K))
        (SigmaDerivation.forwardDifference
          (Polynomial.compRingHom (Polynomial.X + 1 : Polynomial K)))) =
        C (Polynomial.X + 1) * X + 1 ∧
      (X * C Polynomial.X : OreExtension (Polynomial K)
        (Polynomial.compRingHom (Polynomial.C q * Polynomial.X)) 0) =
        C (Polynomial.C q * Polynomial.X) * X := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [X_mul_C] <;> simp

end Specializations

end OreExtension
