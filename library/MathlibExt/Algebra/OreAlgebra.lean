/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Inductions
public import MathlibExt.Algebra.OreExtension

/-!
# Multivariable Ore algebras

Let `A` be an algebra over a commutative (semi)ring `K`, for example the polynomial ring
`K[x₁, …, xᵣ]` over a field `K` of characteristic `0` or its fraction field. Take pairs
`(σ₁, δ₁), …, (σₛ, δₛ)` of an injective `K`-algebra endomorphism `σᵢ` of `A` and a `K`-linear left
`σᵢ`-derivation `δᵢ` of `A`, such that for `i ≠ j` each of `σᵢ, δᵢ` commutes with each of
`σⱼ, δⱼ`. The multivariable Ore algebra `A⟨∂₁, …, ∂ₛ⟩` is the iterated Ore extension
`A[∂₁; σ₁, δ₁] ⋯ [∂ₛ; σₛ, δₛ]`, where `σᵢ` and `δᵢ` are extended to the earlier `∂ⱼ` by
`σᵢ(∂ⱼ) = ∂ⱼ` and `δᵢ(∂ⱼ) = 0`.

In Lean the indices run over `Fin s`, so they start at `0`.

## Main definitions

* `OreOperators K A s`: families of `s` pairs `(σᵢ, δᵢ)` as above.
* `OreAlgebra D`: the multivariable Ore algebra of a family `D`, with its structure of
  `K`-algebra, the constants `OreAlgebra.C D : A →ₐ[K] OreAlgebra D` and the operators
  `OreAlgebra.X D i` (the elements `∂ᵢ`).
* `OreOperators.differentialShift K`: the pairs of `K[x, n]⟨Dₓ, Sₙ⟩`.
* `OreOperators.qShift hq r`: the pairs of `K[x₁, …, xᵣ]⟨Q₁, …, Qᵣ⟩`, where `Qᵢ` replaces `xᵢ` by
  `q xᵢ`.
* `OreOperators.qDerivative hq₀ hq₁`: the pair of the `q`-dilation and the `q`-derivative of `K[x]`.

## Main results

* `OreAlgebra.X_mul_C`, `OreAlgebra.X_mul_X`: the relations `∂ᵢ a = σᵢ(a) ∂ᵢ + δᵢ(a)` and
  `∂ᵢ ∂ⱼ = ∂ⱼ ∂ᵢ`.
* `OreAlgebra.existsUnique_normalForm`: every element is a finite sum
  `∑ c_α ∂₁^α₁ ⋯ ∂ₛ^αₛ` in exactly one way.
* `OreAlgebra.differentialShift_relations`, `OreAlgebra.qShift_relations`: the relations of the
  mixed differential-shift algebra and of the `q`-shift algebras.
* `OreOperators.qDerivative_dilation`: `σᵢ` and `δᵢ`, with the same index, need not commute.

## Implementation notes

The Ore algebra is defined by recursion on `s`: the first pair gives the Ore extension
`D.Adjoin = A[∂₁; σ₁, δ₁]`, and the other pairs, applied to the coefficients of its elements, give
a family `D.tail` of `s - 1` pairs on it. Applying a map to the coefficients extends it from `A` and
sends `∂₁` to `∂₁` (for `σᵢ`) or to `0` (for `δᵢ`); see `OreOperators.tail_σ_adjoinX` and
`OreOperators.tail_δ_adjoinX`. The extended map is multiplicative, or a left derivation, because the
pairs commute.

## References

* F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate
  identities", *Journal of Symbolic Computation* 26 (1998), 187–227, §1.2 (not read; unverified).
-/

@[expose] public section

open Finsupp

universe u v

namespace OreExtension

variable {R : Type*} [Ring R] {σ : R →+* R} {δ : SigmaDerivation σ}

-- An additive map of `R`, applied to the coefficients: `∑ aₖ ∂ᵏ ↦ ∑ f(aₖ) ∂ᵏ`.
noncomputable def mapCoeffAddHom (f : R →+ R) : OreExtension R σ δ →+ OreExtension R σ δ :=
  mapRange.addMonoidHom f

theorem mapCoeffAddHom_monomial (f : R →+ R) (k : ℕ) (a : R) :
    mapCoeffAddHom f (monomial k a : OreExtension R σ δ) = monomial k (f a) :=
  mapRange_single (hf := map_zero f)

-- If `f` commutes with `σ` and `δ`, applying `f` to the coefficients commutes with left
-- multiplication by the powers of `∂`.
theorem mapCoeffAddHom_X_pow_mul (f : R →+ R) (hσ : ∀ a, f (σ a) = σ (f a))
    (hδ : ∀ a, f (δ a) = δ (f a)) (j : ℕ) (q : OreExtension R σ δ) :
    mapCoeffAddHom f (X ^ j * q) = X ^ j * mapCoeffAddHom f q := by
  have hstep (q : OreExtension R σ δ) : mapCoeffAddHom f (X * q) = X * mapCoeffAddHom f q := by
    induction q using induction_linear with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
    | monomial k a =>
      rw [X_mul_monomial, map_add, mapCoeffAddHom_monomial, mapCoeffAddHom_monomial,
        mapCoeffAddHom_monomial, X_mul_monomial, hσ, hδ]
  induction j with
  | zero => rw [pow_zero, one_mul, one_mul]
  | succ j ih => rw [pow_succ', mul_assoc, hstep, ih, mul_assoc]

-- For `τ` commuting with `σ` and `δ`: the ring endomorphism `∑ aₖ ∂ᵏ ↦ ∑ τ(aₖ) ∂ᵏ`.
noncomputable def mapCoeff (τ : R →+* R) (hσ : ∀ a, τ (σ a) = σ (τ a))
    (hδ : ∀ a, τ (δ a) = δ (τ a)) : OreExtension R σ δ →+* OreExtension R σ δ where
  __ := mapCoeffAddHom (τ : R →+ R)
  map_one' := (mapCoeffAddHom_monomial (τ : R →+ R) 0 1).trans (congrArg _ (map_one τ))
  map_mul' p q := by
    change mapCoeffAddHom (τ : R →+ R) (p * q) =
      mapCoeffAddHom (τ : R →+ R) p * mapCoeffAddHom (τ : R →+ R) q
    induction p using induction_linear with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add p p' hp hp' => rw [add_mul, map_add, hp, hp', map_add, add_mul]
    | monomial j a =>
      rw [mapCoeffAddHom_monomial, monomial_eq, monomial_eq, mul_assoc, mul_assoc, C_mul, C_mul,
        ← mapCoeffAddHom_X_pow_mul _ hσ hδ]
      exact Finsupp.ext fun _ => map_mul τ _ _

-- For `τ` and a left `τ`-derivation `ε`, both commuting with `σ` and `δ`: the left derivation
-- `∑ aₖ ∂ᵏ ↦ ∑ ε(aₖ) ∂ᵏ` with respect to `mapCoeff τ`.
noncomputable def mapDerivation (τ : R →+* R) (hσ : ∀ a, τ (σ a) = σ (τ a))
    (hδ : ∀ a, τ (δ a) = δ (τ a)) (ε : SigmaDerivation τ) (hεσ : ∀ a, ε (σ a) = σ (ε a))
    (hεδ : ∀ a, ε (δ a) = δ (ε a)) :
    SigmaDerivation (mapCoeff τ hσ hδ : OreExtension R σ δ →+* OreExtension R σ δ) where
  toAddMonoidHom := mapCoeffAddHom ε.toAddMonoidHom
  map_mul' p q := by
    change mapCoeffAddHom ε.toAddMonoidHom (p * q) = mapCoeffAddHom (τ : R →+ R) p *
      mapCoeffAddHom ε.toAddMonoidHom q + mapCoeffAddHom ε.toAddMonoidHom p * q
    induction p using induction_linear with
    | zero => rw [zero_mul, map_zero, map_zero, zero_mul, zero_mul, add_zero]
    | add p p' hp hp' =>
      rw [add_mul, map_add, hp, hp', map_add, map_add, add_mul, add_mul, add_add_add_comm]
    | monomial j a =>
      rw [mapCoeffAddHom_monomial, mapCoeffAddHom_monomial, monomial_eq, monomial_eq, monomial_eq,
        mul_assoc, mul_assoc, mul_assoc, C_mul, C_mul, C_mul,
        ← mapCoeffAddHom_X_pow_mul _ hεσ hεδ]
      exact Finsupp.ext fun _ => ε.map_mul _ _

end OreExtension

/-- **Commuting families of Ore operators.** Let $K$ be a commutative semiring (for example a field
of characteristic $0$), $A$ a ring that is a $K$-algebra (for example the polynomial ring
$K[x_1, \dots, x_r]$ or its fraction field) and $s \in \mathbb{N}$. A commuting family of $s$ Ore
operators on $A$ consists of pairs $(\sigma_1, \delta_1), \dots, (\sigma_s, \delta_s)$, where each
$\sigma_i : A \to A$ is an injective $K$-algebra endomorphism and each $\delta_i : A \to A$ is a
$K$-linear left $\sigma_i$-derivation, that is
$\delta_i(ab) = \sigma_i(a)\,\delta_i(b) + \delta_i(a)\,b$ for all $a, b \in A$, such that
$$\sigma_i \circ \sigma_j = \sigma_j \circ \sigma_i, \qquad
\delta_i \circ \delta_j = \delta_j \circ \delta_i, \qquad
\sigma_i \circ \delta_j = \delta_j \circ \sigma_i \qquad \text{for all } i \ne j.$$
Nothing is asked of $\sigma_i$ and $\delta_i$ with the same index beyond the rule for
$\delta_i(ab)$.

Source: introduced here, for the pairs that define the Ore algebras of F. Chyzak and B. Salvy,
"Non-commutative elimination in Ore algebras proves multivariate identities", *Journal of
Symbolic Computation* 26 (1998), 187–227, §1.2 (not read; unverified). -/
structure OreOperators (K : Type v) (A : Type u) [CommSemiring K] [Ring A] [Algebra K A]
    (s : ℕ) where
  σ : Fin s → A →ₐ[K] A
  σ_injective (i : Fin s) : Function.Injective (σ i)
  δ (i : Fin s) : SigmaDerivation (σ i : A →+* A)
  δ_smul (i : Fin s) (c : K) (a : A) : δ i (c • a) = c • δ i a
  σ_comm (i j : Fin s) (h : i ≠ j) (a : A) : σ i (σ j a) = σ j (σ i a)
  δ_comm (i j : Fin s) (h : i ≠ j) (a : A) : δ i (δ j a) = δ j (δ i a)
  σ_δ_comm (i j : Fin s) (h : i ≠ j) (a : A) : σ i (δ j a) = δ j (σ i a)

namespace OreOperators

variable {K : Type v} {A : Type u} [CommSemiring K] [Ring A] [Algebra K A] {s : ℕ}

theorem δ_algebraMap (D : OreOperators K A s) (i : Fin s) (c : K) :
    D.δ i (algebraMap K A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, D.δ_smul, SigmaDerivation.map_one_eq_zero, smul_zero]

-- The Ore extension `A[∂₁; σ₁, δ₁]` by the first pair.
def Adjoin (D : OreOperators K A (s + 1)) : Type u := OreExtension A (D.σ 0 : A →+* A) (D.δ 0)

noncomputable instance instRingAdjoin (D : OreOperators K A (s + 1)) : Ring D.Adjoin :=
  inferInstanceAs (Ring (OreExtension A (D.σ 0 : A →+* A) (D.δ 0)))

-- The image of `K` is central in `A[∂₁; σ₁, δ₁]`, as `σ₁` fixes it and `δ₁` vanishes on it.
theorem commute_C_algebraMap (D : OreOperators K A (s + 1)) (c : K)
    (p : OreExtension A (D.σ 0 : A →+* A) (D.δ 0)) :
    OreExtension.C (algebraMap K A c) * p = p * OreExtension.C (algebraMap K A c) := by
  have hX : Commute (OreExtension.C (algebraMap K A c))
      (OreExtension.X : OreExtension A (D.σ 0 : A →+* A) (D.δ 0)) := by
    have h := OreExtension.X_mul_C (σ := (D.σ 0 : A →+* A)) (δ := D.δ 0) (algebraMap K A c)
    rw [D.δ_algebraMap, map_zero, add_zero, RingHom.coe_coe, AlgHom.commutes] at h
    exact h.symm
  induction p using OreExtension.induction_linear with
  | zero => rw [mul_zero, zero_mul]
  | add p q hp hq => rw [mul_add, add_mul, hp, hq]
  | monomial k a =>
    rw [OreExtension.monomial_eq]
    exact (Commute.mul_right (Commute.map (Algebra.commutes c a) OreExtension.C)
      (hX.pow_right k)).eq

noncomputable instance instAlgebraAdjoin (D : OreOperators K A (s + 1)) : Algebra K D.Adjoin :=
  (OreExtension.C.comp (algebraMap K A) :
    K →+* OreExtension A (D.σ 0 : A →+* A) (D.δ 0)).toAlgebra' D.commute_C_algebraMap

theorem smul_adjoin_eq (D : OreOperators K A (s + 1)) (c : K) (p : D.Adjoin) :
    c • p = (algebraMap K A c • (show OreExtension A (D.σ 0 : A →+* A) (D.δ 0) from p) :
      OreExtension A (D.σ 0 : A →+* A) (D.δ 0)) :=
  OreExtension.C_mul _ _

-- The constants `A → A[∂₁; σ₁, δ₁]`.
noncomputable def adjoinC (D : OreOperators K A (s + 1)) : A →ₐ[K] D.Adjoin where
  toRingHom := (OreExtension.C : A →+* OreExtension A (D.σ 0 : A →+* A) (D.δ 0))
  commutes' _ := rfl

-- The element `∂₁` of `A[∂₁; σ₁, δ₁]`.
noncomputable def adjoinX (D : OreOperators K A (s + 1)) : D.Adjoin :=
  (OreExtension.X : OreExtension A (D.σ 0 : A →+* A) (D.δ 0))

-- The other pairs `(σ₂, δ₂), …`, applied to the coefficients of the elements of `A[∂₁; σ₁, δ₁]`.
noncomputable def tail (D : OreOperators K A (s + 1)) : OreOperators K D.Adjoin s where
  σ i :=
    { toRingHom := OreExtension.mapCoeff (D.σ i.succ : A →+* A)
        (D.σ_comm i.succ 0 i.succ_ne_zero) (D.σ_δ_comm i.succ 0 i.succ_ne_zero)
      commutes' := fun c => (mapRange_single (hf := map_zero (D.σ i.succ))).trans
        (congrArg (single 0) ((D.σ i.succ).commutes c)) }
  σ_injective i := mapRange_injective _ (map_zero (D.σ i.succ)) (D.σ_injective i.succ)
  δ i := OreExtension.mapDerivation (D.σ i.succ : A →+* A)
    (D.σ_comm i.succ 0 i.succ_ne_zero) (D.σ_δ_comm i.succ 0 i.succ_ne_zero) (D.δ i.succ)
    (fun a => (D.σ_δ_comm 0 i.succ i.succ_ne_zero.symm a).symm)
    (D.δ_comm i.succ 0 i.succ_ne_zero)
  δ_smul i c p := by
    rw [smul_adjoin_eq, smul_adjoin_eq]
    refine Finsupp.ext fun k => ?_
    change D.δ i.succ (algebraMap K A c * _) = algebraMap K A c * D.δ i.succ _
    rw [← Algebra.smul_def, ← Algebra.smul_def, D.δ_smul]
  σ_comm i j h p := Finsupp.ext fun k =>
    D.σ_comm i.succ j.succ (fun e => h (Fin.succ_injective s e)) _
  δ_comm i j h p := Finsupp.ext fun k =>
    D.δ_comm i.succ j.succ (fun e => h (Fin.succ_injective s e)) _
  σ_δ_comm i j h p := Finsupp.ext fun k =>
    D.σ_δ_comm i.succ j.succ (fun e => h (Fin.succ_injective s e)) _

-- The extended `σᵢ` agrees with `σᵢ` on `A`.
theorem tail_σ_adjoinC (D : OreOperators K A (s + 1)) (i : Fin s) (a : A) :
    D.tail.σ i (D.adjoinC a) = D.adjoinC (D.σ i.succ a) :=
  mapRange_single (hf := map_zero (D.σ i.succ))

-- The extended `σᵢ` fixes the earlier operator `∂₁`.
theorem tail_σ_adjoinX (D : OreOperators K A (s + 1)) (i : Fin s) :
    D.tail.σ i D.adjoinX = D.adjoinX :=
  (mapRange_single (hf := map_zero (D.σ i.succ))).trans
    (congrArg (single 1) (map_one (D.σ i.succ)))

-- The extended `δᵢ` agrees with `δᵢ` on `A`.
theorem tail_δ_adjoinC (D : OreOperators K A (s + 1)) (i : Fin s) (a : A) :
    D.tail.δ i (D.adjoinC a) = D.adjoinC (D.δ i.succ a) :=
  mapRange_single (hf := map_zero (D.δ i.succ))

-- The extended `δᵢ` vanishes on the earlier operator `∂₁`.
theorem tail_δ_adjoinX (D : OreOperators K A (s + 1)) (i : Fin s) :
    D.tail.δ i D.adjoinX = 0 :=
  (mapRange_single (hf := map_zero (D.δ i.succ))).trans
    ((congrArg (single 1) (D.δ i.succ).map_one_eq_zero).trans (single_zero 1))

-- The iterated extension `A[∂₁; σ₁, δ₁] ⋯ [∂ₛ; σₛ, δₛ]`, with its structure of `K`-algebra.
noncomputable def iterate : (s : ℕ) → (A : Type u) → [Ring A] → [Algebra K A] →
    OreOperators K A s → (B : Type u) × (_ : Ring B) × Algebra K B
  | 0, A, instA, instK, _ => ⟨A, instA, instK⟩
  | s + 1, _, _, _, D => iterate s D.Adjoin D.tail

end OreOperators

/-- **Multivariable Ore algebra of linear operators.** Let $K$ be a commutative semiring (for
example a field of characteristic $0$) and $A$ a ring that is a $K$-algebra (for example the
polynomial ring $K[x_1, \dots, x_r]$ or its fraction field $K(x_1, \dots, x_r)$). Let
$(\sigma_1, \delta_1), \dots, (\sigma_s, \delta_s)$ be pairs in which each $\sigma_i : A \to A$ is
an injective $K$-algebra endomorphism and each $\delta_i : A \to A$ is a $K$-linear left
$\sigma_i$-derivation, such that $\sigma_i \circ \sigma_j = \sigma_j \circ \sigma_i$,
$\delta_i \circ \delta_j = \delta_j \circ \delta_i$ and
$\sigma_i \circ \delta_j = \delta_j \circ \sigma_i$ for all $i \ne j$. The multivariable Ore algebra
$$\mathbb{A} = A\langle \partial_1, \dots, \partial_s \rangle
= A[\partial_1; \sigma_1, \delta_1] \cdots [\partial_s; \sigma_s, \delta_s]$$
is the iterated Ore skew-polynomial ring in which $\partial_i$ is adjoined to
$A[\partial_1; \sigma_1, \delta_1] \cdots [\partial_{i-1}; \sigma_{i-1}, \delta_{i-1}]$ with the
extensions of $\sigma_i$ and $\delta_i$ that act on the coefficients in $A$, so that
$\sigma_i(\partial_j) = \partial_j$ and $\delta_i(\partial_j) = 0$ for $j < i$. For $s = 0$ it is
$A$.

Source: introduced here, for the Ore algebras of F. Chyzak and B. Salvy, "Non-commutative
elimination in Ore algebras proves multivariate identities", *Journal of Symbolic Computation* 26
(1998), 187–227, §1.2 (not read; unverified). -/
def OreAlgebra {K : Type v} {A : Type u} [CommSemiring K] [Ring A] [Algebra K A] {s : ℕ}
    (D : OreOperators K A s) : Type u := (OreOperators.iterate s A D).1

namespace OreAlgebra

section Algebra

variable {K : Type v} {A : Type u} [CommSemiring K] [Ring A] [Algebra K A] {s : ℕ}

noncomputable instance instRing (D : OreOperators K A s) : Ring (OreAlgebra D) :=
  (OreOperators.iterate s A D).2.1

noncomputable instance instAlgebra (D : OreOperators K A s) : Algebra K (OreAlgebra D) :=
  (OreOperators.iterate s A D).2.2

-- The constants `A → A⟨∂₁, …, ∂ₛ⟩`.
noncomputable def C : {s : ℕ} → {A : Type u} → [Ring A] → [Algebra K A] →
    (D : OreOperators K A s) → A →ₐ[K] OreAlgebra D
  | 0, A, _, _, _ => AlgHom.id K A
  | _ + 1, _, _, _, D => (C D.tail).comp D.adjoinC

-- The operators `∂₁, …, ∂ₛ`.
noncomputable def X : {s : ℕ} → {A : Type u} → [Ring A] → [Algebra K A] →
    (D : OreOperators K A s) → Fin s → OreAlgebra D
  | 0, _, _, _, _ => fun i => i.elim0
  | _ + 1, _, _, _, D => Fin.cases (C D.tail D.adjoinX) (X D.tail)

/-- **Commutation of operators and coefficients in an Ore algebra.** Let $K$ be a commutative
semiring, $A$ a ring that is a $K$-algebra and
$\mathbb{A} = A\langle \partial_1, \dots, \partial_s \rangle$ the multivariable Ore algebra of pairs
$(\sigma_i, \delta_i)$ of an injective $K$-algebra endomorphism $\sigma_i$ of $A$ and a $K$-linear
left $\sigma_i$-derivation $\delta_i$ of $A$, where $\sigma_i, \delta_i$ commute with
$\sigma_j, \delta_j$ for $i \ne j$. Then
$\partial_i\, a = \sigma_i(a)\,\partial_i + \delta_i(a)$ in $\mathbb{A}$ for all $i$ and all
$a \in A$.

Source: derived here, for the Ore algebras of F. Chyzak and B. Salvy, "Non-commutative
elimination in Ore algebras proves multivariate identities", *Journal of Symbolic Computation* 26
(1998), 187–227, §1.2 (not read; unverified). -/
theorem X_mul_C (D : OreOperators K A s) (i : Fin s) (a : A) :
    X D i * C D a = C D (D.σ i a) * X D i + C D (D.δ i a) := by
  induction s generalizing A with
  | zero => exact i.elim0
  | succ s ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · have h : D.adjoinX * D.adjoinC a =
          D.adjoinC (D.σ 0 a) * D.adjoinX + D.adjoinC (D.δ 0 a) := OreExtension.X_mul_C a
      have h' := congrArg (C D.tail) h
      rw [map_add, map_mul, map_mul] at h'
      exact h'
    · have h := ih D.tail i (D.adjoinC a)
      rw [D.tail_σ_adjoinC, D.tail_δ_adjoinC] at h
      exact h

/-- **The operators of an Ore algebra commute.** Let $K$ be a commutative semiring, $A$ a ring that
is a $K$-algebra and $\mathbb{A} = A\langle \partial_1, \dots, \partial_s \rangle$ the multivariable
Ore algebra of pairs $(\sigma_i, \delta_i)$ of an injective $K$-algebra endomorphism $\sigma_i$ of
$A$ and a $K$-linear left $\sigma_i$-derivation $\delta_i$ of $A$, where $\sigma_i, \delta_i$
commute with $\sigma_j, \delta_j$ for $i \ne j$. Then
$\partial_i \partial_j = \partial_j \partial_i$ in $\mathbb{A}$ for all $i$ and $j$.

Source: derived here, for the Ore algebras of F. Chyzak and B. Salvy, "Non-commutative
elimination in Ore algebras proves multivariate identities", *Journal of Symbolic Computation* 26
(1998), 187–227, §1.2 (not read; unverified). -/
theorem X_mul_X (D : OreOperators K A s) (i j : Fin s) : X D i * X D j = X D j * X D i := by
  induction s generalizing A with
  | zero => exact i.elim0
  | succ s ih =>
    have h (j : Fin s) : X D.tail j * C D.tail D.adjoinX = C D.tail D.adjoinX * X D.tail j := by
      rw [X_mul_C, D.tail_σ_adjoinX, D.tail_δ_adjoinX, map_zero, add_zero]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · exact (h j).symm
    · exact h i
    · exact ih D.tail i j

-- The additive map `(c_α) ↦ ∑ c_α ∂₁^α₁ ⋯ ∂ₛ^αₛ`.
noncomputable def normalForm (D : OreOperators K A s) : ((Fin s → ℕ) →₀ A) →+ OreAlgebra D :=
  Finsupp.liftAddHom fun α =>
    (AddMonoidHom.mulRight (List.ofFn fun i => X D i ^ α i).prod).comp (C D : A →+ OreAlgebra D)

theorem normalForm_single (D : OreOperators K A s) (α : Fin s → ℕ) (a : A) :
    normalForm D (single α a) = C D a * (List.ofFn fun i => X D i ^ α i).prod :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem normalForm_bijective (D : OreOperators K A s) : Function.Bijective (normalForm D) := by
  induction s generalizing A with
  | zero =>
    have hC (a : A) : (C D a : A) = a := rfl
    have h (c : (Fin 0 → ℕ) →₀ A) (α : Fin 0 → ℕ) : (normalForm D c : A) = c α := by
      have hc : c = single α (c α) :=
        Finsupp.ext fun β => by rw [Subsingleton.elim β α, single_eq_same]
      conv_lhs => rw [hc, normalForm_single, List.ofFn_zero, List.prod_nil, mul_one]
      exact hC _
    exact ⟨fun c c' hc => Finsupp.ext fun α => (h c α).symm.trans (hc.trans (h c' α)),
      fun a => ⟨single 0 (show A from a), (h _ 0).trans single_eq_same⟩⟩
  | succ s ih =>
    -- Split `α` into `α 0`, the exponent of `∂₁`, and the exponents of the other operators.
    let e : ((Fin (s + 1) → ℕ) →₀ A) ≃+ ((Fin s → ℕ) →₀ D.Adjoin) :=
      (Finsupp.domCongr ((Fin.consEquiv fun _ => ℕ).symm.trans (Equiv.prodComm _ _))).trans
        Finsupp.curryAddEquiv
    have he (α : Fin (s + 1) → ℕ) (a : A) :
        e (single α a) = single (Fin.tail α) (D.adjoinC a * D.adjoinX ^ α 0) := by
      have h : D.adjoinC a * D.adjoinX ^ α 0 = (single (α 0) a : ℕ →₀ A) :=
        (OreExtension.monomial_eq (α 0) a).symm
      rw [h]
      exact (congrArg Finsupp.curry (equivMapDomain_single _ α a)).trans (curry_single _ a)
    have h : (normalForm D.tail).comp (e : _ →+ ((Fin s → ℕ) →₀ D.Adjoin)) = normalForm D := by
      refine Finsupp.addHom_ext fun α a => Eq.trans ?_ (normalForm_single D α a).symm
      change normalForm D.tail (e (single α a)) = C D.tail (D.adjoinC a) *
        (List.ofFn fun i => (Fin.cases (C D.tail D.adjoinX) (X D.tail) i : OreAlgebra D.tail) ^
          α i).prod
      rw [he, normalForm_single, map_mul, map_pow, List.ofFn_succ, List.prod_cons, ← mul_assoc]
      rfl
    rw [← h]
    exact (ih D.tail).comp e.bijective

/-- **Normal forms in an Ore algebra.** Let $K$ be a commutative semiring, $A$ a ring that is a
$K$-algebra and $\mathbb{A} = A\langle \partial_1, \dots, \partial_s \rangle$ the multivariable Ore
algebra of pairs $(\sigma_i, \delta_i)$ of an injective $K$-algebra endomorphism $\sigma_i$ of $A$
and a $K$-linear left $\sigma_i$-derivation $\delta_i$ of $A$, where $\sigma_i, \delta_i$ commute
with $\sigma_j, \delta_j$ for $i \ne j$. For every $P \in \mathbb{A}$ there is exactly one family
$(c_\alpha)_{\alpha \in \mathbb{N}^s}$ in $A$ with only finitely many nonzero members such that
$$P = \sum_{\alpha \in \mathbb{N}^s} c_\alpha\, \partial_1^{\alpha_1} \cdots
\partial_s^{\alpha_s}.$$

Source: derived here, for the Ore algebras of F. Chyzak and B. Salvy, "Non-commutative
elimination in Ore algebras proves multivariate identities", *Journal of Symbolic Computation* 26
(1998), 187–227, §1.2 (not read; unverified). -/
theorem existsUnique_normalForm (D : OreOperators K A s) (P : OreAlgebra D) :
    ∃! c : (Fin s → ℕ) →₀ A,
      P = c.sum fun α a => C D a * (List.ofFn fun i => X D i ^ α i).prod := by
  obtain ⟨c, hc, h⟩ := (normalForm_bijective D).existsUnique P
  exact ⟨c, hc.symm, fun c' hc' => h c' hc'.symm⟩

-- The Ore algebra of a domain is a domain, as every `σᵢ` is injective.
instance instIsDomain [IsDomain A] (D : OreOperators K A s) : IsDomain (OreAlgebra D) := by
  induction s generalizing A with
  | zero => exact ‹IsDomain A›
  | succ s ih =>
    have : IsDomain D.Adjoin := (OreExtension.isDomain_and_natDegree_mul (D.σ_injective 0)).1
    exact ih D.tail

end Algebra

end OreAlgebra

namespace SigmaDerivation

-- A derivation of a commutative algebra is a left `σ`-derivation for `σ = id`.
def ofDerivation {K A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    (d : Derivation K A A) : SigmaDerivation (RingHom.id A) where
  toAddMonoidHom := d.toLinearMap.toAddMonoidHom
  map_mul' a b := (d.leibniz a b).trans (congrArg _ (mul_comm _ _))

end SigmaDerivation

namespace OreOperators

section QDerivative

open Polynomial

variable {K : Type*} [Field K] {q : K}

-- The `q`-derivative `(f(q x) - f(x)) / ((q - 1) x)` of `f ∈ K[x]`; `divX` divides `f(q x) - f(x)`,
-- whose constant coefficient is `0`, by `x`.
noncomputable def qDiff (q : K) (f : K[X]) : K[X] :=
  C (q - 1)⁻¹ * (f.comp (C q * X) - f).divX

theorem C_sub_one_mul_X_mul_qDiff (hq : q ≠ 1) (f : K[X]) :
    C (q - 1) * X * qDiff q f = f.comp (C q * X) - f := by
  have h := X_mul_divX_add (f.comp (C q * X) - f)
  have h0 : (f.comp (C q * X) - f).coeff 0 = 0 := by simp [coeff_zero_eq_eval_zero]
  rw [h0, map_zero, add_zero] at h
  rw [qDiff, mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hq), C_1, one_mul, h]

theorem eq_of_C_sub_one_mul_X_mul_eq (hq : q ≠ 1) {f g : K[X]}
    (h : C (q - 1) * X * f = C (q - 1) * X * g) : f = g :=
  mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr (sub_ne_zero.mpr hq)) X_ne_zero) h

-- The pair of `f(x) ↦ f(q x)` and the `q`-derivative on `K[x]`, a family of one pair.
noncomputable def qDerivative (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) : OreOperators K K[X] 1 where
  σ _ := aeval (C q * X)
  σ_injective _ := by
    refine Function.LeftInverse.injective (g := fun f : K[X] => f.comp (C q⁻¹ * X)) fun f => ?_
    change (f.comp (C q * X)).comp (C q⁻¹ * X) = f
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hq₀, C_1, one_mul, comp_X]
  δ _ :=
    { toFun := qDiff q
      map_zero' := by simp [qDiff]
      map_add' := fun f g => by rw [qDiff, add_comp, add_sub_add_comm, divX_add, mul_add]; rfl
      map_mul' := fun f g => by
        refine eq_of_C_sub_one_mul_X_mul_eq hq₁ ?_
        rw [C_sub_one_mul_X_mul_qDiff hq₁, mul_add, mul_left_comm, C_sub_one_mul_X_mul_qDiff hq₁,
          ← mul_assoc, C_sub_one_mul_X_mul_qDiff hq₁, mul_comp, RingHom.coe_coe, ← comp_eq_aeval]
        ring }
  δ_smul _ c f := by
    change qDiff q (c • f) = c • qDiff q f
    rw [qDiff, smul_eq_C_mul, mul_comp, C_comp, ← mul_sub, divX_C_mul, mul_left_comm, ← qDiff,
      smul_eq_C_mul]
  σ_comm i j h := absurd (Subsingleton.elim i j) h
  δ_comm i j h := absurd (Subsingleton.elim i j) h
  σ_δ_comm i j h := absurd (Subsingleton.elim i j) h

/-- **The q-dilation and the q-derivative.** Let $K$ be a field and $q \in K$ with $q \ne 0$ and
$q \ne 1$. On $K[x]$ let $\sigma(f)(x) = f(qx)$, an injective $K$-algebra endomorphism, and let
$\delta$ be the $q$-derivative
$$\delta(f)(x) = \frac{f(qx) - f(x)}{(q - 1)\,x},$$
that is $(q - 1)\,x\,\delta(f)(x) = f(qx) - f(x)$, a $K$-linear left $\sigma$-derivation. Then
$\delta(\sigma(f)) = q\,\sigma(\delta(f))$ for all $f \in K[x]$, and
$\delta(\sigma(x)) \ne \sigma(\delta(x))$. So the pair $(\sigma, \delta)$ defines an Ore algebra
$K[x]\langle \partial \rangle$ with one operator, although $\sigma$ and $\delta$ do not commute.

Source: derived here. -/
theorem qDerivative_dilation (hq₀ : q ≠ 0) (hq₁ : q ≠ 1) :
    let σ := (qDerivative hq₀ hq₁).σ 0
    let δ := (qDerivative hq₀ hq₁).δ 0
    (∀ f, σ f = f.comp (C q * X)) ∧ (∀ f, C (q - 1) * X * δ f = f.comp (C q * X) - f) ∧
      (∀ f, δ (σ f) = q • σ (δ f)) ∧ δ (σ X) ≠ σ (δ X) := by
  intro σ δ
  have h1 (f : K[X]) : C (q - 1) * X * δ f = f.comp (C q * X) - f :=
    C_sub_one_mul_X_mul_qDiff hq₁ f
  have h2 (f : K[X]) : δ (σ f) = q • σ (δ f) := by
    refine eq_of_C_sub_one_mul_X_mul_eq hq₁ ?_
    have h := congrArg (fun p => p.comp (C q * X)) (h1 f)
    simp only [mul_comp, C_comp, X_comp, sub_comp] at h
    change _ = _ * q • (δ f).comp (C q * X)
    rw [h1, show σ f = f.comp (C q * X) from rfl, ← h, smul_eq_C_mul]
    ring
  have hX : δ X = 1 := by
    refine eq_of_C_sub_one_mul_X_mul_eq hq₁ ?_
    rw [h1, X_comp, C_sub, C_1]
    ring
  refine ⟨fun _ => rfl, h1, h2, ?_⟩
  rw [h2, hX, map_one, smul_eq_C_mul, mul_one]
  exact fun h => hq₁ (C_injective h)

end QDerivative

section Polynomials

open MvPolynomial

-- The shift `f(x, n) ↦ f(x, n + 1)` of `K[x, n]`, where `x` is `X 0` and `n` is `X 1`.
noncomputable def shiftSecond (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 + 1]

theorem shiftSecond_injective (K : Type*) [CommRing K] : Function.Injective (shiftSecond K) := by
  have h : (aeval ![X 0, X 1 - 1]).comp (shiftSecond K) = AlgHom.id K _ :=
    algHom_ext fun i => by fin_cases i <;> simp [shiftSecond]
  exact Function.LeftInverse.injective (g := aeval (R := K) ![X 0, X 1 - 1])
    fun p => AlgHom.congr_fun h p

theorem shiftSecond_pderiv {K : Type*} [CommSemiring K] (p : MvPolynomial (Fin 2) K) :
    shiftSecond K (pderiv 0 p) = pderiv 0 (shiftSecond K p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shiftSecond]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [shiftSecond] at hp ⊢ <;> simp [hp]

-- The pairs `(id, ∂/∂x)` and `(f(x, n) ↦ f(x, n + 1), 0)` on `K[x, n]`.
noncomputable def differentialShift (K : Type*) [CommRing K] :
    OreOperators K (MvPolynomial (Fin 2) K) 2 where
  σ
    | 0 => AlgHom.id K _
    | 1 => shiftSecond K
  σ_injective
    | 0 => Function.injective_id
    | 1 => shiftSecond_injective K
  δ
    | 0 => SigmaDerivation.ofDerivation (pderiv 0)
    | 1 => 0
  δ_smul
    | 0 => (pderiv 0).map_smul
    | 1 => fun c _ => (smul_zero c).symm
  σ_comm
    | 0, 0, h | 1, 1, h => absurd rfl h
    | 0, 1, _ | 1, 0, _ => fun _ => rfl
  δ_comm
    | 0, 0, h | 1, 1, h => absurd rfl h
    | 0, 1, _ => fun _ => map_zero (pderiv (R := K) 0)
    | 1, 0, _ => fun _ => (map_zero (pderiv (R := K) 0)).symm
  σ_δ_comm
    | 0, 0, h | 1, 1, h => absurd rfl h
    | 0, 1, _ => fun _ => rfl
    | 1, 0, _ => shiftSecond_pderiv

-- The `q`-dilation of `K[x₁, …, xᵣ]` that replaces `xᵢ` by `q xᵢ` and fixes the other variables.
noncomputable def dilation {K : Type*} [CommSemiring K] {r : ℕ} (q : K) (i : Fin r) :
    MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin r) K :=
  aeval (Function.update X i (C q * X i))

theorem dilation_X_self {K : Type*} [CommSemiring K] {r : ℕ} (q : K) (i : Fin r) :
    dilation q i (X i) = C q * X i := by
  simp [dilation]

theorem dilation_X_of_ne {K : Type*} [CommSemiring K] {r : ℕ} (q : K) {i j : Fin r}
    (h : j ≠ i) : dilation q i (X j) = X j := by
  simp [dilation, h]

theorem dilation_injective {K : Type*} [Field K] {r : ℕ} {q : K} (hq : q ≠ 0) (i : Fin r) :
    Function.Injective (dilation q i) := by
  have h : (dilation q⁻¹ i).comp (dilation q i) = AlgHom.id K _ := algHom_ext fun j => by
    obtain rfl | hj := eq_or_ne j i
    · rw [AlgHom.comp_apply, dilation_X_self, map_mul, dilation_X_self, algHom_C, algebraMap_eq,
        ← mul_assoc, ← C_mul, mul_inv_cancel₀ hq, C_1, one_mul, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, dilation_X_of_ne q hj, dilation_X_of_ne _ hj, AlgHom.id_apply]
  exact Function.LeftInverse.injective (g := dilation q⁻¹ i) fun p => AlgHom.congr_fun h p

theorem dilation_comm {K : Type*} [CommSemiring K] {r : ℕ} (q : K) (i j : Fin r)
    (p : MvPolynomial (Fin r) K) :
    dilation q i (dilation q j p) = dilation q j (dilation q i p) := by
  obtain rfl | h := eq_or_ne i j
  · rfl
  refine AlgHom.congr_fun (φ₁ := (dilation q i).comp (dilation q j))
    (φ₂ := (dilation q j).comp (dilation q i)) (algHom_ext fun k => ?_) p
  obtain rfl | hi := eq_or_ne k i
  · simp [dilation, h]
  · obtain rfl | hj := eq_or_ne k j <;> simp [dilation, *]

-- The pairs `(σᵢ, 0)` on `K[x₁, …, xᵣ]`, where `σᵢ` replaces `xᵢ` by `q xᵢ`.
noncomputable def qShift {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (r : ℕ) :
    OreOperators K (MvPolynomial (Fin r) K) r where
  σ := dilation q
  σ_injective := dilation_injective hq
  δ _ := 0
  δ_smul _ c _ := (smul_zero c).symm
  σ_comm i j _ := dilation_comm q i j
  δ_comm _ _ _ _ := rfl
  σ_δ_comm i _ _ _ := map_zero (dilation q i)

end Polynomials

end OreOperators

namespace OreAlgebra

open OreOperators

/-- **The mixed differential-shift algebra.** Let $K$ be a commutative ring (for example a field of
characteristic $0$). On the polynomial ring $K[x, n]$ take the pairs
$(\mathrm{id}, \partial/\partial x)$ and $(\sigma, 0)$ with $\sigma(f)(x, n) = f(x, n + 1)$. Their
multivariable Ore algebra $K[x, n]\langle D_x, S_n \rangle$, with $D_x$ the operator of the first
pair and $S_n$ that of the second, satisfies
$$D_x x = x D_x + 1, \qquad S_n n = (n + 1) S_n,$$
and all other pairs among $x, n, D_x, S_n$ commute: $D_x n = n D_x$, $S_n x = x S_n$,
$D_x S_n = S_n D_x$ and $x n = n x$.

Source: derived here, for an instance of the Ore algebras of F. Chyzak and B. Salvy,
"Non-commutative elimination in Ore algebras proves multivariate identities", *Journal of
Symbolic Computation* 26 (1998), 187–227, §1.2 (not read; unverified). -/
theorem differentialShift_relations (K : Type*) [CommRing K] :
    let D := X (differentialShift K) 0
    let S := X (differentialShift K) 1
    let x := C (differentialShift K) (MvPolynomial.X 0)
    let n := C (differentialShift K) (MvPolynomial.X 1)
    D * x = x * D + 1 ∧ S * n = (n + 1) * S ∧
      D * n = n * D ∧ S * x = x * S ∧ D * S = S * D ∧ x * n = n * x := by
  have h (i : Fin 2) (a : MvPolynomial (Fin 2) K) := X_mul_C (differentialShift K) i a
  have h0 (i : Fin 2) : (differentialShift K).σ 0 (MvPolynomial.X i) = MvPolynomial.X i := rfl
  have h1 (i : Fin 2) : (differentialShift K).σ 1 (MvPolynomial.X i) =
      ![MvPolynomial.X 0, MvPolynomial.X 1 + 1] i := MvPolynomial.aeval_X _ i
  have d0 (i : Fin 2) : (differentialShift K).δ 0 (MvPolynomial.X i) =
      MvPolynomial.pderiv 0 (MvPolynomial.X i) := rfl
  have d1 (a : MvPolynomial (Fin 2) K) : (differentialShift K).δ 1 a = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, X_mul_X _ 0 1, ?_⟩
  · rw [h, h0, d0, MvPolynomial.pderiv_X_self, map_one]
  · rw [h, h1, d1, map_zero, add_zero]
    simp
  · rw [h, h0, d0, MvPolynomial.pderiv_X_of_ne (by decide), map_zero, add_zero]
  · rw [h, h1, d1, map_zero, add_zero]
    simp
  · rw [← map_mul, mul_comm, map_mul]

/-- **q-shift algebras.** Let $K$ be a field, $q \in K$ with $q \ne 0$ and $r \in \mathbb{N}$. On
the polynomial ring $K[x_1, \dots, x_r]$ take the pairs $(\sigma_1, 0), \dots, (\sigma_r, 0)$, where
$\sigma_i$ is the $K$-algebra endomorphism with $\sigma_i(x_i) = q x_i$ and $\sigma_i(x_j) = x_j$
for $j \ne i$. Their multivariable Ore algebra
$K[x_1, \dots, x_r]\langle Q_1, \dots, Q_r \rangle$, with $Q_i$ the operator of the pair
$(\sigma_i, 0)$, satisfies $Q_i x_i = q\, x_i Q_i$ for all $i$, $Q_i x_j = x_j Q_i$ for all
$j \ne i$, and $Q_i Q_j = Q_j Q_i$ for all $i$ and $j$. For $r = 2$ and the field $K = k(q)$ of
rational functions in $q$ over a field $k$ this is $k(q)[x, y]\langle Q_x, Q_y \rangle$.

Source: derived here, for an instance of the Ore algebras of F. Chyzak and B. Salvy,
"Non-commutative elimination in Ore algebras proves multivariate identities", *Journal of
Symbolic Computation* 26 (1998), 187–227, §1.2 (not read; unverified). -/
theorem qShift_relations {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (r : ℕ) :
    let Q := X (qShift hq r)
    let x := fun i => C (qShift hq r) (MvPolynomial.X i)
    (∀ i, Q i * x i = q • (x i * Q i)) ∧ (∀ i j, j ≠ i → Q i * x j = x j * Q i) ∧
      ∀ i j, Q i * Q j = Q j * Q i := by
  have h (i : Fin r) (a : MvPolynomial (Fin r) K) :
      X (qShift hq r) i * C (qShift hq r) a = C (qShift hq r) (dilation q i a) * X _ i := by
    rw [X_mul_C, show (qShift hq r).δ i a = 0 from rfl, map_zero, add_zero]
    rfl
  refine ⟨fun i => ?_, fun i j hij => ?_, X_mul_X _⟩
  · rw [h, dilation_X_self, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_mul_assoc]
  · rw [h, dilation_X_of_ne q hij]

end OreAlgebra
