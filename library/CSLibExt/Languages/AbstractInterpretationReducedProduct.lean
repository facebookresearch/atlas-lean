/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Reduced product of abstract domains

Let `C`, `A₁` and `A₂` be complete lattices, with Galois connections `α₁ ⊣ γ₁` between `C` and
`A₁` and `α₂ ⊣ γ₂` between `C` and `A₂`. The Cartesian product `A₁ × A₂`, with the componentwise
order, abstracts `C` through `prodAbstraction`, which sends `c` to `(α₁ c, α₂ c)`, and
`prodConcretization`, which sends `(a₁, a₂)` to `γ₁ a₁ ⊓ γ₂ a₂`. The optimal reduction
`optimalReduction` sends a pair to the infimum of the pairs whose concretization lies above its
concretization, and it is the pair of the two abstractions of that concretization
(`optimalReduction_eq`). The reduced product `reducedProduct` is the image of the optimal
reduction, which is the set of its fixed points (`reducedProduct_eq_setOf_fixed`).

The same construction works for an indexed family of abstract domains, with the concretization
of a family of abstract values the infimum of their concretizations (`piAbstraction`,
`piConcretization`, `piOptimalReduction`, `piReducedProduct`, `piOptimalReduction_eq` and
`piReducedProduct_eq_setOf_fixed`).

## Main definitions

* `prodAbstraction` and `prodConcretization`: the Cartesian product abstraction.
* `optimalReduction`: the optimal reduction operator.
* `reducedProduct`: the reduced product.
* `piAbstraction`, `piConcretization`, `piOptimalReduction` and `piReducedProduct`: the same for an
  indexed family of abstract domains.

## Main results

* `optimalReduction_eq` and `piOptimalReduction_eq`: under Galois connections, the optimal
  reduction of an abstract value is the abstraction of its concretization.
* `reducedProduct_eq_setOf_fixed` and `piReducedProduct_eq_setOf_fixed`: under Galois connections,
  the reduced product is the set of fixed points of the optimal reduction.

## Implementation notes

* The definitions take plain maps, and the theorems take the Galois connections as hypotheses;
  `GaloisConnection` makes both maps monotone.
* The products `A₁ × A₂` and `∀ i, A i` carry Mathlib's componentwise order and complete-lattice
  structure, and the reduced product is a set of pairs, ordered as a subtype of `A₁ × A₂`.

## References

* [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
  (not read; unverified)][cousot1979systematic]
-/

@[expose] public section

namespace Cslib.AbstractInterpretation

section Binary

variable {C A₁ A₂ : Type*}

/-- **Cartesian product abstraction.** For maps $\alpha_1 : C \to A_1$ and $\alpha_2 : C \to A_2$,
the product abstraction $\alpha_\times : C \to A_1 \times A_2$ sends $c$ to
$(\alpha_1(c), \alpha_2(c))$. The definition requires neither complete lattices nor Galois
connections.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
def prodAbstraction (α₁ : C → A₁) (α₂ : C → A₂) (c : C) : A₁ × A₂ :=
  (α₁ c, α₂ c)

/-- **Cartesian product concretization.** For maps $\gamma_1 : A_1 \to C$ and
$\gamma_2 : A_2 \to C$ into a type $C$ with a binary meet $\sqcap$, the product concretization
$\gamma_\times : A_1 \times A_2 \to C$ sends $(a_1, a_2)$ to $\gamma_1(a_1) \sqcap \gamma_2(a_2)$.
The definition requires neither complete lattices nor Galois connections.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
def prodConcretization [Min C] (γ₁ : A₁ → C) (γ₂ : A₂ → C) (a : A₁ × A₂) : C :=
  γ₁ a.1 ⊓ γ₂ a.2

variable [CompleteLattice C] [CompleteLattice A₁] [CompleteLattice A₂]

/-- **Optimal reduction operator.** Let $C$, $A_1$ and $A_2$ be complete lattices, and order
$A_1 \times A_2$ componentwise. For maps $\gamma_1 : A_1 \to C$ and $\gamma_2 : A_2 \to C$, the
optimal reduction $\rho : A_1 \times A_2 \to A_1 \times A_2$ sends $(a_1, a_2)$ to the infimum
in $A_1 \times A_2$ of the pairs $(b_1, b_2)$ with
$\gamma_\times(a_1, a_2) \sqsubseteq \gamma_\times(b_1, b_2)$, where $\gamma_\times$ is the
product concretization. With Galois connections $(\alpha_1, \gamma_1)$ and
$(\alpha_2, \gamma_2)$, it is $(\alpha_1(\gamma_\times(a_1, a_2)), \alpha_2(\gamma_\times(a_1,
a_2)))$ (`optimalReduction_eq`); the definition does not require Galois connections.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
def optimalReduction (γ₁ : A₁ → C) (γ₂ : A₂ → C) (a : A₁ × A₂) : A₁ × A₂ :=
  sInf {b | prodConcretization γ₁ γ₂ a ≤ prodConcretization γ₁ γ₂ b}

/-- **Reduced product.** Let $C$, $A_1$ and $A_2$ be complete lattices, and order
$A_1 \times A_2$ componentwise. For maps $\gamma_1 : A_1 \to C$ and $\gamma_2 : A_2 \to C$, the
reduced product $A_1 \otimes A_2$ is the image $\rho(A_1 \times A_2)$ of the optimal reduction
$\rho$, ordered as a subset of $A_1 \times A_2$. With Galois connections $(\alpha_1, \gamma_1)$
and $(\alpha_2, \gamma_2)$, it is the set of the pairs $(a_1, a_2)$ with
$\rho(a_1, a_2) = (a_1, a_2)$ (`reducedProduct_eq_setOf_fixed`); the definition does not require
Galois connections.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
def reducedProduct (γ₁ : A₁ → C) (γ₂ : A₂ → C) : Set (A₁ × A₂) :=
  Set.range (optimalReduction γ₁ γ₂)

variable {α₁ : C → A₁} {γ₁ : A₁ → C} {α₂ : C → A₂} {γ₂ : A₂ → C}

/-- **The optimal reduction is the abstraction of the concretization.** Let $C$, $A_1$ and $A_2$
be complete lattices with Galois connections $(\alpha_1, \gamma_1)$ between $C$ and $A_1$ and
$(\alpha_2, \gamma_2)$ between $C$ and $A_2$. For every $(a_1, a_2) \in A_1 \times A_2$, the
optimal reduction $\rho(a_1, a_2)$, the infimum of the pairs $(b_1, b_2)$ with
$\gamma_\times(a_1, a_2) \sqsubseteq \gamma_\times(b_1, b_2)$, is
$(\alpha_1(\gamma_\times(a_1, a_2)), \alpha_2(\gamma_\times(a_1, a_2)))$.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
theorem optimalReduction_eq (gc₁ : GaloisConnection α₁ γ₁) (gc₂ : GaloisConnection α₂ γ₂)
    (a : A₁ × A₂) :
    optimalReduction γ₁ γ₂ a = prodAbstraction α₁ α₂ (prodConcretization γ₁ γ₂ a) := by
  refine (IsLeast.isGLB ⟨le_inf (gc₁.le_u_l _) (gc₂.le_u_l _), fun b hb => ?_⟩).sInf_eq
  exact ⟨gc₁.l_le (hb.trans inf_le_left), gc₂.l_le (hb.trans inf_le_right)⟩

/-- **The optimal reduction is idempotent.** Let $C$, $A_1$ and $A_2$ be complete lattices with
Galois connections $(\alpha_1, \gamma_1)$ between $C$ and $A_1$ and $(\alpha_2, \gamma_2)$
between $C$ and $A_2$. Then $\rho(\rho(a_1, a_2)) = \rho(a_1, a_2)$ for every
$(a_1, a_2) \in A_1 \times A_2$, where $\rho$ is the optimal reduction.

Source: derived here. -/
theorem optimalReduction_optimalReduction (gc₁ : GaloisConnection α₁ γ₁)
    (gc₂ : GaloisConnection α₂ γ₂) (a : A₁ × A₂) :
    optimalReduction γ₁ γ₂ (optimalReduction γ₁ γ₂ a) = optimalReduction γ₁ γ₂ a := by
  rw [optimalReduction_eq gc₁ gc₂ (optimalReduction γ₁ γ₂ a), optimalReduction_eq gc₁ gc₂ a]
  generalize prodConcretization γ₁ γ₂ a = c
  have hc : c ≤ γ₁ (α₁ c) ⊓ γ₂ (α₂ c) := le_inf (gc₁.le_u_l c) (gc₂.le_u_l c)
  refine Prod.ext (le_antisymm ?_ (gc₁.monotone_l hc)) (le_antisymm ?_ (gc₂.monotone_l hc))
  · exact (gc₁.monotone_l (inf_le_left : γ₁ (α₁ c) ⊓ γ₂ (α₂ c) ≤ _)).trans (gc₁.l_u_le _)
  · exact (gc₂.monotone_l (inf_le_right : γ₁ (α₁ c) ⊓ γ₂ (α₂ c) ≤ _)).trans (gc₂.l_u_le _)

/-- **The reduced product is the set of fixed points of the optimal reduction.** Let $C$, $A_1$
and $A_2$ be complete lattices with Galois connections $(\alpha_1, \gamma_1)$ between $C$ and
$A_1$ and $(\alpha_2, \gamma_2)$ between $C$ and $A_2$. Then the reduced product
$A_1 \otimes A_2 = \rho(A_1 \times A_2)$ is the set of the pairs $(a_1, a_2)$ with
$\rho(a_1, a_2) = (a_1, a_2)$, where $\rho$ is the optimal reduction.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
theorem reducedProduct_eq_setOf_fixed (gc₁ : GaloisConnection α₁ γ₁)
    (gc₂ : GaloisConnection α₂ γ₂) :
    reducedProduct γ₁ γ₂ = {a | optimalReduction γ₁ γ₂ a = a} := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact optimalReduction_optimalReduction gc₁ gc₂ b
  · exact fun h => ⟨a, h⟩

end Binary

section Indexed

variable {C ι : Type*} {A : ι → Type*}

/-- **Product abstraction of an indexed family.** For maps $\alpha_i : C \to A_i$, $i \in I$, the
product abstraction sends $c$ to the family $(\alpha_i(c))_{i \in I}$. The definition requires
neither complete lattices nor Galois connections.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
def piAbstraction (α : ∀ i, C → A i) (c : C) : ∀ i, A i :=
  fun i => α i c

/-- **Product concretization of an indexed family.** For maps $\gamma_i : A_i \to C$, $i \in I$,
into a type $C$ with infima, the product concretization sends a family $(a_i)_{i \in I}$ to the
infimum $\bigsqcap_{i \in I} \gamma_i(a_i)$. The definition requires neither complete lattices nor
Galois connections.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
def piConcretization [InfSet C] (γ : ∀ i, A i → C) (a : ∀ i, A i) : C :=
  ⨅ i, γ i (a i)

variable [CompleteLattice C] [∀ i, CompleteLattice (A i)]

/-- **Optimal reduction operator of an indexed family.** Let $C$ and $A_i$, $i \in I$, be
complete lattices, and order $\prod_{i \in I} A_i$ componentwise. For maps
$\gamma_i : A_i \to C$, the optimal reduction sends a family $a$ to the infimum in
$\prod_{i \in I} A_i$ of the families $b$ with $\gamma_\times(a) \sqsubseteq \gamma_\times(b)$,
where $\gamma_\times$ is the product concretization. With Galois connections
$(\alpha_i, \gamma_i)$, it is the family $(\alpha_i(\gamma_\times(a)))_{i \in I}$
(`piOptimalReduction_eq`); the definition does not require Galois connections.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
def piOptimalReduction (γ : ∀ i, A i → C) (a : ∀ i, A i) : ∀ i, A i :=
  sInf {b | piConcretization γ a ≤ piConcretization γ b}

/-- **Reduced product of an indexed family.** Let $C$ and $A_i$, $i \in I$, be complete
lattices, and order $\prod_{i \in I} A_i$ componentwise. For maps $\gamma_i : A_i \to C$, the
reduced product is the image of the optimal reduction, ordered as a subset of
$\prod_{i \in I} A_i$. With Galois connections $(\alpha_i, \gamma_i)$, it is the set of the
fixed points of the optimal reduction (`piReducedProduct_eq_setOf_fixed`); the definition does
not require Galois connections.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
def piReducedProduct (γ : ∀ i, A i → C) : Set (∀ i, A i) :=
  Set.range (piOptimalReduction γ)

variable {α : ∀ i, C → A i} {γ : ∀ i, A i → C}

/-- **The optimal reduction of an indexed family is the abstraction of the concretization.** Let
$C$ and $A_i$, $i \in I$, be complete lattices with Galois connections $(\alpha_i, \gamma_i)$
between $C$ and $A_i$. For every family $a \in \prod_{i \in I} A_i$, the optimal reduction of
$a$, the infimum of the families $b$ with $\gamma_\times(a) \sqsubseteq \gamma_\times(b)$, is
$(\alpha_i(\gamma_\times(a)))_{i \in I}$.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
theorem piOptimalReduction_eq (gc : ∀ i, GaloisConnection (α i) (γ i)) (a : ∀ i, A i) :
    piOptimalReduction γ a = piAbstraction α (piConcretization γ a) := by
  refine (IsLeast.isGLB ⟨le_iInf fun i => (gc i).le_u_l _, fun b hb => ?_⟩).sInf_eq
  exact fun i => (gc i).l_le (hb.trans (iInf_le _ i))

/-- **The optimal reduction of an indexed family is idempotent.** Let $C$ and $A_i$, $i \in I$,
be complete lattices with Galois connections $(\alpha_i, \gamma_i)$ between $C$ and $A_i$. Then
the optimal reduction $\rho$ satisfies $\rho(\rho(a)) = \rho(a)$ for every family
$a \in \prod_{i \in I} A_i$.

Source: derived here. -/
theorem piOptimalReduction_piOptimalReduction (gc : ∀ i, GaloisConnection (α i) (γ i))
    (a : ∀ i, A i) :
    piOptimalReduction γ (piOptimalReduction γ a) = piOptimalReduction γ a := by
  rw [piOptimalReduction_eq gc (piOptimalReduction γ a), piOptimalReduction_eq gc a]
  generalize piConcretization γ a = c
  have hc : c ≤ ⨅ j, γ j (α j c) := le_iInf fun j => (gc j).le_u_l c
  funext i
  exact le_antisymm (((gc i).monotone_l (iInf_le (fun j => γ j (α j c)) i)).trans
    ((gc i).l_u_le _)) ((gc i).monotone_l hc)

/-- **The reduced product of an indexed family is the set of fixed points of the optimal
reduction.** Let $C$ and $A_i$, $i \in I$, be complete lattices with Galois connections
$(\alpha_i, \gamma_i)$ between $C$ and $A_i$. Then the reduced product, the image of the
optimal reduction $\rho$, is the set of the families $a$ with $\rho(a) = a$.

Source: [P. Cousot and R. Cousot, *Systematic design of program analysis frameworks* (§10.1)
(not read; unverified)][cousot1979systematic]. -/
theorem piReducedProduct_eq_setOf_fixed (gc : ∀ i, GaloisConnection (α i) (γ i)) :
    piReducedProduct γ = {a | piOptimalReduction γ a = a} := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact piOptimalReduction_piOptimalReduction gc b
  · exact fun h => ⟨a, h⟩

end Indexed

end Cslib.AbstractInterpretation
