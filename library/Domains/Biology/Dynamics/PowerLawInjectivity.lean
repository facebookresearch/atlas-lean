/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Dynamics.PolynomialNetworks.RealExponent

/-!
# Power-law kinetics and injectivity of networks of interacting species

A network of interacting species with $n$ species and $m$ reactions has a real $n \times m$
stoichiometric matrix $A$, and its concentrations evolve by $\dot c = A K(c)$ for a kinetics $K$.
A power-law kinetics is $K_j(c) = k_j c^{v_j} = k_j \prod_i c_i^{v_{j i}}$, given by a rate vector
$\kappa = (k_1, \dots, k_m)$ and a kinetic order, the real $m \times n$ matrix $V$ with rows $v_j$;
mass-action kinetics is the case where the rows of $V$ are the sources of the reactions.

The species formation rate function $A K(c)$ is the mass-action vector field with real powers of
main's reaction networks with real exponents (`RealExponentNetwork.massActionField`), for the
network `network A V` whose reaction $j$ has source $v_j$ and product $v_j$ plus the column $j$ of
$A$ (`massActionField_network`); its stoichiometric subspace is the image of $A$
(`stoichiometricSubspace_network`). This module defines that network, the power-law kinetics,
injectivity of $A$ over the power-law kinetics with a fixed kinetic order, reduced bases of
$\operatorname{im}(A)^\perp$, the extended rate function, and the products of minors
$\det(A_{I,J}) \det(V_{J,I})$ in which Wiuf and Feliu state their determinant criteria for
injectivity. The criteria themselves are stated in
`WantedExt.Biology.Dynamics.PowerLawInjectivityWanted`.

## Main definitions

* `network A V`: the real-exponent network of `A` and `V`; its mass-action field
  `(network A V).massActionField κ` is the species formation rate function.
* `powerLawKinetics κ V c`: the vector of the rates $k_j c^{v_j}$.
* `IsInjectiveOver A V`: $A$ is injective over the power-law kinetics with kinetic order `V`.
* `IsReducedBasis A hd ω`: `ω` is a reduced basis of $\operatorname{im}(A)^\perp$.
* `extendedRate A ω κ V c`: the extended rate function, whose first `d` components are the
  conservation laws $\omega^i \cdot c$.
* `minorProduct A V I J hI hJ`: the product $\det(A_{I,J}) \det(V_{J,I})$.

## Main results

* `massActionField_network`: the mass-action field of `network A V` is $c \mapsto A K(c)$.
* `stoichiometricSubspace_network`: its stoichiometric subspace is the image of $A$.
* `eq_of_isInjectiveOver`: if $A$ is injective over the power-law kinetics with kinetic order
  `V`, two positive steady states in one stoichiometric class are equal.

## Conventions

Species and reactions are indexed by `Fin n` and `Fin m`. Powers with real exponents are the real
power function `Real.rpow`; the statements use them at vectors with positive entries. A reduced
basis of $\operatorname{im}(A)^\perp$ is taken with respect to the given order of the species: its
first `d` coordinates form an identity block. The source reorders the species so that such a basis
exists; statements here take the reduced basis as a hypothesis.

## References

* C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
  multistationarity in networks of interacting species*, arXiv:1202.3621v3, Sections 3–8.
-/

public section

namespace Domains.Biology.Dynamics.PowerLawInjectivity

open Matrix
open MathlibExt.Biology.Dynamics (RealExponentNetwork)

variable {n m : ℕ}

/-- **Real-exponent network of a stoichiometric matrix and a kinetic order.** For a real
$n \times m$ matrix $A$ and a real $m \times n$ kinetic order $V$ with rows $v_j$, the reaction
network with real exponents on $n$ species and $m$ reactions whose reaction $j$ has source complex
$v_j$ and product complex $v_j + A_{\cdot j}$, the row $j$ of $V$ plus the column $j$ of $A$.

Source: C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
multistationarity in networks of interacting species*, arXiv:1202.3621v3, Section 4 (the systems
$\dot c = A K(c)$ for a real matrix $A$) and Definition 7.1 (power-law kinetics); the network is
introduced here. -/
def network (A : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin n) ℝ) :
    RealExponentNetwork (Fin n) (Fin m) where
  src j := V j
  prod j := V j + fun i => A i j

-- Unfolds the sources of `network`.
theorem network_src (A : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    (network A V).src j = V j := by
  rw [network]

-- Unfolds the products of `network`.
theorem network_prod (A : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    (network A V).prod j = V j + fun i => A i j := by
  rw [network]

/-- **Power-law kinetics.** For $n$ species and $m$ reactions, a rate vector
$\kappa = (k_1, \dots, k_m)$ and a kinetic order $V$, a real $m \times n$ matrix with rows $v_j$,
the vector of the rates $k_j c^{v_j}$ at a vector $c$ of concentrations, where
$c^{v_j} = \prod_i c_i^{v_{j i}}$ is the power law of $v_j$, with real exponents. The powers are
those of `Real.rpow`, which gives $0$ at a zero concentration with a negative exponent, where the
source's power law is undefined.

Source: C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
multistationarity in networks of interacting species*, arXiv:1202.3621v3, Definition 7.1
(power-law kinetics, defined there for positive rate constants on the common domain of the power
laws). -/
noncomputable def powerLawKinetics (κ : Fin m → ℝ) (V : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ) : Fin m → ℝ :=
  fun j => κ j * ∏ i, c i ^ V j i

-- Unfolds `powerLawKinetics`.
theorem powerLawKinetics_apply (κ : Fin m → ℝ) (V : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    (j : Fin m) : powerLawKinetics κ V c j = κ j * ∏ i, c i ^ V j i := by
  rw [powerLawKinetics]

/-- **Injectivity over power-law kinetics with a fixed kinetic order.** A real $n \times m$ matrix
$A$ is injective over the power-law kinetics with kinetic order $V$ if, for every rate vector
$\kappa$ with positive entries, the species formation rate function $f_{\kappa, V}(c) = A K(c)$, the
mass-action field with real powers of `network A V`, takes different values at any two distinct
vectors $a, b \in \mathbb R^n_{>0}$ that are stoichiometrically compatible: $a - b$ lies in the
image of $A$.

Source: C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
multistationarity in networks of interacting species*, arXiv:1202.3621v3, Definition 6.5(i)
(injectivity over a set of kinetics), for the set of the power-law kinetics with kinetic order $V$
(Section 7), with stoichiometric compatibility from Section 3. -/
def IsInjectiveOver (A : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ κ : Fin m → ℝ, (∀ j, 0 < κ j) → ∀ a b : Fin n → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    a - b ∈ LinearMap.range A.mulVecLin →
      (network A V).massActionField κ a = (network A V).massActionField κ b → a = b

-- Unfolds `IsInjectiveOver`.
theorem isInjectiveOver_iff (A : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin n) ℝ) :
    IsInjectiveOver A V ↔
      ∀ κ : Fin m → ℝ, (∀ j, 0 < κ j) → ∀ a b : Fin n → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
        a - b ∈ LinearMap.range A.mulVecLin →
          (network A V).massActionField κ a = (network A V).massActionField κ b → a = b :=
  Iff.rfl

/-- **Reduced basis of the orthogonal complement of the image.** For a real $n \times m$ matrix
$A$ and $d \le n$, vectors $\omega^1, \dots, \omega^d \in \mathbb R^n$ form a reduced basis of
$\operatorname{im}(A)^\perp$ when they form a basis of the space of the vectors orthogonal to every
column of $A$, the kernel of $A^{\mathsf T}$, and $\omega^i_i = 1$ and $\omega^i_j = 0$ for every
other index $j \le d$.

Source: C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
multistationarity in networks of interacting species*, arXiv:1202.3621v3, Definition 5.1 (reduced
bases), for the image of $A$ as in Section 6. -/
def IsReducedBasis (A : Matrix (Fin n) (Fin m) ℝ) {d : ℕ} (hd : d ≤ n) (ω : Fin d → Fin n → ℝ) :
    Prop :=
  LinearIndependent ℝ ω ∧ Submodule.span ℝ (Set.range ω) = LinearMap.ker A.transpose.mulVecLin ∧
    ∀ i j : Fin d, ω i (Fin.castLE hd j) = if i = j then 1 else 0

-- Unfolds `IsReducedBasis`.
theorem isReducedBasis_iff (A : Matrix (Fin n) (Fin m) ℝ) {d : ℕ} (hd : d ≤ n)
    (ω : Fin d → Fin n → ℝ) :
    IsReducedBasis A hd ω ↔
      LinearIndependent ℝ ω ∧
        Submodule.span ℝ (Set.range ω) = LinearMap.ker A.transpose.mulVecLin ∧
          ∀ i j : Fin d, ω i (Fin.castLE hd j) = if i = j then 1 else 0 :=
  Iff.rfl

/-- **Extended rate function.** For a real $n \times m$ matrix $A$, vectors
$\omega^1, \dots, \omega^d$ for $d \le n$ (a reduced basis of $\operatorname{im}(A)^\perp$), a rate
vector $\kappa$ and a kinetic order $V$, the function
$\tilde f_{\kappa, V}(c) = (\omega^1 \cdot c, \dots, \omega^d \cdot c, f_{\kappa, V, d+1}(c),
\dots, f_{\kappa, V, n}(c))$: the species formation rate function $f_{\kappa, V}(c) = A K(c)$, the
mass-action field with real powers of `network A V`, with its first $d$ components replaced by the
conservation laws $\omega^i \cdot c$.

Source: C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
multistationarity in networks of interacting species*, arXiv:1202.3621v3, Definition 6.1 (the
extended rate function), for power-law kinetics. -/
noncomputable def extendedRate (A : Matrix (Fin n) (Fin m) ℝ) {d : ℕ} (ω : Fin d → Fin n → ℝ)
    (κ : Fin m → ℝ) (V : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if h : (i : ℕ) < d then ω ⟨i, h⟩ ⬝ᵥ c else (network A V).massActionField κ c i

-- Unfolds `extendedRate`.
theorem extendedRate_apply (A : Matrix (Fin n) (Fin m) ℝ) {d : ℕ} (ω : Fin d → Fin n → ℝ)
    (κ : Fin m → ℝ) (V : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (i : Fin n) :
    extendedRate A ω κ V c i =
      if h : (i : ℕ) < d then ω ⟨i, h⟩ ⬝ᵥ c else (network A V).massActionField κ c i := by
  rw [extendedRate]

/-- **Products of minors.** For a real $n \times m$ matrix $A$, a real $m \times n$ matrix $V$, a
set $I$ of $s$ species and a set $J$ of $s$ reactions, the product $\det(A_{I,J}) \det(V_{J,I})$
of the minor of $A$ with rows $I$ and columns $J$ and the minor of $V$ with rows $J$ and columns
$I$, rows and columns listed in increasing order.

Source: C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
multistationarity in networks of interacting species*, arXiv:1202.3621v3, Section 5 (the
submatrices $B_{I,J}$) and Propositions 8.2 and 8.4 (the products
$\det(A_{I,J}) \det(V_{J,I})$). -/
noncomputable def minorProduct (A : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin n) ℝ)
    {s : ℕ} (I : Finset (Fin n)) (J : Finset (Fin m)) (hI : I.card = s) (hJ : J.card = s) : ℝ :=
  (A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det *
    (V.submatrix (J.orderEmbOfFin hJ) (I.orderEmbOfFin hI)).det

-- Unfolds `minorProduct`.
theorem minorProduct_def (A : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) (Fin n) ℝ) {s : ℕ}
    (I : Finset (Fin n)) (J : Finset (Fin m)) (hI : I.card = s) (hJ : J.card = s) :
    minorProduct A V I J hI hJ =
      (A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det *
        (V.submatrix (J.orderEmbOfFin hJ) (I.orderEmbOfFin hI)).det := by
  rw [minorProduct]

/-- **The mass-action field of the network is the species formation rate function.** For a real
$n \times m$ matrix $A$, a rate vector $\kappa$ and a kinetic order $V$ with rows $v_j$, the
mass-action field with real powers of the network whose reaction $j$ has source $v_j$ and product
$v_j + A_{\cdot j}$ is the species formation rate function of the power-law kinetics:
$\sum_j k_j c^{v_j} A_{\cdot j} = A K(c)$, where $K(c)$ is the vector of the rates
$k_j c^{v_j}$.

Source: C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
multistationarity in networks of interacting species*, arXiv:1202.3621v3, Definition 3.6 and
Section 4 (the species formation rate function $f_{A, K}(c) = A K(c) = \sum_j K_j(c) (y'_j - y_j)$)
and Definition 7.1 (power-law kinetics); the identity with the mass-action field of the network is
derived here. -/
theorem massActionField_network (A : Matrix (Fin n) (Fin m) ℝ) (κ : Fin m → ℝ)
    (V : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    (network A V).massActionField κ c = A *ᵥ powerLawKinetics κ V c := by
  funext i
  simp only [RealExponentNetwork.massActionField, RealExponentNetwork.reactionVector, network_src,
    network_prod, Matrix.mulVec, dotProduct, powerLawKinetics_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The stoichiometric subspace of the network is the image of the matrix.** For a real
$n \times m$ matrix $A$ and a kinetic order $V$, the stoichiometric subspace of the network whose
reaction $j$ has source $v_j$ and product $v_j + A_{\cdot j}$, the span of its reaction vectors, is
the image $\operatorname{im} A$ of $A$.

Source: derived here. -/
theorem stoichiometricSubspace_network (A : Matrix (Fin n) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    (network A V).stoichiometricSubspace = LinearMap.range A.mulVecLin := by
  rw [RealExponentNetwork.stoichiometricSubspace, Matrix.range_mulVecLin]
  congr 1
  ext v
  simp only [Set.mem_range, RealExponentNetwork.reactionVector, network_src, network_prod,
    add_sub_cancel_left]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, rfl⟩

/-- **Injectivity precludes multiple positive steady states.** Let a real $n \times m$ matrix $A$
be injective over the power-law kinetics with kinetic order $V$. For every rate vector $\kappa$
with positive entries, two steady states $a, b \in \mathbb R^n_{>0}$ of
$\dot c = f_{\kappa, V}(c) = A K(c)$, the mass-action field with real powers of `network A V`, in
one stoichiometric class, $a - b \in \operatorname{im} A$, are equal.

Source: C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
multistationarity in networks of interacting species*, arXiv:1202.3621v3, the paragraph after
Definition 6.5 (injectivity precludes the capacity for multiple steady states). -/
theorem eq_of_isInjectiveOver {A : Matrix (Fin n) (Fin m) ℝ} {V : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsInjectiveOver A V) {κ : Fin m → ℝ} (hκ : ∀ j, 0 < κ j) {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hab : a - b ∈ LinearMap.range A.mulVecLin)
    (hfa : (network A V).massActionField κ a = 0) (hfb : (network A V).massActionField κ b = 0) :
    a = b :=
  hA κ hκ a b ha hb hab (hfa.trans hfb.symm)

end Domains.Biology.Dynamics.PowerLawInjectivity
