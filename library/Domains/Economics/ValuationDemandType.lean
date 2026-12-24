/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.DemandTypes

/-!
# Demand types as sets of valuations

`IsOfDemandType` tests facet normals for any set of integer vectors. `demandType` restricts the
vectors to a set satisfying `IsDemandTypeVectors` and pairs each valuation with its nonempty
finite domain, which may vary from one valuation to another.
-/

public section

namespace Domains.Economics.DemandTypes

variable {n : ℕ}

/-- **Demand type of a valuation.** For $n$ indivisible goods, let
$\mathcal D \subsetneq \mathbb{Z}^n$ be closed under negation and consist of nonzero vectors
whose coordinates have greatest common divisor $1$. Its demand type is the set of pairs $(A,u)$
with $A \subseteq \mathbb{Z}^n$ finite and nonempty and $u : A \to \mathbb{R}$ such that each
facet of the locus of indifference prices has a normal in $\mathcal D$.

At prices $p \in \mathbb{R}^n$ the demanded bundles maximize $u(x) - p \cdot x$ over $x \in A$.
A facet is a nonempty set of affine dimension $n-1$ consisting of all prices at which two fixed
distinct bundles are both demanded. A normal $v$ makes $p \cdot v$ constant on the facet.
If there are no facets, the normal condition is vacuous. Nonemptiness of $A$ is explicit here
so that demand is always nonempty.

Source: [E. Baldwin and P. Klemperer, *Understanding Preferences: “Demand Types”, and the
Existence of Equilibrium With Indivisibilities*, Econometrica 87 (2019) (§§2.1–2.2,
Definitions 2.1–2.2, pp. 872–873; §3.1, Definition 3.1, p. 882)][baldwin2019demandtypes]. -/
def demandType (D : {D : Set (Fin n → ℤ) // IsDemandTypeVectors D}) :
    Set ((A : Finset (Fin n → ℤ)) × (A → ℝ)) :=
  {x | x.1.Nonempty ∧ IsOfDemandType D.val x.2}

-- Membership requires both a nonempty domain and the facet-normal condition.
theorem mem_demandType_iff {D : {D : Set (Fin n → ℤ) // IsDemandTypeVectors D}}
    {A : Finset (Fin n → ℤ)} {u : A → ℝ} :
    ⟨A, u⟩ ∈ demandType D ↔ A.Nonempty ∧ IsOfDemandType D.val u :=
  Iff.rfl

end Domains.Economics.DemandTypes
