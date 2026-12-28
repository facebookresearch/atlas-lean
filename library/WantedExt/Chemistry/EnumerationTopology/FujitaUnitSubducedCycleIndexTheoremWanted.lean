/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.LigandAssignments
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Fujita's unit-subduced-cycle-index theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- **Conjugate to a subgroup.** For a group $G$, a predicate $P$ on $G$ and a subgroup $K$, the
set $\{x \in G : P(x)\}$ is conjugate to $K$ if there is $g \in G$ such that, for every
$x \in G$, $P(x)$ holds exactly when $g x g^{-1} \in K$.

Source: derived here. -/
def IsConjugateTo {G : Type} [Group G] (P : G → Prop) (K : Subgroup G) : Prop :=
  ∃ g : G, ∀ x : G, P x ↔ g * x * g⁻¹ ∈ K

/-- **Fujita's unit-subduced-cycle-index theorem.** As stated by S. Fujita and by W. Hässelbarth and
A. Kerber (below), the target statement to prove here: let a finite group $G$ act on a finite set
$X$ of sites, let $L$ be a finite set of ligand types, and let $K_0, \dots, K_s$ be subgroups of $G$
such that every subgroup of $G$ is conjugate to exactly one $K_j$, with $|K_0| \le \dots \le |K_s|$,
$K_0 = \{e\}$ and $K_s = G$. Let every orbit $\alpha$ of $G$ on $X$ contain a point whose stabilizer
is $K_{j(\alpha)}$. Let $M$ be the $(s+1) \times (s+1)$ matrix over $\mathbb{Q}$ whose entry
$M_{ij}$ is the number of cosets in $G/K_j$ fixed by every element of $K_i$. Then

1. $M_{ij} = 0$ for $i > j$, $M_{ii} > 0$ for every $i$, and $\det M$ is invertible;
2. for every content $\theta : L \to \mathbb{N}$, let $F_i(\theta)$ be the number of maps
   $f : X \to L$ of content $\theta$ (with $\theta(\ell)$ sites of type $\ell$ for every $\ell$)
   such that $f(k^{-1} x) = f(x)$ for all $k \in K_i$ and $x \in X$, and let $A_j(\theta)$ be
   the number of isomers of content $\theta$ (orbits of $G$ on these maps for
   $f \mapsto f \circ g^{-1}$) containing a map whose stabilizer
   $\{g \in G : f(g^{-1} x) = f(x) \text{ for all } x\}$ is conjugate to $K_j$. Then
   $F_i(\theta)$ is the coefficient of $\prod_\ell x_\ell^{\theta(\ell)}$ in the polynomial
   $\prod_\alpha \prod_O p_{|O|}$, where $\alpha$ runs over the orbits of $G$ on $X$, $O$ over
   the orbits of $K_i$ on $G/K_{j(\alpha)}$, and $p_d = \sum_{\ell \in L} x_\ell^d$;
   $F(\theta) = A(\theta)\,M^{\mathsf T}$ and $A(\theta) = F(\theta)\,(M^{\mathsf T})^{-1}$
   as row vectors; and $\sum_j A_j(\theta)$ is the number of isomers of content $\theta$.

Here an infinite set counts as having $0$ elements, and products are over finite index sets.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§9, pp. 201–204: the numbers of invariant elements through the
table of marks and the numbers of orbits of each stabilizer class, p. 202; the table of marks
triangular with nonzero diagonal entries for the classes ordered by decreasing subgroup size, p.
203; Burnside's lemma 9.2 and Corollary 9.3, p. 204). S. Fujita, *Standard mark table and standard
USCI-CF table of the point group $D_{6h}$. Unification of candidates derived from different
$D_{6h}$-skeletons*, MATCH Commun. Math. Comput. Chem. 87 (2022), 481–525 (§5, pp. 498–499: the
subduced cycle index of a skeleton as the product, over its orbits, of the unit subduced cycle
indices of their coset representations; §6, p. 500: the fixed-point-matrix method, which obtains
the numbers of derivatives of each symmetry from subduced cycle indices and the mark table), and
*Restricted enumerations by the unit-subduced-cycle-index (USCI) approach. III. The
restricted-partial-cycle-index (RPCI) method for treating interactions between two or more orbits*,
MATCH Commun. Math. Comput. Chem. 69 (2013), 311–332 (§2.1, pp. 312–313: the numbers of fixed
points, read off subduced cycle indices, multiplied by the inverse mark table to give the numbers
of derivatives of each subgroup; §2.2, p. 314: the form without chirality fittingness), both
crediting S. Fujita, *Subduction of coset representations. An application to enumeration of
chemical structures with achiral and chiral ligands*, J. Math. Chem. 5 (1990), 121–156. The cited
sources do not state the coefficient form of $F_i(\theta)$ with the power sums $p_d$ or the count
$\sum_j A_j(\theta)$ of all isomers; they are part of the target statement to prove here. -/
public theorem_wanted fujita_usci :
    ∀ (G : Type) [Group G] [Finite G] (X : Type) [MulAction G X] [Finite X]
      (L : Type) [Fintype L] (s : ℕ) (K : Fin (s + 1) → Subgroup G),
      (∀ H : Subgroup G, ∃! j, IsConjugateTo (· ∈ H) (K j)) →
      Monotone (fun j => Nat.card (K j)) → K 0 = ⊥ → K (Fin.last s) = ⊤ →
      ∀ typ : MulAction.orbitRel.Quotient G X → Fin (s + 1),
        (∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α)) →
        let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ :=
          Matrix.of fun i j => (Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} : ℚ)
        (∀ a b, b < a → M a b = 0) ∧ (∀ a, 0 < M a a) ∧ IsUnit M.det ∧
        ∀ θ : L → ℕ,
          let F : Fin (s + 1) → ℚ := fun i =>
            (Nat.card {f : X → L // f ∈ contentMaps X L θ ∧
              ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} : ℚ)
          let A : Fin (s + 1) → ℚ := fun j =>
            (Nat.card {o : Isomers G X L θ // ∃ f, Quot.mk _ f = o ∧
              IsConjugateTo (fun g => ∀ x, (f : X → L) (g⁻¹ • x) = (f : X → L) x) (K j)} : ℚ)
          (∀ i, F i = (∏ᶠ α, ∏ᶠ o : MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α)),
            MvPolynomial.psum L ℚ (Nat.card o.orbit)).coeff
              (Finsupp.equivFunOnFinite.symm θ)) ∧
          F = Matrix.vecMul A M.transpose ∧
          A = Matrix.vecMul F M.transpose⁻¹ ∧
          ∑ j, A j = (Nat.card (Isomers G X L θ) : ℚ)

end WantedExt.Chemistry.EnumerationTopology
