/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.LigandAssignments
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Ruch–Hässelbarth–Richter double coset theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- **Young subgroup.** For a map $f_0 : \{0, \dots, n-1\} \to \{0, \dots, m-1\}$, a permutation
$\sigma$ of $\{0, \dots, n-1\}$ lies in the Young subgroup $S_\lambda$ of $f_0$ if
$f_0 \circ \sigma = f_0$.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§4, p. 162), where it is the stabilizer of a map of the given
content. -/
def InYoung {n m : ℕ} (f₀ : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) : Prop := f₀ ∘ ⇑σ = f₀

/-- **Same left coset of the Young subgroup.** Permutations $\pi$ and $\pi'$ of
$\{0, \dots, n-1\}$ lie in the same left coset of the Young subgroup of $f_0$ if
$\pi^{-1}\pi'$ lies in it.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§4, p. 162). -/
def leftCosetRel {n m : ℕ} (f₀ : Fin n → Fin m) (π π' : Equiv.Perm (Fin n)) : Prop :=
  InYoung f₀ (π⁻¹ * π')

/-- **Same double coset.** For a subgroup $G$ of the permutations of $\{0, \dots, n-1\}$,
permutations $\pi$ and $\pi'$ lie in the same double coset $G\pi S_\lambda$ if
$\pi' = g\pi s$ for some $g \in G$ and some $s$ in the Young subgroup of $f_0$.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (Theorem 4.2, p. 162). -/
def doubleCosetRel {n m : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m)
    (π π' : Equiv.Perm (Fin n)) : Prop :=
  ∃ g ∈ G, ∃ s, InYoung f₀ s ∧ π' = g * π * s

/-- **Ruch–Hässelbarth–Richter double coset theorem.** Let $n \ge 1$, let
$\lambda = (\lambda_0, \dots, \lambda_{m-1})$ be a composition of $n$ into $m$ positive parts,
let $G$ be a subgroup of the permutation group $S_n$ of the sites $\{0, \dots, n-1\}$, and let
$f_0$ be a ligand assignment of content $\lambda$, a map from the sites to
$\{0, \dots, m-1\}$ taking each value $j$ exactly $\lambda_j$ times. Write $S_\lambda$ for the
Young subgroup $\{\sigma : f_0 \circ \sigma = f_0\}$ and $\Omega_\lambda$ for the set of ligand
assignments of content $\lambda$. There is a map $\varphi : S_n \to \Omega_\lambda$ with
$\varphi(\pi) = f_0 \circ \pi^{-1}$ such that

1. $\varphi(\sigma\pi) = \varphi(\pi) \circ \sigma^{-1}$;
2. $\varphi$ induces a bijection from the left cosets $\pi S_\lambda$ onto $\Omega_\lambda$ and a
   bijection from the double cosets $G\pi S_\lambda$ onto the isomers of content $\lambda$, the
   orbits of $G$ on $\Omega_\lambda$ for the action $f \mapsto f \circ g^{-1}$;
3. an element $g \in G$ fixes $\varphi(\pi)$ exactly when $\pi^{-1} g \pi \in S_\lambda$, and
   $|G\pi S_\lambda| \cdot |G \cap \pi S_\lambda \pi^{-1}| = |G| \cdot |S_\lambda|$;
4. the number of double cosets equals $|G|^{-1} \sum_{g \in G} N(g)$, where $N(g)$ is the number
   of $f \in \Omega_\lambda$ with $f \circ g = f$, and equals the coefficient of
   $x_0^{\lambda_0} \cdots x_{m-1}^{\lambda_{m-1}}$ in
   $|G|^{-1} \sum_{g \in G} \prod_c p_{|c|}$, where $c$ runs over the cycles of $g$, fixed
   points included, and $p_k = x_0^k + \dots + x_{m-1}^k$.

Moreover, for the alternating group $A_4$ of the four sites $\{0, 1, 2, 3\}$ and $f_0$ the
identity map, four distinct ligands, there are $2$ double cosets.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (Theorem 4.2, p. 162, for the bijection with double cosets in (2);
9.2, p. 204, for Burnside's counting in (4)). G. Pólya, *Kombinatorische Anzahlbestimmungen für
Gruppen, Graphen und chemische Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 57, pp. 215–216),
for counting isomers by substituting power sums into the cycle index in (4). S. Fujita,
*Combinatorial enumeration of cubane derivatives as three-dimensional entities. V. Gross
enumeration by the double coset representation method*, MATCH Commun. Math. Comput. Chem. 67
(2012), 687–712 (§1, p. 688), crediting E. Ruch, W. Hässelbarth and B. Richter, *Doppelnebenklassen
als Klassenbegriff und Nomenklaturprinzip für Isomere und ihre Abzählung*, Theor. Chim. Acta 19
(1970), 288–300, among the works that use double cosets in place of Pólya's theorem. The cited
sources do not state (1), (3) or the case of $A_4$; they are part of the target statement to prove
here. -/
public theorem_wanted ruch_hasselbarth_richter_double_coset :
    (∀ (n m : ℕ) (lam : Fin m → ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (f₀ : Fin n → Fin m),
      1 ≤ n → (∀ j, 0 < lam j) → ∑ j, lam j = n → f₀ ∈ contentMaps (Fin n) (Fin m) lam →
      ∃ φ : Equiv.Perm (Fin n) → contentMaps (Fin n) (Fin m) lam,
        (∀ π, (φ π : Fin n → Fin m) = f₀ ∘ ⇑π⁻¹) ∧
        (∀ σ π, (φ (σ * π) : Fin n → Fin m) = (φ π : Fin n → Fin m) ∘ ⇑σ⁻¹) ∧
        (∃ e : Quot (leftCosetRel f₀) ≃ contentMaps (Fin n) (Fin m) lam,
          ∀ π, e (Quot.mk _ π) = φ π) ∧
        (∃ e : Quot (doubleCosetRel G f₀) ≃ Isomers G (Fin n) (Fin m) lam,
          ∀ π, e (Quot.mk _ π) = Quot.mk _ (φ π)) ∧
        (∀ π, ∀ g ∈ G, ((φ π : Fin n → Fin m) ∘ ⇑g⁻¹ = (φ π : Fin n → Fin m) ↔
          InYoung f₀ (π⁻¹ * g * π))) ∧
        (∀ π, Nat.card {π' // doubleCosetRel G f₀ π π'} *
            Nat.card {g // g ∈ G ∧ InYoung f₀ (π⁻¹ * g * π)} =
          Nat.card G * Nat.card {σ // InYoung f₀ σ}) ∧
        (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) = (Nat.card G : ℚ)⁻¹ *
          ∑ᶠ g ∈ G, (Nat.card {f // f ∈ contentMaps (Fin n) (Fin m) lam ∧ f ∘ ⇑g = f} : ℚ) ∧
        (Nat.card (Quot (doubleCosetRel G f₀)) : ℚ) =
          ((Nat.card G : ℚ)⁻¹ • ∑ᶠ g ∈ G, MvPolynomial.psumPart (Fin m) ℚ g.partition).coeff
            (Finsupp.equivFunOnFinite.symm lam)) ∧
    Nat.card (Quot (doubleCosetRel (alternatingGroup (Fin 4)) (id : Fin 4 → Fin 4))) = 2

end WantedExt.Chemistry.EnumerationTopology
