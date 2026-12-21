/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ligand assignments and isomers

A molecular skeleton is a set of sites $X$ with a group $G$ acting on it. A ligand assignment
of content $\theta$ places ligands of the types in $L$ on the sites, with $\theta(\ell)$ sites
carrying the type $\ell$, and two assignments give the same isomer when a group element carries
one to the other.

## References

G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische Verbindungen*,
Acta Math. 68 (1937), 145–254 (Nr. 57, pp. 215–216), https://doi.org/10.1007/bf02546665.

W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math. Comput.
Chem. 61 (2009), 149–216 (§4, pp. 162–163).
-/

@[expose] public section

namespace Domains.Chemistry.EnumerationTopology

/-- **Ligand assignments of a given content.** For sets $X$ of sites and $L$ of ligand types and
a content $\theta : L \to \mathbb{N}$, the set $\Omega_\theta$ of maps $f : X \to L$ such that, for
every type $\ell$, the number of sites $x$ with $f(x) = \ell$ is $\theta(\ell)$. An infinite
set counts as having $0$ elements here, so for a type $\ell$ with $\theta(\ell) = 0$ the
condition also allows infinitely many sites of type $\ell$.

Source: G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische
Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 57, pp. 215–216), where radicals of given
multiplicities are placed on the substitutable positions of a parent compound; W. Hässelbarth and A.
Kerber, *Chirality and permutational isomers*, MATCH Commun. Math. Comput. Chem. 61 (2009), 149–216
(§4, p. 162), where these are the maps of content $\theta$. -/
def contentMaps (X L : Type*) (θ : L → ℕ) : Set (X → L) :=
  {f | ∀ l, Nat.card {x // f x = l} = θ l}

/-- **Same isomer.** For a group $G$ acting on a set $X$ of sites, two maps $f, f' : X \to L$
give the same isomer if $f'(x) = f(g^{-1} x)$ for some $g \in G$ and every site $x$.

Source: G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische
Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 57, p. 215), where two configurations give the
same compound exactly when a permutation of the governing group carries one to the other. W.
Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math. Comput. Chem.
61 (2009), 149–216 (§4, p. 162). -/
def IsSameIsomer (G : Type*) {X L : Type*} [Group G] [MulAction G X] (f f' : X → L) : Prop :=
  ∃ g : G, ∀ x, f' x = f (g⁻¹ • x)

/-- **Isomers of a given content.** For a group $G$ acting on a set $X$ of sites, a set $L$ of
ligand types and a content $\theta : L \to \mathbb{N}$, the quotient of the set $\Omega_\theta$
of ligand assignments of content $\theta$ by the relation of giving the same isomer: the orbits
of $G$ on $\Omega_\theta$ for the action $f \mapsto f \circ g^{-1}$.

Source: G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische
Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 57, p. 215). W. Hässelbarth and A. Kerber,
*Chirality and permutational isomers*, MATCH Commun. Math. Comput. Chem. 61 (2009), 149–216 (§4, pp.
162–163). -/
abbrev Isomers (G X L : Type*) [Group G] [MulAction G X] (θ : L → ℕ) : Type _ :=
  Quot fun f f' : contentMaps X L θ => IsSameIsomer G (f : X → L) f'

end Domains.Chemistry.EnumerationTopology
