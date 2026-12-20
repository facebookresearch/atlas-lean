/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Bond–electron matrices and the chemical distance

The Dugundji–Ugi model of constitutional chemistry: an ensemble of $n$ atoms is a symmetric
matrix of natural numbers, with bond orders off the diagonal and free valence electrons on it, a
chemical reaction is an integer matrix of entry sum $0$, and two ensembles are compared by the
sum of the absolute differences of their entries, minimized over renumberings of the atoms that
keep each atom's element.

## References

M. Wochner, J. Brandt, A. von Scholley and I. Ugi, *Chemical similarity, chemical distance, and
its exact determination*, Chimia 42 (1988), 217–225 (§4, p. 221), crediting J. Dugundji and I.
Ugi, *An algebraic model of constitutional chemistry as a basis for chemical computer programs*,
Fortschr. Chem. Forsch. 39 (1973), 19–64, https://doi.org/10.1007/bfb0051317.
-/

@[expose] public section

namespace Domains.Chemistry.EnumerationTopology

/-- **Bond–electron matrices.** For natural numbers $n$ and $N$, the set of symmetric
$n \times n$ matrices $B = (b_{ij})$ with entries in $\mathbb{N}$ and entry sum
$\sum_{i,j} b_{ij} = N$: an off-diagonal entry $b_{ij}$ is the order of the bond between atoms
$i$ and $j$, a diagonal entry $b_{ii}$ the number of free valence electrons of atom $i$, and $N$
the total number of valence electrons involved.

Source: M. Wochner, J. Brandt, A. von Scholley and I. Ugi, *Chemical similarity, chemical distance,
and its exact determination*, Chimia 42 (1988), 217–225 (§4, p. 221), crediting J. Dugundji and I.
Ugi, *An algebraic model of constitutional chemistry as a basis for chemical computer programs*,
Fortschr. Chem. Forsch. 39 (1973), 19–64, where the BE-matrix of an ensemble of $n$ atoms is a
symmetric $n \times n$ matrix of bond orders and lone valence electrons; the entry sum $N$ fixed
here is a convention of this definition. -/
def beMatrices (n N : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {B | B.IsSymm ∧ ∑ i, ∑ j, B i j = N}

/-- **Reaction matrix.** An $n \times n$ matrix $R$ with integer entries is a reaction matrix if
it is symmetric and its entries sum to $0$.

Source: M. Wochner, J. Brandt, A. von Scholley and I. Ugi, *Chemical similarity, chemical distance,
and its exact determination*, Chimia 42 (1988), 217–225 (§4, p. 221), crediting J. Dugundji and I.
Ugi, *An algebraic model of constitutional chemistry as a basis for chemical computer programs*,
Fortschr. Chem. Forsch. 39 (1973), 19–64, where the reaction matrix is a symmetric integer matrix
with entry sum $0$. -/
def IsReactionMatrix {n : ℕ} (R : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  R.IsSymm ∧ ∑ i, ∑ j, R i j = 0

/-- **Chemical distance.** For $n \times n$ matrices $B = (b_{ij})$ and $E = (e_{ij})$ with
entries in $\mathbb{N}$, the number $d(B, E) = \sum_{i,j} |e_{ij} - b_{ij}|$, the difference
taken in $\mathbb{Z}$.

Source: M. Wochner, J. Brandt, A. von Scholley and I. Ugi, *Chemical similarity, chemical distance,
and its exact determination*, Chimia 42 (1988), 217–225 (§4, p. 221), crediting J. Dugundji and I.
Ugi, *An algebraic model of constitutional chemistry as a basis for chemical computer programs*,
Fortschr. Chem. Forsch. 39 (1973), 19–64, where $d(B, E) = \sum_{i,j} |b_{ij} - e_{ij}|$ is the
chemical distance. -/
def chemDist {n : ℕ} (B E : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i, ∑ j, ((E i j : ℤ) - (B i j : ℤ)).natAbs

/-- **Minimal chemical distance.** For a labelling $\mathrm{el}$ of $n$ atoms by elements and
$n \times n$ matrices $B, E$ with entries in $\mathbb{N}$, the least value of $d(p \cdot B, E)$
over the permutations $p$ of the atoms with $\mathrm{el} \circ p = \mathrm{el}$, where
$(p \cdot B)_{ij} = b_{p^{-1}(i)\,p^{-1}(j)}$ and $d$ is the chemical distance. The identity is
such a permutation, so the least value is taken over a nonempty finite set.

Source: M. Wochner, J. Brandt, A. von Scholley and I. Ugi, *Chemical similarity, chemical distance,
and its exact determination*, Chimia 42 (1988), 217–225 (§4, p. 221), crediting J. Dugundji and I.
Ugi, *An algebraic model of constitutional chemistry as a basis for chemical computer programs*,
Fortschr. Chem. Forsch. 39 (1973), 19–64, where the chemical distance is minimized over the
renumberings $PBP^{-1}$ of the atoms; keeping each atom's element is a convention of this
definition. -/
noncomputable def minChemDist {n : ℕ} {Elt : Type*} (el : Fin n → Elt)
    (B E : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ⨅ p : {p : Equiv.Perm (Fin n) // el ∘ ⇑p = el}, chemDist (Matrix.reindex p.1 p.1 B) E

end Domains.Chemistry.EnumerationTopology
