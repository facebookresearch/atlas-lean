/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card

/-!
# Alkane trees and alkyl radicals

The carbon skeleton of an alkane $\mathrm{C}_n\mathrm{H}_{2n+2}$ is a tree on $n$ vertices in
which every vertex has at most $4$ neighbours, and an alkyl radical with $n$ carbons is such a
tree with a root of at most $3$ neighbours. This module counts both up to isomorphism.

## References

G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische Verbindungen*,
Acta Math. 68 (1937), 145–254 (Nr. 4, pp. 150–151; Nr. 55, p. 210),
https://doi.org/10.1007/bf02546665.

P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009
(Example VII.15, pp. 477–479), https://doi.org/10.1017/CBO9780511801655.
-/

@[expose] public section

namespace Domains.Chemistry.EnumerationTopology

/-- **Alkane tree.** For a natural number $n$, an alkane tree with $n$ carbons is a tree on the
vertex set $\{0, \dots, n-1\}$ in which every vertex has at most $4$ neighbours. It is the carbon
skeleton of a constitutional isomer of $\mathrm{C}_n\mathrm{H}_{2n+2}$: the hydrogen atoms are
left implicit and stereoisomers are not distinguished. A tree has at least one vertex, so there
is no alkane tree with $0$ carbons.

Source: G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische
Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 4, p. 150, and Nr. 55, p. 210), where a
paraffin is a tree whose vertices of degree $4$ are the carbons and whose leaves are the
hydrogens; deleting the leaves gives the tree here. P. Flajolet and R. Sedgewick, *Analytic
Combinatorics*, Cambridge University Press, 2009 (Example VII.15, p. 477). -/
abbrev AlkaneTree (n : ℕ) : Type :=
  {G : SimpleGraph (Fin n) // G.IsTree ∧ ∀ v, (G.neighborSet v).ncard ≤ 4}

/-- **Number of alkanes.** For a natural number $n$, $c_n$ is the number of isomorphism classes
of alkane trees with $n$ carbons: trees on $n$ vertices in which every vertex has at most $4$
neighbours, two of them identified when some graph isomorphism maps one onto the other. There
are finitely many classes, and $c_0 = 0$. For $n \ge 1$ this is the number of constitutional
isomers of $\mathrm{C}_n\mathrm{H}_{2n+2}$.

Source: G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische
Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 4, p. 150, and Nr. 55, p. 210). P. Flajolet
and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009 (Example VII.15,
p. 478). -/
noncomputable def alkaneTreeCount (n : ℕ) : ℕ :=
  Nat.card (Quot fun G H : AlkaneTree n => Nonempty (SimpleGraph.Iso G.1 H.1))

/-- **Alkyl radical.** For a natural number $n$, an alkyl radical with $n$ carbons is a tree on
the vertex set $\{0, \dots, n-1\}$ with a distinguished root, in which the root has at most $3$
neighbours and every other vertex at most $4$. Thus every carbon has at most $3$ children, and
the remaining bond of the root attaches the radical to the rest of a molecule. A tree has at least
one vertex, so there is no alkyl radical with $0$ carbons.

Source: G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische
Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 4, pp. 150–151, and Nr. 58, p. 216), where
the alkyl radicals $\mathrm{C}_n\mathrm{H}_{2n+1}$ are counted as the alcohols
$\mathrm{C}_n\mathrm{H}_{2n+1}\mathrm{OH}$. P. Flajolet and R. Sedgewick, *Analytic
Combinatorics*, Cambridge University Press, 2009 (Example VII.15, p. 477), where alcohols are
rooted trees whose vertices have at most $3$ children. -/
abbrev AlkylRadical (n : ℕ) : Type :=
  {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree ∧ (p.1.neighborSet p.2).ncard ≤ 3 ∧
    ∀ v, v ≠ p.2 → (p.1.neighborSet v).ncard ≤ 4}

/-- **Number of alkyl radicals.** For a natural number $n \ge 1$, $a_n$ is the number of
isomorphism classes of alkyl radicals with $n$ carbons, two of them identified when some graph
isomorphism maps one tree onto the other and the root to the root; there are finitely many. For
$n = 0$ the value is $a_0 = 1$, counting the empty radical, a hydrogen atom.

Source: G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische
Verbindungen*, Acta Math. 68 (1937), 145–254 (Nr. 4, pp. 150–151, where the count of the
alcohols $\mathrm{C}_n\mathrm{H}_{2n+1}\mathrm{OH}$ has constant term $1$). -/
noncomputable def alkylRadicalCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    Nat.card (Quot fun p q : AlkylRadical n =>
      ∃ e : SimpleGraph.Iso p.1.1 q.1.1, e p.1.2 = q.1.2)

end Domains.Chemistry.EnumerationTopology
