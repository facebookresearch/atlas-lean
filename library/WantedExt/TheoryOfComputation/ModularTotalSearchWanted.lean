/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.ModularTotalSearch

/-!
# The modular classes `PPA_q` and the Buss–Johnson operator `&`: stated results

This module states, as wanted results: for an integer `q ≥ 2`, that LONELY_q and LEAF_q define the
same class `PPA_q` as BIPARTITE_q (after Göös, Kamath, Sotiraki and Zampetakis, Theorem 5); that
`PPA_2 = PPA` (after Hollender, Proposition 1); and, for the classes `M₀`, `M₁` with complete
problems `S₀`, `S₁`, that `M₀ ∪ M₁ ⊆ M₀ & M₁` (after Göös, Kamath, Sotiraki and Zampetakis, §1.1).
Each docstring says how far its source covers it. The notions are those of
`CSLibExt.Computability.Complexity.ModularTotalSearch`. The principle behind BIPARTITE_q, that a
finite bipartite graph with a vertex whose degree is not a multiple of `q` has another such vertex,
is proved as `SimpleGraph.IsBipartite.exists_ne_not_dvd_degree`.

## References

* Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2.
* Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2.
* Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search
  Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ModularTotalSearch

open Cslib.SearchProblemsWanted

/-- **LONELY_q defines the class PPA_q.** For every integer $q \ge 2$, the class of the total search
problems that reduce to LONELY$_q$ (whose valid instances have dimension $n \ge 1$ and
$1 \le |V^*| \le q - 1$ designated vertices) is $\mathsf{PPA}_q$, the class of the total search
problems that reduce to BIPARTITE$_q$. Here a total search problem is a search relation in TFNP
(polynomially balanced, decidable in polynomial time, and total: every input has a solution), and it
reduces to a search relation $S$ when it has a search reduction to $S$: a pair of maps $A$ and $B$
computable in polynomial time such that, for every input $x$, the input $A(x)$ of $S$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Theorem 5,
p. 11, proved in Appendix A, for its Definitions 2.1 and 2.2. The source does not prove the
statement for the problems as defined here: the designated node of BIPARTITE$_q$ may be any node
here, as in its §1 (p. 1), where Definition 2.1 puts it on the side $V$; and the valid instances of
LONELY$_q$ also have $n \ge 1$ and $|V^*| \ge 1$, where Definition 2.2 asks only $|V^*| \le q - 1$
(its reduction (3a) in Appendix A builds instances with $1 \le |V^*| \le q - 1$, and its reduction
(3b) assumes $n \ge q - 1$). -/
public theorem_wanted syntacticClass_lonelyMod (q : ℕ) (hq : 2 ≤ q) :
    syntacticClass (lonelyMod q) = PPAMod q

/-- **LEAF_q defines the class PPA_q.** For every integer $q \ge 2$, the class of the total search
problems that reduce to LEAF$_q$ is $\mathsf{PPA}_q$, the class of the total search problems that
reduce to BIPARTITE$_q$. Here a total search problem is a search relation in TFNP (polynomially
balanced, decidable in polynomial time, and total: every input has a solution), and it reduces to a
search relation $S$ when it has a search reduction to $S$: a pair of maps $A$ and $B$ computable in
polynomial time such that, for every input $x$, the input $A(x)$ of $S$ has a solution, and
$B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Theorem 5,
p. 11, proved in Appendix A, for its Definitions 2.1 and 2.3. The source does not prove the
statement for the problems as defined here: the designated node of BIPARTITE$_q$ may be any node
here, as in its §1 (p. 1), where Definition 2.1 puts it on the side $V$; and Definition 2.3 writes
the condition for the trivial solution of LEAF$_q$ with $\deg(v)$, read here as $\deg(v^*)$. -/
public theorem_wanted syntacticClass_leafMod (q : ℕ) (hq : 2 ≤ q) :
    syntacticClass (leafMod q) = PPAMod q

/-- **PPA_2 = PPA.** The class $\mathsf{PPA}_2$ of the total search problems that reduce to
BIPARTITE$_2$ equals the class PPA of the total search problems that reduce to LEAF. Here a total
search problem is a search relation in TFNP (polynomially balanced, decidable in polynomial time,
and total: every input has a solution), and it reduces to a search relation $S$ when it has a search
reduction to $S$: a pair of maps $A$ and $B$ computable in polynomial time such that, for every
input $x$, the input $A(x)$ of $S$ has a solution, and $B(x, y')$ is a solution of $x$ for every
solution $y'$ of $A(x)$.

Source: Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
arXiv:1912.03729v2: Proposition 1, §3.1, p. 6, for its definitions of PPA-2, by reductions to its
Bipartite-mod-2 (Definitions 1 and 2), a variant of BIPARTITE$_2$, and of PPA, by reductions to LEAF
(§2, p. 5). The source does not prove the statement for $\mathsf{PPA}_2$ defined by BIPARTITE$_2$ as
here. -/
public theorem_wanted PPAMod_two_eq_PPA : PPAMod 2 = PPA

/-- **M₀ ∪ M₁ ⊆ M₀ & M₁.** Let $S_0$ and $S_1$ be search relations that are complete problems of the
classes $\mathsf M_0$ and $\mathsf M_1$ they define, where the class defined by a search relation is
the class of the total search problems that reduce to it: that is, $S_0 \in \mathsf M_0$ and
$S_1 \in \mathsf M_1$. Then $\mathsf M_0 \cup \mathsf M_1 \subseteq \mathsf M_0 \,\&\, \mathsf M_1$,
where $\mathsf M_0 \,\&\, \mathsf M_1$ is the class of the total search problems that reduce to
$S_0 \,\&\, S_1$, the search relation whose inputs are pairs $(x, b)$ of a bitstring $x$ and a bit
$b$, with the solutions of $x$ as an input of $S_b$ (an input that does not decode as such a pair
has only the empty bitstring as a solution). Here a total search problem is a search relation in
TFNP (polynomially balanced, decidable in polynomial time, and total: every input has a solution),
and it reduces to a search relation $S$ when it has a search reduction to $S$: a pair of maps $A$
and $B$ computable in polynomial time such that, for every input $x$, the input $A(x)$ of $S$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$. The hypotheses
$S_0 \in \mathsf M_0$ and $S_1 \in \mathsf M_1$ are the setting of the source's statement.

Sources:
- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2,
  which notes this inclusion for classes with complete problems, with the operator in the form used
  here;
- Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search
  Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011: §6,
  which defines the operator, on an instance of each problem and a bit. -/
public theorem_wanted syntacticClass_union_subset_andClass (S₀ S₁ : SearchRel)
    (_h₀ : S₀ ∈ syntacticClass S₀) (_h₁ : S₁ ∈ syntacticClass S₁) :
    syntacticClass S₀ ∪ syntacticClass S₁ ⊆ andClass S₀ S₁

end Cslib.Complexity.ModularTotalSearch
