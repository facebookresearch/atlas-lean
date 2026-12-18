# Characteristic formulas of bounded bisimilarity

Let $A$ be a finite set of agents and $\Pi$ a finite set of atoms. For every [epistemic model](../epistemic-logic/model.md) $M = (S, \sim, V)$, every world $s \in S$ and every $n \in \mathbb N$, there is a formula $\varphi$ of the epistemic language EL of the [announcement logics](../epistemic-logic/quantified-public-announcement-logics.md) such that, for every $t \in S$, $\varphi$ holds at $t$ if and only if $t \in \|s\|^\Pi_n$, the class of $s$ under [$n$-$\Pi$-bisimilarity](bounded-bisimilarity.md).

## Depends on

- [Bounded bisimilarity of worlds](bounded-bisimilarity.md)
- [Epistemic models](../epistemic-logic/model.md)
- [Arbitrary, group and coalition announcement logics](../epistemic-logic/quantified-public-announcement-logics.md)

## Proof sketch

By induction on $n$, building for each world $t$ a formula $\varphi^t_n$ over the atoms of $\Pi$ that holds at $t$ and fails at every world outside $\|t\|_n$.

- **Base:** take the conjunction of the atoms of $\Pi$ true at $t$ and the negations of those false at $t$.
- **Step from $m$ to $m+1$:** a world $u$ outside $\|t\|_{m+1}$ is either outside $\|t\|_m$, or fails one of the two back-and-forth clauses for some agent $i$. For each $i$, let $\chi_i$ be the disjunction of the formulas $\varphi^v_m$ over the worlds $v \sim_i t$; up to equivalence these come from a finite set.
  - The formula $\hat K_i \chi_i$ excludes worlds failing the first clause.
  - The formula $K_i \chi_i$ excludes worlds failing the second.
  - Then $\varphi^t_{m+1}$ is the conjunction of $\varphi^t_m$ with these formulas over all agents.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §4, Lemma 4.2 and its proof, pp. 13–14.
