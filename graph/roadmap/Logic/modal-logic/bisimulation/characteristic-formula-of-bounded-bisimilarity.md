# Characteristic formulas of bounded bisimilarity

Let $A$ be a finite set of agents and $\Pi$ a finite set of atoms. For every [epistemic model](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md) $M = (S, \sim, V)$, every world $s \in S$ and every $n \in \mathbb N$, there is a formula $\varphi$ of the epistemic language EL of the [announcement logics](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/quantified-public-announcement-logics.md) such that, for every $t \in S$, $\varphi$ holds at $t$ if and only if $t \in \|s\|^\Pi_n$, the class of $s$ under [$n$-$\Pi$-bisimilarity](bounded-bisimilarity.md).

## Depends on

- [Bounded bisimilarity of worlds](bounded-bisimilarity.md)
- [Epistemic models](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md)
- [Arbitrary, group and coalition announcement logics](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/quantified-public-announcement-logics.md)

## Proof sketch

By induction on $n$, building for each world $t$ a formula $\varphi^t_n$ over the atoms of $\Pi$ that holds at $t$ and fails at every world outside $\|t\|_n$.

- **Base:** take the conjunction of the atoms of $\Pi$ true at $t$ and the negations of those false at $t$.
- **Step from $m$ to $m+1$:** a world $u$ outside $\|t\|_{m+1}$ is either outside $\|t\|_m$, or fails one of the two back-and-forth clauses for some agent $i$. For each $i$, let $\Phi_i$ be the set of the formulas $\varphi^v_m$ for the worlds $v \sim_i t$, taken up to equivalence; it is finite.
  - The formulas $\hat K_i \varphi$, one for each $\varphi \in \Phi_i$, exclude worlds failing the first clause. A single $\hat K_i$ of their disjunction would not: it asks for a successor of only one of the types.
  - The formula $K_i \bigvee_{\varphi \in \Phi_i} \varphi$ excludes worlds failing the second.
  - Then $\varphi^t_{m+1}$ is the conjunction of $\varphi^t_m$ with these finitely many formulas over all agents.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §4, Lemma 4.2 and its proof, pp. 13–14.
