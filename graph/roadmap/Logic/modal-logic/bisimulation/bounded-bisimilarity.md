# Bounded bisimilarity of worlds

Fix a finite set $A$ of agents and a finite set $\Pi$ of atoms. In an [epistemic model](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md) $M = (S, \sim, V)$, with one accessibility relation $\sim_a$ for each agent $a \in A$, the *$n$-$\Pi$-bisimilarity* relations $R_n \subseteq S \times S$ are defined by recursion on $n \in \mathbb N$:

- $s \mathrel{R_0} t$ when $s$ and $t$ make the same atoms of $\Pi$ true;
- $s \mathrel{R_{m+1}} t$ when $s \mathrel{R_m} t$ and, for every agent $a \in A$, every $u$ with $s \sim_a u$ has some $v$ with $t \sim_a v$ and $u \mathrel{R_m} v$, and every $v$ with $t \sim_a v$ has some $u$ with $s \sim_a u$ and $v \mathrel{R_m} u$.

Write $\|s\|^\Pi_n$, or $\|s\|_n$ when $\Pi$ is clear, for the set of worlds $t$ with $s \mathrel{R_n} t$. Each $R_n$ is an equivalence relation, and $R_{m+1} \subseteq R_m$.

## Depends on

- [Epistemic models](../epistemic-logic-model-change-and-belief-revision/epistemic-logic/model.md)

## Remarks

The source prints the back-and-forth clauses of the recursive step with $R_m$ itself in place of the previous relation $R_{m-1}$. The recursion above uses the previous relation, as the proofs of its Lemmas 4.2 and 4.4 do.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §4, Definition 4.1 and the remark after it, pp. 12–13.
