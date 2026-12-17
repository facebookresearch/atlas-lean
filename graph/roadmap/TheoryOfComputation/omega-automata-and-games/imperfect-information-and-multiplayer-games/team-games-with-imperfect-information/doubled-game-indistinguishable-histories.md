# Unmerged endpoints in a doubled graph are not common knowledge

Let $(V,E)$ be a finite directed graph with $E\subseteq V\times V$ and at least one outgoing edge at each vertex. Let $v_0,s_1,s_2$ be distinct vertices, with $v_0$ the initial vertex and the self-loop the only outgoing edge at each $s_j$. For $i\in\{1,2\}$ let $\beta_i:V\to B_i$ be a vertex observation map into a finite set $B_i$. Put $M=\{v_0,s_1,s_2\}$. Define $V'$ as the quotient of $V\times\{1,2\}$ identifying $(v,c)$ with $(w,d)$ exactly when $v=w$ and either $c=d$ or $v\in M$. Write $[v,c]$ for a quotient vertex. The edge set is $E'=\{([u,c],[w,c]):(u,w)\in E,\ c\in\{1,2\}\}$, with coincident edges included only once, and the observation at $[v,c]$ for player $i$ is $\beta_i(v)$. A history is a finite directed walk, allowing repeated vertices, from $[v_0,1]$. Two histories are indistinguishable to player $i$ if all their observations for that player agree in order, including the initial observation. Player $i$ knows an event at a history if every history indistinguishable to that player belongs to the event. For every history ending at $[v,c]$ with $v\notin M$, there is a history ending at $[v,3-c]$ that is indistinguishable to both players. Consequently, the event of ending at $[v,c]$ is not common knowledge at the given history.

## Depends on

- [Common knowledge](../../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/is-common-knowledge-at.md)
- [Knowledge operator](../../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/knows.md)

## Proof depends on

- [Common knowledge is known by everyone](../../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/is-common-knowledge-at-mem-knows.md)

## Sources

- D. Berwanger and A. B. Mathew, "Infinite games with finite knowledge gaps", Information and Computation 254 (2017), pp. 217–237, doi:10.1016/j.ic.2016.10.009; arXiv:1411.5820v2, Section 4, proof of Proposition 4.3, p. 15.
