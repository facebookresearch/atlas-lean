# Trimming a maximum Nash welfare allocation gives EFX with high Nash welfare

Let a finite
nonempty set of $n$ agents have additive valuations $v_i(S) = \sum_{g \in S} v_i(g)$ of a finite set
$M$ of goods, with $v_i(g) \ge 0$. The Nash welfare of a partial allocation $Z$, one that may leave
goods unallocated, is $\mathrm{NW}(Z) = \bigl(\prod_i v_i(Z_i)\bigr)^{1/n}$. A maximum Nash welfare
allocation of $M$ maximizes the number of agents with positive value and, among those, the product
of their values. For every maximum Nash welfare allocation $X$ of $M$ there is a partial allocation
$Y$ such that:

* $Y_i \subseteq X_i$ for every agent $i$;
* $Y$ is EFX: $v_i(Y_i) \ge v_i(Y_j \setminus \{g\})$ for all agents $i, j$ and goods $g \in Y_j$;
* $Y$ is Pareto optimal among the partial allocations of the goods it keeps: no partial allocation
  of goods of $\bigcup_i Y_i$ gives every agent at least its value under $Y$ and some agent more;
* $2^{1 - 1/n} \cdot \mathrm{NW}(Y) \ge \mathrm{NW}(B)$ for every allocation $B$ of all of $M$, in
  particular $2^{1 - 1/n} \cdot \mathrm{NW}(Y) \ge \mathrm{opt}(M)$, the maximum Nash welfare over
  the allocations of $M$;
* if every agent has positive value at $X$, then $v_i(X_i) \le 2 \, v_i(Y_i)$ for every agent $i$.

## Sources

- I. Caragiannis, N. Gravin and X. Huang, *Envy-freeness up to any item with high Nash welfare: the virtue of donating items*, Proceedings of the 2019 ACM Conference on Economics and Computation (EC 2019), §4, Algorithm 1, Lemmas 1 and 2, Claim 6 and Theorem 2 (pp. 6–11; numbering of arXiv:1902.04319v1, the version read), stated there for positive valuations $v_i(g) > 0$, with $Y$ the output of Algorithm 1; the case of values $0$ is derived here.
