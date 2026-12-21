# The factor $2^{1 - 1/n}$ cannot be improved

For every number $n \ge 1$ of agents and
every $\varepsilon > 0$ there are additive valuations $v_i(S) = \sum_{g \in S} v_i(g)$ of a set $M$
of $2n - 1$ goods, with $v_i(g) \ge 0$, and an allocation $B$ of all of $M$, such that every partial
allocation $Z$ of some of the goods that is EFX, $v_i(Z_i) \ge v_i(Z_j \setminus \{g\})$ for all
agents $i, j$ and goods $g \in Z_j$, satisfies
$(2^{1 - 1/n} - 2\varepsilon) \cdot \mathrm{NW}(Z) \le \mathrm{NW}(B)$, where
$\mathrm{NW}(Z) = \bigl(\prod_i v_i(Z_i)\bigr)^{1/n}$ is the Nash welfare. In particular
$(2^{1 - 1/n} - 2\varepsilon) \cdot \mathrm{NW}(Z) \le \mathrm{opt}(M)$, the maximum Nash welfare
over the allocations of all the goods.

## Sources

- I. Caragiannis, N. Gravin and X. Huang, *Envy-freeness up to any item with high Nash welfare: the virtue of donating items*, Proceedings of the 2019 ACM Conference on Economics and Computation (EC 2019), §3, Theorem 1 (p. 6; numbering of arXiv:1902.04319v1, the version read), stated there for positive valuations; the case $\varepsilon \ge 1$, where the source's instance has nonpositive values, and the bound $\mathrm{NW}(B) \ge 2^{1 - 1/n}(1 - \varepsilon)$, where the source's step uses a reversed Bernoulli inequality, are derived here.
