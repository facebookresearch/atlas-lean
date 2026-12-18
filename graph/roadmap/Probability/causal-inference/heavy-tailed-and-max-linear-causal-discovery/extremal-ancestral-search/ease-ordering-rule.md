# The greedy EASE ordering rule

Let $V=\{1,\ldots,p\}$ with $p\ge2$, and let $C=(C_{ji})_{j,i\in V}$ be a real score matrix, with entry $C_{ji}$ read **from** $j$ **into** $i$. Start with all vertices unchosen. For a set $U\subseteq V$ of at least two unchosen vertices, assign each $i\in U$ the score

$$
M_i(U)=\max_{j\in U\setminus\{i\}}C_{ji}.
$$

Select any minimizer of $M_i(U)$, record it next in the order, and remove it from $U$. Append the last remaining vertex without computing a maximum over the empty set. The output is the permutation $\pi:V\to\{1,\ldots,p\}$ that sends each vertex to its selection position. A fixed choice among tied minimizers makes the rule single-valued. The diagonal entries of $C$ do not enter the rule.

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Ann. Statist. 49 (2021), 1755–1778, [doi:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), §3.1 and Appendix B.4; locators checked in [arXiv:1908.05097v3](https://arxiv.org/abs/1908.05097v3).
