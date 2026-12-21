# Burnt pancake Cayley graph on the hyperoctahedral group

Let $n \ge 1$ and let $B_n = (\mathbb{Z}/2\mathbb{Z}) \wr S_n$ be the hyperoctahedral group of signed permutations of $\{1, \dots, n\}$, written as sequences $(a_1, \dots, a_n)$ in which $|a_1|, \dots, |a_n|$ is a permutation of $\{1, \dots, n\}$ and each entry carries a sign $\pm$. For each $k \in \{1, \dots, n\}$, the $k$-th _signed prefix reversal_ $\bar{r}_k \in B_n$ reverses the first $k$ entries and negates all $k$ of their signs:

$$(a_1, \dots, a_k, a_{k+1}, \dots, a_n) \cdot \bar{r}_k = (-a_k, \dots, -a_1, a_{k+1}, \dots, a_n).$$

The _burnt pancake graph_ $BP_n = \mathrm{Cay}(B_n, S_{\mathrm{bp}})$ is the $n$-regular undirected Cayley graph of $B_n$ with generating set $S_{\mathrm{bp}} = \{\bar{r}_1, \dots, \bar{r}_n\}$. The $n$-th _burnt pancake number_ $g(n) = \mathrm{diam}(BP_n)$ is its diameter: the largest, over $\sigma \in B_n$, of the least number $m$ such that $\sigma$ is a product of $m$ elements of $S_{\mathrm{bp}}$.

## Sources

- W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*, Discrete Math. 27(1) (1979), 47–57, Section 3, [DOI: 10.1016/0012-365x(79)90068-2](https://doi.org/10.1016/0012-365x(79)90068-2).
- D. S. Cohen and M. Blum, *On the problem of sorting burnt pancakes*, Discrete Appl. Math. 61(2) (1995), 105–120, Section 1, [DOI: 10.1016/0166-218x(94)00009-3](https://doi.org/10.1016/0166-218x(94)00009-3).
