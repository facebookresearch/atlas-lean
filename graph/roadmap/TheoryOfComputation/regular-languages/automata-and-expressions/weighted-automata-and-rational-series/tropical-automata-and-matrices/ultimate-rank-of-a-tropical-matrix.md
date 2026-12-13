# Ultimate rank of a tropical matrix

Let $M$ be a $d\times d$ matrix over $\mathbb Z_{\max}$, with $d\ge 1$. Its *critical graph* is the union of the cycles in its weighted graph $G(M)$ with mean weight equal to the spectral radius $\rho(M)$. For each strongly connected component $C$ of this graph, let $\operatorname{cyc}(C)$ be the greatest common divisor of the lengths of its cycles. The *ultimate rank* of $M$ is

$$
\operatorname{urk}(M)=\sum_C\operatorname{cyc}(C).
$$

For an empty critical graph this sum is $0$.

## Depends on

- [Spectral radius of a tropical matrix](tropical-matrix-spectral-radius.md)
- [Strongly connected vertices](../../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/strongly-connected.md)

## Sources

- L. Daviaud, P. Guillon and G. Merlet, “[Comparison of Max-Plus Automata and Joint Spectral Radius of Tropical Matrices](https://doi.org/10.4230/LIPIcs.MFCS.2017.19)”, *MFCS 2017*, LIPIcs 83, article 19, §2.1, p. 19:4 (critical graph and cyclicity), and §4.2, p. 19:8 (ultimate rank).
