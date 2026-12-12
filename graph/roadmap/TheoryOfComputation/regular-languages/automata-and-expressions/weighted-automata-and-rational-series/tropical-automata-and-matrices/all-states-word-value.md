# Word values with every state initial and final

Let $\mathcal A$ be a max-plus automaton with a positive number of states over a finite alphabet $\Sigma$, and let $\mu(a)$ be its transition matrix for the letter $a$. Extend $\mu$ to nonempty words by max-plus matrix multiplication. If every state is both initial and final, then for each $w\in\Sigma^+$ the word value $f_{\mathcal A}(w)$ is

$$
f_{\mathcal A}(w)=I\mu(w)F=\|\mu(w)\|_\infty.
$$

Here $I$ is the initial row and $F$ is the final column. Both have only zero entries, and $\|\mu(w)\|_\infty$ is the largest entry of the product.

## Depends on

- [Weighted automata over a semiring](../weighted-automata-over-a-semiring.md)
- [Products of matrices over the integer max-plus semiring](max-plus-matrix-products.md)

## Proof depends on

- [Linear representations of recognizable series](../linear-representations-of-recognizable-series.md)

## Sources

- L. Daviaud, P. Guillon and G. Merlet, “[Comparison of Max-Plus Automata and Joint Spectral Radius of Tropical Matrices](https://doi.org/10.4230/LIPIcs.MFCS.2017.19)”, *MFCS 2017*, LIPIcs 83, article 19, §2.2, pp. 19:4–19:5, especially the final paragraph.
