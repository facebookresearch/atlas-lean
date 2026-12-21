# Closure properties of LAVASS languages

The languages of labelled affine vector addition systems with states are closed under union, intersection, projections and inverses of projections, and the intersection of two of them has size at most the product of their sizes.

Let $V_1, V_2$ be [LAVASS](labelled-affine-vector-addition-systems-with-states.md) over the same alphabet $\Sigma$. A homomorphism $h : \Gamma^* \to \Sigma^*$ is a *projection* if $|h(a)| = 1$ for every $a \in \Gamma$.

1. There are LAVASS with languages $L(V_1) \cup L(V_2)$ and $L(V_1) \cap L(V_2)$, and for one $V$ with $L(V) = L(V_1) \cap L(V_2)$ we have $|V| \le |V_1| \cdot |V_2|$.
2. For a projection $h : \Gamma^* \to \Sigma^*$ and an LAVASS $V$ over $\Gamma$, there is an LAVASS with language $h(L(V))$, and for an LAVASS $V$ over $\Sigma$ there is one with language $h^{-1}(L(V))$.

## Depends on

- [Labelled affine vector addition systems with states](labelled-affine-vector-addition-systems-with-states.md)

## Proof depends on

None.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 2.4, Propositions 2 and 3, and Appendix A.1.
