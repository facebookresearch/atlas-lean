# The Castro–Cucker alternative for Turing machines

Let $U_2\subseteq\mathbb N$ be the fixed $\Sigma^1_2$-complete set of Finkel’s Notation 2.10. Write $M_j$ for the nondeterministic Turing machine of index $j$ over the binary input alphabet $\Sigma=\{a,b\}$, with its designated states and $1'$-acceptance condition, and $L(M_j)$ for its accepted ω-language.

There is a total computable injection $\varphi:\mathbb N\to\mathbb N$ with the following two properties for every $z\in\mathbb N$:

- If $z\notin U_2$, then $L(M_{\varphi(z)})=\Sigma^\omega$.
- If $z\in U_2$, then there is no $j\in\mathbb N$ such that $L(M_j)=\Sigma^\omega\setminus L(M_{\varphi(z)})$.

## Depends on

- [Turing machine acceptance of type $1'$](one-prime-acceptance.md)
- [Analytical hierarchy and completeness under 1-reductions](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf), *RAIRO – Theoretical Informatics and Applications* **43** (2009), 339–364, Notation 2.10 and p. 351, proof of Theorem 3.17: the two properties of the injection attributed there to J. Castro and F. Cucker.
