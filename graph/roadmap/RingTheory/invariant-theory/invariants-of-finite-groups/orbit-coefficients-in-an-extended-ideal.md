# Orbit polynomial coefficients for an element of an extended ideal

Let $G$ be a finite group of order $n$ acting by ring automorphisms on a commutative ring $A$ with identity. Let $J$ be an ideal in the [fixed subring](fixed-subring.md) $A^G=\{x\in A: g(x)=x\text{ for all }g\in G\}$, and write $JA$ for the ideal it generates in $A$ along the inclusion $A^G\to A$. For each $a\in JA$, there exist $c_1,\ldots,c_n\in J$ such that, in $A[T]$,

$$
\prod_{g\in G}(T-g(a))=T^n+c_1T^{n-1}+\cdots+c_n,
$$

where each $c_i$ is viewed in $A$ through the inclusion $A^G\to A$.

## Sources

- The Stacks Project, revision 58aa526, More on Algebra, Lemma 15.112.3 and its proof, <https://stacks.math.columbia.edu/tag/0H34>.
