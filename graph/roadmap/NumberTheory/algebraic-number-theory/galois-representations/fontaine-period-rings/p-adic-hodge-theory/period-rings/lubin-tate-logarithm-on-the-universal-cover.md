# The Lubin–Tate logarithm on the universal cover

Let $p$ be prime, $h\ge 1$ an integer, $q=p^h$, $A=W(\mathbb F_q)$ and $E=A[1/p]$. Let $C$ be a complete algebraically closed valued extension of $E$ with the extended $p$-adic absolute value. For the Lubin–Tate law $\Gamma$ with logarithm $\ell(X)=\sum_{n\ge0}p^{-n}X^{q^n}$, let $M=\Gamma(\mathcal O_C)$ be the maximal ideal of $\mathcal O_C$ with addition given by $\Gamma$ and scalar action by $[a]_\Gamma$ for $a\in A$. Put

$$
T=\operatorname{Hom}_A(E/A,M),\qquad
V=\operatorname{Hom}_A(E,M).
$$

Then $T$ is free of rank one over $A$, and there is an exact sequence of $E$-vector spaces

$$
0\longrightarrow E\otimes_A T\longrightarrow V
\xrightarrow{\ v\mapsto\ell(v(1))\ } C\longrightarrow 0.
$$

The first map out of a nonzero term extends precomposition with the quotient $E\to E/A$, using the action $(b v)(x)=v(bx)$ of $E$ on $V$.

## Depends on

- [The Lubin–Tate law for the unramified logarithm](lubin-tate-law-for-the-unramified-logarithm.md)
- [Exact pair of maps and exact sequences of groups](../../../../../../Algebra/modules/exact-sequence-groups.md)

## Proof depends on

- [Power series identities over complete non-archimedean fields](../../../../../p-adic-numbers/power-series-identities-over-complete-nonarchimedean-fields.md), for evaluation of convergent formal identities
- The structure of the finite $p^n$-torsion of $\Gamma$ and the transition maps given by multiplication by $p$.
- Identification of the kernel of $\ell$ on $M$ with the union of the finite torsion groups.
- Surjectivity of $\ell$ onto $C$ and existence of compatible division points in $M$.
- Identification of compatible torsion sequences after rationalization with the kernel of logarithmic evaluation on $V$.

## Expansion

- Describe the finite $p^n$-torsion and the transition maps that compute $T$.
- Prove the kernel and surjectivity assertions first for the logarithm on $M$, then identify the inverse system of compatible division points, including the map from $E\otimes_A T$.

## Sources

- L. Fargues and J.-M. Fontaine, [*Vector bundles and p-adic Galois representations*](https://webusers.imj-prg.fr/~laurent.fargues/beijingcurve_version_finale.pdf#page=14), AMS/IP Studies in Advanced Mathematics 51, author PDF dated 2011, §1.1, p. 1, for linear maps, and §4.2, p. 14, for the module of points, the Tate module, its rank and sequence (1) with its logarithm map.
- J.-M. Fontaine and Y. Ouyang, [*Theory of p-adic Galois Representations*](http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf#page=184), book draft of 26 May 2022, proof of Proposition 7.35, p. 174, for the notation $V(\Gamma)$ and evaluation at $1$.
