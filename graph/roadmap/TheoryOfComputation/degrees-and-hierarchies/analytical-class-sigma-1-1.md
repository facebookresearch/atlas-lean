# The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions

A decision problem on the natural numbers is in $\Sigma^1_1$ if it asks for the existence of an infinite binary sequence satisfying an arithmetical condition.

**Definition.** A decision problem $P : \mathbb{N} \to \{0, 1\}$ is in $\Sigma^1_1$ if there is an arithmetical relation $R$ such that $P(n) = 1$ exactly when there is $f \in 2^{\mathbb{N}}$ with $R^f(n)$, where $R^f$ is the relation $R$ with $f$ given as an oracle (Definition 6 of the source). A problem is *$\Sigma^1_1$-hard* if every problem in $\Sigma^1_1$ many-one reduces to it, and *$\Sigma^1_1$-complete* if moreover it is in $\Sigma^1_1$. These are many-one reductions, as in the theorems that use this page; the page on the [injective version of hardness](analytical-hierarchy/is-analytical-sigma-hard.md) defines hardness with injective computable reductions.

## Depends on

- [The analytical class $\Sigma^1_n$](analytical-hierarchy/is-analytical-sigma.md)
- [$\Sigma^1_n$-hardness under injective reductions](analytical-hierarchy/is-analytical-sigma-hard.md)
- [The arithmetical class $\Sigma_n$](arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](arithmetical-hierarchy/is-pi.md)

## Proof depends on

None.

## Remarks

**The source's version.** Callard and Hellouin de Menibus, Section 2.2, after Definition 6, note that every arithmetical set is $\Sigma_1^1$ and that $\Sigma_1^1$ sets are far harder computationally than arithmetical ones. By analogy with topology, if the $\Sigma_1^0$ sets play the part of the open sets, the $\Sigma_1^1$ sets are not even Borel.

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Definition 6 (the class $\Sigma^1_1$) and the hierarchy of undecidability in Section 2.2.
