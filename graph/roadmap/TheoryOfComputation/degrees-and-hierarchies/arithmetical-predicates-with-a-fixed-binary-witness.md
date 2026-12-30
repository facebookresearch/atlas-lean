# Arithmetical predicates with a fixed binary witness

A predicate $P$ on $\mathbb N$ is arithmetical if it lies in $\Sigma_j$ or $\Pi_j$ for some finite $j$. Let $z\in 2^{\mathbb N}$ be the constant zero sequence. Then $P$ is arithmetical if and only if there is an arithmetical oracle relation $R$ such that for every $n$,

$$
\{f\in 2^{\mathbb N}:R^f(n)\}=
\begin{cases}
\{z\},&P(n),\\
\varnothing,&\neg P(n).
\end{cases}
$$

In particular every arithmetical predicate belongs to $\Sigma^1_1$ under the binary oracle definition.

## Depends on

- [The arithmetical class $\Sigma_n$](arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](arithmetical-hierarchy/is-pi.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](analytical-class-sigma-1-1.md)

## Proof depends on

- Arithmetical oracle relations are closed under conjunction and under number quantification over an oracle-computable matrix, so $P(n)\wedge\forall j\,f(j)=0$ is one.
- A computable oracle can be simulated by an ordinary computation in the matrix of an arithmetical formula.

## Expansion

Check the source for the binary oracle convention. Separate the universal number quantifier testing the zero sequence from the existential quantifier over sequences.

## Sources

- A. Callard and B. Hellouin de Menibus, *The Aperiodic Domino Problem in Higher Dimension*, DOI 10.4230/LIPIcs.STACS.2022.19, for the class convention.
