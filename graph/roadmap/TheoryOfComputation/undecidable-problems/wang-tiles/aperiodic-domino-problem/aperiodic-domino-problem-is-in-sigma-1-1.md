# The aperiodic domino problem is in Σ¹₁ in every dimension

Asking whether a subshift given by forbidden patterns has an aperiodic configuration is an analytical question of the simplest kind: it asks for a configuration, and what it asks of that configuration is arithmetical.

**Proposition.** Let $d \ge 1$. The [aperiodic domino problem](aperiodic-domino-problem.md) for $\mathbb{Z}^d$ subshifts is in [$\Sigma^1_1$](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md). This holds for each of its input types, [subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md) alike.

## Proof sketch

The input is an effective family $\mathcal{F}$ of forbidden patterns, and the question is whether $X_{\mathcal{F}}$ has an aperiodic configuration: $\exists x \in \Sigma^{\mathbb{Z}^d}$ with $x \in X_{\mathcal{F}}$ and $x$ aperiodic. Under a computable encoding of $\Sigma^{\mathbb{Z}^d}$ by $2^{\mathbb{N}}$ the existential quantifier is the second-order one of $\Sigma^1_1$, and what follows it is arithmetical with $x$ as an oracle: $x \in X_{\mathcal{F}}$ says that no pattern of $\mathcal{F}$ occurs anywhere in $x$, which is $\Pi^0_1$ relative to $x$ for an enumerated $\mathcal{F}$, and aperiodicity says that every nonzero vector of $\mathbb{Z}^d$ fails to be a period, which is $\Pi^0_2$ relative to $x$.

The input is an effective family of forbidden patterns whatever the type, the type being a restriction on the subshift that family defines, so the argument is the same in the three cases: a finite family is already such a family, and a sofic subshift, a projection $\pi(X)$ of a subshift of finite type, is effective, so it too is $X_{\mathcal{G}}$ for a recursively enumerable $\mathcal{G}$, which compactness computes from the presentation. Were a sofic instance given as the pair $(\mathcal{F}, \pi)$ instead, the same count would apply to $\exists x \in X_{\mathcal{F}}$ with $\pi(x)$ aperiodic, since $\pi$ is letter-to-letter and $\pi(x)$ is computable from $x$.

## Depends on

- [The aperiodic domino problem](aperiodic-domino-problem.md)
- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

None.

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Proposition 10 with its proof, and Definition 8 (the problem and its input types).
