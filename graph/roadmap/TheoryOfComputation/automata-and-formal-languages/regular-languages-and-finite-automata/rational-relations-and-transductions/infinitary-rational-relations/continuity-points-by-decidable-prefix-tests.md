# Continuity points of an ω-rational function by decidable prefix tests

Let $\mathcal T$ be a Büchi transducer over finite alphabets $\Sigma$ and $\Gamma$ whose relation is functional, and let $F\colon D\to\Gamma^\omega$, $D\subseteq\Sigma^\omega$, be its [ω-rational function](infinitary-rational-relations-and-omega-rational.md). For a finite word $w\in\Sigma^*$ and $m\in\mathbb N$ let $P(\mathcal T,w,m)$ be the statement that all words $F(y)$ with $y\in D\cap w\Sigma^\omega$ have the same prefix of length $m$; it holds if $D\cap w\Sigma^\omega=\emptyset$.

1. There is an algorithm that decides $P(\mathcal T,w,m)$ from $\mathcal T$, $w$ and $m$.
2. A point $x\in D$ is a point of continuity of $F$ if and only if for every $m$ there is $k$ such that $P(\mathcal T,w,m)$ holds for the prefix $w$ of $x$ of length $k$.
3. The set of codes of Büchi transducers whose relation is functional and whose function has a point of continuity belongs to $\Sigma^1_1$.

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The analytical class $\Sigma^1_n$](../../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma.md)

## Proof depends on

- [Restricting a Büchi transducer to the inputs with a given prefix](restricting-a-buchi-transducer-to-an-input-prefix.md), for item 1
- [Computable projections](../part-02/computable-projections.md): regular domain and image, effectively
- [Correctness of the Büchi emptiness test](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/is-empty-b-iff.md)
- [Tm2 Decidable functional](../part-02/tm2-decidable-functional.md): functionality is decidable
- [Continuous At subtype iff prefix](../part-02/continuous-at-subtype-iff-prefix.md)

## Expansion

The product of a transducer with an automaton that checks a fixed input prefix has a page of its own, listed first under Proof depends on. No further steps need pages. A source check compares the statement with the membership part of the cited proof.

## Sources

- O. Finkel, "Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language", *International Journal of Foundations of Computer Science* 23(7):1481–1497, 2012, doi:[10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606); in the numbering of arXiv:1107.5886v1, Section 4.2 and Theorem 4.6 (not read; unverified), for the membership question.
- The three assertions are derived here.
