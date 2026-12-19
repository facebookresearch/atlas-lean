# Polynomial reduction from two-counter rejection to separability

Fix a [total deterministic two-counter decider](total-two-counter-deciders.md) $M$ with instruction alphabet $\Sigma$. Let $\mathcal F_\Sigma$ be any class of languages over $\Sigma$ containing every [definite language](definite-languages.md) over $\Sigma$.

The map taking $k\in\mathbb N$ to the ordered pair of [one-counter projections](counter-projections.md) $(A_1,A_2)$ of $M$ for $k$ is computable in polynomial time. The input size is the binary length of $k$; the output uses explicit finite automaton tables and binary integers for updates and counter values. For every $k$,

$$
k\notin L(M) \quad\Longleftrightarrow\quad
L(A_1)\text{ is separable from }L(A_2)\text{ by }\mathcal F_\Sigma.
$$

The construction reverses the answer for **acceptance**: on an accepted input the languages intersect, and on a rejected input a definite separator suffices. The output is the pair of automata, not a separator.

## Depends on

- [Total deterministic two-counter deciders](total-two-counter-deciders.md)
- [One-counter automata and one-counter nets](one-counter-automata-and-one-counter-nets.md)
- [The two one-counter projections](counter-projections.md)
- [Separation by a class of languages](language-separation.md)
- [Definite languages](definite-languages.md)
- [Polynomial-time computability under given encodings](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time-with-encoding.md)

## Proof depends on

- [Common accepted words are exactly accepting computations](common-accepted-words.md)
- [A definite separator after rejection](definite-separator-on-rejection.md)

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §1, p. 20:3 (encoding), and §7, Proposition 31, pp. 20:23–20:25 (the direction of the answers is given by (a) and (b)).
