# Undecidability of separation by any class containing the definite languages

Fix a language class $\mathcal F$ which, over each finite alphabet $\Sigma$, contains every [definite language](definite-languages.md) over $\Sigma$. Write $\mathcal F_\Sigma$ for the languages of the class over that alphabet.

There is no algorithm that, given an ordered pair of [one-counter automata](one-counter-automata-and-one-counter-nets.md) $A,B$ over a common finite alphabet $\Sigma$, always decides whether $L(A)$ is [separable from](language-separation.md) $L(B)$ by $\mathcal F_\Sigma$. In other words, the question is whether

$$
\exists S\in\mathcal F_\Sigma,\qquad L(A)\subseteq S\quad\text{and}\quad S\cap L(B)=\varnothing.
$$

The class is fixed before the input is given. The alphabet may vary with the input. The automata are given by finite descriptions with binary integers, may use zero tests and silent moves, and accept by exact final configuration. There is no promise that their languages are disjoint.

## Depends on

- [One-counter automata and one-counter nets](one-counter-automata-and-one-counter-nets.md)
- [Separation by a class of languages](language-separation.md)
- [Definite languages](definite-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Polynomial reduction from two-counter rejection to separability](polynomial-separation-reduction.md)
- [Simulating a binary decider on encoded counter inputs](encoded-two-counter-simulation.md)
- [Computable predicates are decidable by multi-tape machines](../../../equivalence-of-models/tm2-decidable-implies-multi-tape-decidab.md)
- [Space hierarchy theorem for space-constructible bounds](../../../computational-complexity/hierarchy-theorems-and-barriers/space-hierarchy-theorem/space-hierarchy-theorem-for-space-constructible.md)

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §1, pp. 20:1–20:3 (problem, encoding and Theorem 2), §2, p. 20:4 (acceptance), and §7, pp. 20:23–20:25 (proof of Theorem 2).
