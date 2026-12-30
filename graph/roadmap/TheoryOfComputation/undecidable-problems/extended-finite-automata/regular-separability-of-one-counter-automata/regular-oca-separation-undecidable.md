# Regular separability of one-counter automata is undecidable

There is no algorithm that takes two [one-counter automata](one-counter-automata-and-one-counter-nets.md) $A,B$ over a common finite alphabet $\Sigma$ and always decides whether some regular language $R\subseteq\Sigma^*$ [separates](language-separation.md) $L(A)$ from $L(B)$. The requirement is $L(A)\subseteq R$ and $R\cap L(B)=\varnothing$, with $R$ accepted by a finite automaton.

The input consists of the finite descriptions of the two machines, with integers in binary. The alphabet can vary from pair to pair. The machines may test for zero, may have silent moves and must reach their exact final configurations to accept. The input languages need not be disjoint.

## Depends on

- [One-counter automata and one-counter nets](one-counter-automata-and-one-counter-nets.md)
- [Separation by a class of languages](language-separation.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Definite languages are regular](definite-languages-are-regular.md)
- [Undecidability of separation by any class containing the definite languages](oca-separation-undecidable.md)

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), abstract, §1, pp. 20:1–20:3 (regular case of Theorem 2), and §2, pp. 20:3–20:4 (acceptance).
