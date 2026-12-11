# Nonemptiness of Büchi Turing machine ω-languages is in Σ¹₁

Let $M_z$ be the Büchi Turing machine of index $z$, reading infinite words over a finite alphabet $\Sigma$, and let $L(M_z)$ be its accepted $\omega$-language. A word is accepted if the nondeterministic machine has a complete, nonoscillating run on it that visits accepting states infinitely often. Here *complete* means that the head reaches arbitrarily large positions, and *nonoscillating* means that no position is visited infinitely often.

The index set $\{z\in\mathbb N:L(M_z)\ne\varnothing\}$ is in $\Sigma^1_1$. Nonemptiness has the form

$$
\exists x\in\Sigma^\omega\;\exists r\;[r\text{ is an accepting run of }M_z\text{ on }x],
$$

with an arithmetical predicate after the two existential second-order quantifiers.

## Depends on

- [Analytical hierarchy](../../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Büchi acceptance condition: recurrence of accepting states](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, “Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language”, *International Journal of Foundations of Computer Science* 23(7) (2012), 1481–1497, [doi:10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606). [arXiv:1107.5886v1](https://arxiv.org/abs/1107.5886v1), proof of Theorem 3.3, p. 8 (the nonemptiness formula), and proof of Theorem 4.2, p. 10.
- Olivier Finkel, “Highly Undecidable Problems for Infinite Computations”, *RAIRO – Theoretical Informatics and Applications* 43(2) (2009), 339–364, [doi:10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001). [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1), Definitions 3.1 and 3.3, pp. 7–8 (runs and Büchi acceptance on infinite input).
