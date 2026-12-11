# A 1-reduction from Turing-machine to one-counter universality

Let $\Sigma=\{a,b\}$ and $\Omega=\{a,b,E,A,B,F,0\}$. In Finkel’s effective numberings, $M_z$ is a nondeterministic Turing machine with 1′-acceptance on $\Sigma^\omega$, and $C_y$ is a real-time Büchi one-counter automaton on $\Omega^\omega$. Write $L$ for the language accepted by the indicated machine. There is a total computable injection $H:\mathbb N\to\mathbb N$ such that for every index $z$,

$$
L(M_z)=\Sigma^\omega\quad\Longleftrightarrow\quad L(C_{H(z)})=\Omega^\omega.
$$

**Proof sketch.** Finkel takes $H=H_3\circ H_2\circ H_1$. The first simulation preserves the language exactly. The next two stages accept the image of the simulated language on correctly padded words and include all words outside their code spaces. Inverting the padding tests in succession gives the displayed equivalence.

## Depends on

- [1′-acceptance of infinite words by a Turing machine](one-prime-acceptance-of-infinite-words.md)
- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [1-reducibility of index sets](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [The three machine constructions in the one-counter coding](one-counter-coding-constructions.md)

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, Definition 2.8, Lemmas 3.6–3.8 and the equivalences in the proof of Theorem 3.9, pp. 347–349; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).
