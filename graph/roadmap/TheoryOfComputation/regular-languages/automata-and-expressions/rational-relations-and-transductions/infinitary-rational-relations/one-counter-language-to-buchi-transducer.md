# Coding a real-time Büchi one-counter language by an infinitary rational relation

Let $\Omega=\{a,b,E,A,B,F,0\}$, let $\Omega'=\Omega\cup\{C\}$, and use effective enumerations $(\mathcal C_z)_{z\in\mathbb N}$ of real-time Büchi one-counter automata over $\Omega$ and $(\mathcal T_z)_{z\in\mathbb N}$ of two-tape Büchi automata over $\Omega'$ on both tapes. Write $L(\mathcal C_z)$ for the accepted language and $R(\mathcal T_z)$ for the accepted relation. For $x=x_1x_2\cdots\in\Omega^\omega$ define

$$
h(x)=C0x_1 C0^2x_2 C0^3x_3\cdots,\qquad
\alpha=C0 C0^2 C0^3\cdots,
$$

where $0^n$ is a block of $n$ copies of the letter $0$. The separators $C$ make $h$ injective.

**Lemma.** There is an injective computable function $H'\colon\mathbb N\to\mathbb N$ such that for every $z\in\mathbb N$,

$$
R(\mathcal T_{H'(z)})=(\Omega'^\omega\times\Omega'^\omega)\setminus
\{(h(x),\alpha):x\in\Omega^\omega\setminus L(\mathcal C_z)\}.
$$

Thus the simulation matches the original acceptance test on the coded slice $h(\Omega^\omega)\times\{\alpha\}$ and accepts every pair off that slice. In particular it is not a simulation that rejects malformed codes.

## Proof sketch

The STACS 2006 paper constructs a two-tape Büchi automaton that simulates $\mathcal C_z$ on pairs $(h(x),\alpha)$, without any constraint on its behavior off that slice (Lemma 7). It also shows that the complement of the coded slice is an infinitary rational relation (Lemma 8). The union, used in the proof of Theorem 9, adds every pair outside the slice without changing acceptance on it. The 2009 paper states the effective, injective map on automaton indices (Lemma 4.5).

## Depends on

- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Real-time Büchi one-counter automata](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The two constructions that this coding combines are distinct proof prerequisites: a two-tape automaton simulating the one counter on the coded slice (Lemma 4.2), and an automaton recognizing exactly the complement of the coded slice (Lemma 4.3). State both constructions, including how their reading heads advance on the two tapes, and explain the effective, injective passage from one-counter indices to the indices of the union automata.

## Sources

- Olivier Finkel, “Highly Undecidable Problems For Infinite Computations,” *RAIRO – Theoretical Informatics and Applications* 43(2), 339–364 (2009), [doi:10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001); [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1), Lemma 4.5 for the effective, injective index map, following the results recalled in Lemmas 4.2–4.3 and Proposition 4.4.
- Olivier Finkel, “On the Accepting Power of 2-Tape Büchi Automata,” *STACS 2006*, Lecture Notes in Computer Science 3884, 301–312 (2006), [doi:10.1007/11672142_24](https://doi.org/10.1007/11672142_24); [arXiv:0712.0165v1](https://arxiv.org/abs/0712.0165v1), Lemmas 7–8 for the two constructions and the proof of Theorem 9 for their union. This is reference [18] of the 2009 paper.
