# Effective translation to four blind counters

Fix a finite alphabet $\Sigma$ with at least two letters and let $\Gamma$ add three fresh symbols $A,B,0$. Use the effective numberings $(\mathcal A_z)_{z\in\mathbb N}$ of nondeterministic real-time Büchi one-counter automata with a zero test over $\Sigma$ and $(\mathcal P_w)_{w\in\mathbb N}$ of nondeterministic real-time Büchi four-blind-counter automata over $\Gamma$. There is a total computable **injective** map $g:\mathbb N\to\mathbb N$ such that for every $z$,

$$
L(\mathcal P_{g(z)})=h(L(\mathcal A_z))\cup\mathcal L.
$$

Here $h$ is the alternating padding code and $\mathcal L$ is the fixed padding-error language.

## Proof idea

Lemma 4.5 takes the union of the simulator language and $\mathcal L$. The simulator is exact on code words; everything else it accepts is already in $\mathcal L$. A one-blind-counter error recognizer is also a four-blind-counter recognizer, and effective finite union gives the required automaton.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Real-time Büchi automata with blind counters](real-time-buchi-blind-counter-automata.md)
- [Alternating padding code for infinite words](alternating-padding-code.md)
- [The padding-error language](padding-error-language.md)

## Proof depends on

- [Simulation on padded words with controlled errors](simulation-on-padded-words.md)
- [One blind counter recognizes padding errors](one-blind-counter-recognizes-padding-errors.md)
- [Effective union of blind-counter Büchi languages](effective-union-of-blind-counter-languages.md)

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), Lemma 4.5 and its proof, the disjoint decomposition after that proof, and the index map in the proofs of Theorems 5.2 and 6.1.
