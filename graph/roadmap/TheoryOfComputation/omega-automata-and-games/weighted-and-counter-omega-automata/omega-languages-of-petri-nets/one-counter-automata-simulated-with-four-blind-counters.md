# One-counter automata are simulated on the block coding with four blind counters

There is a computable map sending each [real-time Büchi one-counter automaton](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md) $\mathcal A$ over a finite alphabet $\Sigma$, given by its finite description, to a [real-time Büchi $4$-blind-counter automaton](real-time-buchi-blind-counter-automata.md) $\mathcal B$ over the alphabet $\Gamma = \Sigma \cup \{A, B, 0\}$ of the [block coding](coding-of-words-by-blocks-of-zeros.md) $h$ such that:

1. for every $x \in \Sigma^\omega$, $h(x) \in L(\mathcal B)$ if and only if $x \in L(\mathcal A)$;
2. every word of $L(\mathcal B)$ outside $h(\Sigma^\omega)$ lies in the [exceptional language](words-outside-the-coding.md) $\mathcal L$.

Automata are coded by their finite descriptions (states, alphabet, transition table, initial and final states) as natural numbers by a structural encoding that is primitive recursive with primitive recursive decoding, and the map is [computed by a multi-stack machine](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) on these codes; the source fixes no encoding, and the page assumes one of this kind.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Real-time Büchi blind-counter automata](real-time-buchi-blind-counter-automata.md)
- [The coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md)
- [The exceptional language of the block coding](words-outside-the-coding.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The block-coding simulation of a one-counter automaton by four blind counters](block-coding-simulation-automaton.md)
- [The counters of the block-coding simulation on coded prefixes](counters-of-the-block-coding-simulation-on-coded-prefixes.md)
- [Words outside the coding that the block-coding simulation accepts](exceptional-words-accepted-by-the-block-coding-simulation.md)

## Expansion

A good expansion adds pages for two facts that the source states without proof (§4, p. 256):

1. for every $x \in L(\mathcal A)$, the [block-coding simulation](block-coding-simulation-automaton.md) of $\mathcal A$ has an accepting run on $h(x)$;
2. every accepting run of the block-coding simulation on a word $h(x)$ has $k_i = |u_{i-1}|$ for every $i \ge 2$, in the notation of that page.

## Sources

- O. Finkel and M. Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088 (not read; unverified); read in arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers: §4, Lemma 4.2 with its proof (pp. 253–256), Lemma 4.3 with its proof (pp. 256–257) and the proof of Lemma 4.5 (p. 258).
