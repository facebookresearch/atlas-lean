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

None.

## Expansion

The source proves item 1 as Lemma 4.2 (pp. 253–256) and obtains item 2 from Lemma 4.3 (pp. 256–257) when it proves Lemma 4.5 (p. 258). A good expansion states, as separate pages:

1. the construction of $\mathcal B$ from $\mathcal A$ (pp. 253–255);
2. the behaviour of the counters of $\mathcal B$ on the words $h(x)$ (pp. 255–256), which gives item 1;
3. Lemma 4.3 (pp. 256–257), which gives item 2.

## Sources

- Olivier Finkel and Michał Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here: §4, Lemma 4.2 with its proof (pp. 253–256), Lemma 4.3 with its proof (pp. 256–257) and the proof of Lemma 4.5 (p. 258).
