# The block coding of a one-counter language, joined with the exceptional language, is accepted with four blind counters

There is a computable map sending each [real-time Büchi one-counter automaton](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md) $\mathcal A$ over a finite alphabet $\Sigma$, given by its finite description, to a [real-time Büchi $4$-blind-counter automaton](real-time-buchi-blind-counter-automata.md) $\mathcal P_{\mathcal A}$ over $\Gamma = \Sigma \cup \{A, B, 0\}$ with

$$
L(\mathcal P_{\mathcal A}) = h(L(\mathcal A)) \cup \mathcal L,
$$

where $h$ is the [coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md) and $\mathcal L$ its [exceptional language](words-outside-the-coding.md).

Automata are coded by their finite descriptions (states, alphabet, transition table, initial and final states) as natural numbers by a structural encoding that is primitive recursive with primitive recursive decoding, and the map is [computed by a multi-stack machine](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) on these codes; the source fixes no encoding, and the page assumes one of this kind.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Real-time Büchi blind-counter automata](real-time-buchi-blind-counter-automata.md)
- [The coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md)
- [The exceptional language of the block coding](words-outside-the-coding.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [One-counter automata are simulated on the block coding with four blind counters](one-counter-automata-simulated-with-four-blind-counters.md)
- [The exceptional language of the block coding is accepted with one blind counter](exceptional-language-has-one-blind-counter.md)

## Sources

- Olivier Finkel and Michał Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here: §4, Lemma 4.5 and its proof (pp. 257–258).
