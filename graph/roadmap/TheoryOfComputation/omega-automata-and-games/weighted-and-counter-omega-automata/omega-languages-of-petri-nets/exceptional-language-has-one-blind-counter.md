# The exceptional language of the block coding is accepted with one blind counter

For every finite alphabet $\Sigma$, the [exceptional language](words-outside-the-coding.md) $\mathcal L \subseteq (\Sigma \cup \{A, B, 0\})^\omega$ of the block coding is accepted by a [real-time Büchi $1$-blind-counter automaton](real-time-buchi-blind-counter-automata.md), and there is a map sending each finite alphabet $\Sigma$, given by its list of letters, to such an automaton for it that is [computed by a multi-stack machine](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) when alphabets and automata are coded by their finite descriptions as natural numbers by a structural encoding that is primitive recursive with primitive recursive decoding; the source fixes no encoding, and the page assumes one of this kind.

## Depends on

- [The exceptional language of the block coding](words-outside-the-coding.md)
- [Real-time Büchi blind-counter automata](real-time-buchi-blind-counter-automata.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- Olivier Finkel and Michał Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here: §4, Lemma 4.4 and its proof (p. 257).
