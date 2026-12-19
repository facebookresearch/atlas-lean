# Omega-languages of Petri nets

For nondeterministic Petri nets reading infinite words, inclusion and equivalence are $\Pi^1_2$-complete, even for real-time Büchi automata with four blind counters. These are decision problems about machine indices, beyond the arithmetical hierarchy. Testing whether a language is Borel, or belongs to a prescribed additive or multiplicative Borel class at a countable level $\alpha\ge2$, is $\Pi^1_2$-hard; the Borel results below give lower bounds only.

## Comparing two languages

- [Inclusion of Petri net ω-languages is Π¹₂-complete](inclusion-of-petri-net-omega-languages.md)
- [Equivalence of Petri net ω-languages is Π¹₂-complete](equivalence-of-petri-net-omega-languages.md)
- [Turing-machine upper-bound argument for language comparison](turing-machine-comparison-upper-bound-input.md)

## How four blind counters simulate a zero test

The simulation pads the input so that the length of part of a zero block can represent the original counter. Its behavior on malformed inputs matters: the *same* error language is adjoined for every machine. The resulting translation of indices preserves and reflects both inclusion and equality.

- [Real-time Büchi automata with blind counters](real-time-buchi-blind-counter-automata.md)
- [Alternating padding code for infinite words](alternating-padding-code.md)
- [The padding-error language](padding-error-language.md)
- [Simulation on padded words with controlled errors](simulation-on-padded-words.md)
- [Effective union of blind-counter Büchi languages](effective-union-of-blind-counter-languages.md)
- [One blind counter recognizes padding errors](one-blind-counter-recognizes-padding-errors.md)
- [Effective translation to four blind counters](four-blind-counter-index-translation.md)

## Testing the topological complexity of a language

The code has effectively closed range, and the error language is effectively open and disjoint from that range. For the Borel tests, the reduction transfers the one-counter lower bounds while preserving membership in the specified class from level two on.

- [Borel classes of infinite words](borel-classes-of-infinite-words.md)
- [The padding code has effectively closed range](effective-closedness-of-the-padding-code.md)
- [Padding errors form an effectively open set disjoint from the code](effective-openness-of-padding-errors.md)
- [Universality reduction behind the one-counter Borel bounds](one-counter-borel-reduction-inputs.md)
- [Borel index-set hardness for one-counter ω-languages](one-counter-borel-index-hardness.md)
- [Borel classes under the four-blind-counter translation](borel-transfer-under-blind-counter-coding.md)
- [Hardness of the additive Borel-class test for Petri net ω-languages](additive-borel-class-hardness.md)
- [Hardness of the multiplicative Borel-class test for Petri net ω-languages](multiplicative-borel-class-hardness.md)
- [Hardness of Borelness for Petri net ω-languages](borelness-hardness.md)

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), §§2–6, especially Lemmas 4.2–4.5 and Theorems 5.1, 5.2 and 6.1.
