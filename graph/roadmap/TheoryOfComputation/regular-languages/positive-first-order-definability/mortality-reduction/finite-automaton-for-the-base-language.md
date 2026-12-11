# Finite-automaton input for the base language

In Kuperberg’s reduction, the input to the monotone-closure construction is an automaton for $L_{\mathrm{base}}$, not just the assertion that this language is regular. The construction requires an effective passage from the finite machine table to such an automaton.

## Depends on

- [Typed configuration words](../typed-configuration-words.md)
- [The base language of typed configuration blocks](base-language-of-configuration-blocks.md)
- [The accepted language of an encoded NFA](../../../decision-procedures/encoded-finite-automata/language-2.md)

## Proof depends on

None.

## Expansion

Section 6.3 states that each of the three configuration-block languages $C_1,C_2,C_3$ is first-order definable and gives a regular expression over them and the separator. Identify the effective recognizers for the three types and how their automata are combined according to that expression to produce the NFA used in §6.6. This is the input needed before applying Lemma 2.4.

## Sources

- Denis Kuperberg, [*Positive First-order Logic on Words and Graphs*](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §6.3, p. 7:25, and the opening of §6.6, p. 7:27; Lemma 2.4, p. 7:4.
