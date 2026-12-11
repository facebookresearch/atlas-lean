# Reduction from machine mortality to positive word-language definability

From a deterministic Turing machine $M$ one can effectively construct a regular language of finite words over a finite powerset alphabet, ordered by inclusion, which is $\mathrm{FO}^+$-definable if and only if $M$ is mortal.

## Depends on

- [Mortality of a deterministic Turing machine](mortality-of-a-turing-machine.md)
- [Positive first-order definability](is-foplus-definable.md)
- [Regular languages and finite automata](../automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Three cyclic copies of the states preserve mortality](cyclic-state-copies-preserve-mortality.md)
- [The base language of typed configuration blocks](mortality-reduction/base-language-of-configuration-blocks.md)
- [Finite-automaton input for the base language](mortality-reduction/finite-automaton-for-the-base-language.md)
- [Endpoint cases in the mortal-machine word game](mortality-reduction/endpoint-cases-for-the-mortal-machine-game.md)
- [A finite automaton for monotone closure](automaton-for-monotone-closure.md)
- [Ordered-game criterion for failure of positive definability](ordered-word-game-criterion-for-nondefinability.md)

## Expansion

The construction first works over an ordered alphabet of base letters and selected pairs of base letters (§6.4). Its language is the monotone closure of the base language (§6.6). Lemma 2.4 takes an NFA as input: first construct one for the base expression in §6.3. Expand the common-upper-bound properties for configuration words (§6.5) and the two game arguments separately: long runs supply Duplicator’s word pairs (§6.7), whereas a uniform run bound is used for Spoiler’s strategy through configuration heights and the integer game (§6.8). The mortal case must account for endpoints before applying the local-factor and ambiguous-factor arguments. The reduction also needs the passage from this ordered alphabet to a full powerset alphabet in Remark 6.25.

## Sources

- Denis Kuperberg, [“Positive First-order Logic on Words and Graphs”](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), proof of Theorem 6.1, §§6.1–6.8, pp. 7:22–7:33, including Remark 6.25.
