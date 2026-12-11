# Regular preimage nonemptiness is undecidable for successor-first-order interpretations

Given a successor-first-order string-to-string interpretation $f:\Sigma^*\to\Gamma^*$ and a regular language $L\subseteq\Gamma^*$, it is undecidable whether $f^{-1}(L)$ is nonempty. The question is whether **some input word** is sent to a word in $L$; both the interpretation and the regular language are given.

## Depends on

- [String-to-string interpretations with successor word models](successor-string-interpretations.md)
- [Regular languages and regular expressions](../automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

Break down the reduction from machine halting in Appendix A, part 2, of the authors’ full version. The formalization target is the **first-order** successor interpretation in the published statement; a construction using MSO in place of first-order logic would not suffice.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, [*String-to-String Interpretations With Polynomial-Size Output*](https://doi.org/10.4230/LIPIcs.ICALP.2019.106), ICALP 2019, §2.2, Theorem 4(2), p. 106:5. For the reduction see the authors’ [full version](https://arxiv.org/abs/1905.13190v1), Appendix A, pp. 17–18.
