# Letter-to-letter rational function

A rational function in the sense of polyregular functions is computed by an unambiguous automaton whose transitions read a letter and write a word; it is letter-to-letter when every transition writes exactly one letter.

A *rational function* $f \colon \Sigma^* \to \Gamma^*$ is a string-to-string function recognised by a nondeterministic automaton in which every transition is labelled by a pair consisting of a letter from the input alphabet $\Sigma$ and a string over the output alphabet $\Gamma$, and which is unambiguous in the sense that every input string admits exactly one accepting run. The value $f(w)$ is the concatenation of the output strings along the accepting run on $w$. In the terminology of [rational relations and transducers](../automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md), this is a function realized by a transducer all of whose transitions read exactly one input letter and which has exactly one accepting path on every input; in particular it is a total rational function there.

It is *letter-to-letter* if every transition of the underlying automaton is labelled with exactly one output letter. Then the input string and the output string have the same set of positions.

## Depends on

- [Rational relations and transducers](../automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, the paragraph before Lemma 9 (definition of rational functions, citing M. Bojańczyk and W. Czerwiński, "Automata toolbox", Section 13.2) and the discussion of Claim 10 in the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings) (letter-to-letter rational functions).
