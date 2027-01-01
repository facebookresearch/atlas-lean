# Letter-to-letter rational function

A rational function in the sense of polyregular functions is computed by an unambiguous automaton whose transitions read a letter and write a word; it is letter-to-letter when every transition writes exactly one letter.

A [finite transducer](../../regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md) defines a *rational function* $f\colon\Sigma^*\to\Gamma^*$ here as follows. Each move consumes one symbol of $\Sigma$ and emits a word over $\Gamma$, possibly empty. The machine may have several choices, but for each input $w$ exactly one run succeeds. Reading the words emitted by that run in sequence gives $f(w)$.

In the *letter-to-letter* case each move emits one symbol. Thus the $i$-th input position corresponds to the $i$-th output position, in order.

## Depends on

- [Rational relations and transducers](../../regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 4, the paragraph before Lemma 9 (definition of rational functions, citing M. Bojańczyk and W. Czerwiński, "Automata toolbox", Section 13.2) and the discussion of Claim 10 in the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings) (letter-to-letter rational functions).
