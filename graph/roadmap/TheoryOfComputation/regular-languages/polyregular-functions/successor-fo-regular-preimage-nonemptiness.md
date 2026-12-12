# Regular preimage nonemptiness is undecidable for successor-first-order interpretations

Given a successor-first-order string-to-string interpretation $f:\Sigma^*\to\Gamma^*$ and a regular language $L\subseteq\Gamma^*$, it is undecidable whether $f^{-1}(L)$ is nonempty. The question is whether **some input word**, of any length, is sent to a word in $L$.

The input specifies the total function $f$, not just its interpretation formulas. Those formulas determine $f(w)$ for $|w|\geq 2$. For the remaining words, the values are given explicitly: $f(\varepsilon)$ for the empty word and $f(a)$ for each letter $a\in\Sigma$.

## Depends on

- [String-to-string interpretations with successor word models](successor-string-interpretations.md)
- [Regular languages and regular expressions](../automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

The published Theorem 4(2) states undecidability for **successor-first-order** interpretations. Appendix A of the authors’ full version gives the halting reduction using a **successor-MSO** interpretation, then says the proof “could be improved” to make the interpretation first-order (pp. 17–18). An expansion must supply the explicit successor-first-order construction; the MSO construction alone does not establish the stated restriction.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, [*String-to-String Interpretations With Polynomial-Size Output*](https://doi.org/10.4230/LIPIcs.ICALP.2019.106), ICALP 2019, §2.2, Definition 2 and footnote 1, p. 106:4 (the short-input convention), and Theorem 4(2), p. 106:5 (the undecidability statement). See the authors’ [full version](https://arxiv.org/abs/1905.13190v1), Appendix A, pp. 17–18, for the MSO reduction and the remark on its first-order refinement.
