# Successor-MSO string-to-string interpretations are not closed under composition

There are finite alphabets $\Sigma,\Gamma,\Delta$ and successor-MSO string-to-string interpretations $f:\Sigma^*\to\Gamma^*$ and $g:\Gamma^*\to\Delta^*$ such that $g\circ f$ is not a successor-MSO string-to-string interpretation.

## Depends on

- [String-to-string interpretations with successor word models](successor-string-interpretations.md)

## Proof depends on

- [MSO defines position order from word successor](input-order-from-word-successor.md)
- [MSO-definable languages are regular](../mso-definable-languages-are-regular.md)
- [The pumping criterion for non-regularity](../automata-and-expressions/the-pumping-lemma-for-regular-languages/not-is-regular-of-pumping.md)

## Expansion

Break down the counterexample in Appendix A, part 1, of the authors’ full version: the traversal of pairs of positions in its diagram and the characteristic-function test in Claim 18. The traversal specifies the successor of an output position, not its rank in a total order.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, [*String-to-String Interpretations With Polynomial-Size Output*](https://doi.org/10.4230/LIPIcs.ICALP.2019.106), ICALP 2019, §2.2, Theorem 4(1), p. 106:5. The authors’ [full version](https://arxiv.org/abs/1905.13190v1), Appendix A, pp. 16–17, gives the proof.
