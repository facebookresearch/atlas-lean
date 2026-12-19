# A square in a chain-word gives a shorter solution

Let $h$ solve a quadratic word equation $\alpha=\beta$ with nonempty sides: each variable occurs at most twice in $\alpha\beta$, and its image under $h$ may be empty. Suppose one of the chain-words of $h$ contains a square as a factor. That is, the chain-word has the form $u v v w$ with $v$ nonempty, where the letters of $v$ record both the variable and its occurrence number.

Then $h$ is not minimal: there is a solution $g$ of the same equation with $|g(\alpha)|<|h(\alpha)|$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Chain-words of a quadratic word-equation solution](quadratic-solution-chain-word.md)
- [Square word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-word-square.md)

## Proof depends on

- [Cutting a repeated block from a position chain](position-chain-factor-deletion.md)

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, [“The Hardness of Solving Simple Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2017.18), MFCS 2017, §2, p. 18:4 (minimality), and §4, Lemma 14, Fig. 3 and proof, pp. 18:9–11.
- The same authors, [“Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2019.44), MFCS 2019, §2, p. 44:4 (square and factor), and §3, Definition 10 and Lemma 11, p. 44:7 (the chain-word formulation).
