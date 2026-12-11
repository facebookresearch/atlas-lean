# The padding-error language

Use the alphabet $\Gamma=\Sigma\cup\{A,B,0\}$ of the alternating padding code, with three fresh symbols. The language $\mathcal L\subseteq\Gamma^\omega$ consists of words that satisfy at least one of these two conditions:

- The word has no prefix $A0aB$ with $a\in\Sigma$.
- The word has a contiguous factor $B0^naA0^mb$ or $A0^naB0^mb$, where $a,b\in\Sigma$ and $1\le m\le n$.

The same $\mathcal L$ is used for every simulated automaton over $\Sigma$.

## Depends on

- [Alternating padding code for infinite words](alternating-padding-code.md)

## Proof depends on

None.

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), §4, definition of $\mathcal L_1$ and $\mathcal L_2$ immediately before Lemma 4.4.
