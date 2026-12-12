# An MSO resynchronizer is bounded exactly when it has limited traversal

Fix a nonempty output alphabet. Let $R$ be a regular resynchronizer specified by an MSO formula
on input words with monadic input parameters. The following conditions are equivalent:

- There is a uniform bound on the number of old origins allowed by the formula for a single new
  origin, for every input word and every valuation of the parameters.
- There is a uniform bound on the traversal of all pairs of origin graphs related by $R$.

The two bounds need not be equal. For the first implication, recognize the MSO formula by a
finite automaton on words marked with the parameters, an old origin and a new origin. If
arbitrarily many old origins cross one position in the same direction, arbitrarily many can
induce the same state at the cut. The same suffix carrying a single target mark then works for
all of them, contradicting boundedness. Conversely, if arbitrarily many old origins are allowed
at one target, arbitrarily many lie on one side of it. Redirecting a letter from each of these
to the target gives arbitrarily large traversal next to it.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Bounded traversal of a pair of origin graphs](traversal-of-origin-graphs.md)

## Proof depends on

- [MSO-definable languages are regular](../../../mso-definable-languages-are-regular.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §4.2, Lemma 16.
