# Limited traversal is equivalent to boundedness

Let $R$ be a regular resynchronizer over a finite input alphabet, with a finite nonempty output alphabet.
Use the model in which a single monadic second-order formula on the input, with input set parameters,
tests each old and new origin. The following are equivalent:

- There is an integer $k\ge 0$ such that every pair of origin graphs related by $R$ has $k$-traversal.
- There is an integer $b\ge 0$ such that for every nonempty input, every valuation of the parameters and every
  target position $y$, the formula allows at most $b$ distinct source positions to move to $y$.

The output word of a graph may be empty. The bounds in the two conditions need not be chosen equal.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Traversal of input positions by old origins](origin-traversal.md)

## Proof depends on

- [MSO-definable languages are regular](../../../../omega-automata-and-games/monadic-logic-on-infinite-words/mso-definable-languages-are-regular.md), the Büchi–Elgot–Trakhtenbrot theorem

## Sources

- D. Kuperberg and J. Martens, [*Regular Resynchronizability of Origin Transducers Is Undecidable*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.58/LIPIcs.MFCS.2020.58.pdf), MFCS 2020, LIPIcs 170, article 58, §3.1, pp. 58:4–58:5, Definitions 2, 3 and 8, pp. 58:5–58:6, and §4.2, Lemma 16 and its proof, p. 58:9 (which uses a letter of the output alphabet).
