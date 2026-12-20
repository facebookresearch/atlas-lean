# Cutting a repeated block from a position chain

This proof construction concerns a solution of a quadratic word equation whose chain-word contains a square: two consecutive copies of the same nonempty word of occurrence labels. Day, Manea and Nowotka choose such a repetition with the shortest possible half and compare the offsets in its two copies.

The ingredients to separate are Claims 15 and 16 in the proof of Lemma 14. Claim 15 tracks the offsets between two occurrences: corresponding endpoints have the same difference in offsets, and the intervening positions correspond with the same displacement. Claim 16 excludes intermediate visits to the same endpoint occurrence within the specified offset intervals. The deletion then treats the two occurrences of each repeated variable separately, removes matching factors, and restores agreement between the two images of every such variable. The expansion should distinguish the offset and exclusion claims from this final deletion step.

## Depends on

- [Chain-words of a quadratic word-equation solution](quadratic-solution-chain-word.md)
- [Square word](../../../../Combinatorics/combinatorics-on-words/repetitions-in-words/square-free-words/is-word-square.md)

## Proof depends on

None.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, [“The Hardness of Solving Simple Word Equations”](https://doi.org/10.4230/LIPIcs.MFCS.2017.18), MFCS 2017, §4, Fig. 3 and proof of Lemma 14, pp. 18:9–11, especially Claims 15 and 16 on p. 18:10.
