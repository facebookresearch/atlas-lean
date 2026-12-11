# Strategy correspondence between order-free synthesis and vector games

Bérard, Bollig, Lehaut and Sznajder’s Lemma 11 compares two sets of winning population triples. For a sentence $\varphi$ of $\mathrm{FO}_A[\sim]$, its forward translation should produce a parameterized vector game $G$ on the same alphabet with $\mathrm{Win}(\varphi)=\mathrm{Win}(G)$. Conversely, a game $G$ should yield such a sentence with the same winning triples. Both translations must be effective and must preserve each triple, not just whether some triple wins.

The proof passes through alternating finite blocks of events. System moves first and must leave a satisfying prefix; Environment must leave a falsifying one. The strategy correspondence to verify is between fair asynchronous executions and these block plays, and then between block plays and moves of tokens between bounded action profiles. This includes the meaning of maximal play when System has no response, and the treatment of an infinite fair asynchronous execution. In the reverse translation the sentence reads the game’s acceptance condition; agreement on a single configuration is not yet a correspondence of winning strategies.

## Depends on

- [Parameterized synthesis and winning populations](winning-populations-and-synthesis.md)
- [Parameterized vector games on bounded action counts](parameterized-vector-games.md)

## Proof depends on

- [A counting normal form for order-free process sentences](process-counting-normal-form.md)
- [Order-free sentences for vector-game acceptance conditions](vector-acceptance-sentence.md)

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §4.2, Lemma 11; [full version](https://arxiv.org/abs/1910.14294v1), Appendix C.1, Lemma 20 (normalization), and Appendix C.2, Lemmas 21–22 (the two translations).
