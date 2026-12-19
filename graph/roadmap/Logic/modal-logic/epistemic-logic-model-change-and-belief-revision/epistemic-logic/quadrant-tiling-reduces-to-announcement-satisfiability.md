# Quadrant tiling reduces to quantified announcement satisfiability

Fix a finite agent set $A$ with at least two agents and a countably infinite, effectively indexed stock of propositional atoms. For each $L\in\{\mathrm{APAL},\mathrm{GAL},\mathrm{CAL}\}$ there is a computable map from finite, finitely encoded sets $\Gamma$ of coloured [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) to formulas $\Phi^L_\Gamma$ of [the language $L$](quantified-public-announcement-logics.md) over $A$. The formula $\Phi^L_\Gamma$ holds at some world of some S5 epistemic model, with no finiteness restriction on its world set, if and only if there is a map $\lambda:\mathbb N^2\to\Gamma$ with matching colours on every horizontally or vertically adjacent pair. Tiles keep their given orientations.

## Depends on

- [Arbitrary, group and coalition announcement logics](quantified-public-announcement-logics.md)
- [Epistemic models](model.md)
- [Is S5](is-s5.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

- [A Wang tiling satisfies the epistemic tile-matching formula](wang-tiling-model-satisfies-local-formula.md)
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)

## Expansion

The construction has a heart at the root, a tile-matching conjunct, and a logic-specific checkerboard conjunct. A square agent links each square's centre and sides, and an edge agent links facing sides and links the centres. Let $\Pi$ consist of the colour atoms, the four directions and the four centre suits (§5, p. 21, just before §5.1). For each finite depth $n$, the intended cycle condition compares the starting centre with a centre in the square reached after right–up–left–down, up to $n$-bisimilarity over $\Pi$. The reachability condition likewise compares a reachable centre with a world in the edge agent's class, up to $n$-bisimilarity over $\Pi$. The latter condition supplies the role of common knowledge for propagating the tiling conditions; it does not use a common-knowledge operator. The two-agent CAL construction uses the full coalition, so the complement has no nontrivial announcement to make.

The remaining proof obligations are to verify the checkerboard conjunct in the checkerboard model of a tiling (Lemma 6.3, checks 5–11, pp. 39–40) and to extract valid finite patches from an arbitrary satisfying model using bounded bisimilarity (Definition 4.1, Lemmas 4.2 and 4.4, Corollary 6.1 and the proof of Lemma 6.2), then pass to an infinite tiling by compactness (pp. 36–37). The extraction uses a square to the right and a square above, and reads one tile for the whole square at each centre (proof of Lemma 6.2, pp. 34–36). An expansion states the checkerboard conjunct exactly, checks that it forces the steps used in the extraction, and checks the tile-matching conjunct against that reading.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), Definition 3.1, p. 12; §4, pp. 12–15; §5, pp. 15–33 (including equations (9)–(12), (15), (17), and (18)); §6, pp. 33–41 (Corollary 6.1, Lemmas 6.2 and 6.3, and the proof of Theorem 6.4).
- R. Galimullin and L. B. Kuijer, *Satisfiability of arbitrary public announcement logic with common knowledge is $\Sigma^1_1$-hard*, TARK 2023, EPTCS 379, 260–271, <https://doi.org/10.4204/EPTCS.379.21>, §1, p. 261 (the established reduction for APAL, GAL and CAL without common knowledge).
