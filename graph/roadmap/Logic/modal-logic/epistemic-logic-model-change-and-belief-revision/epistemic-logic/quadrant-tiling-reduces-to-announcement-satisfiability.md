# Quadrant tiling reduces to quantified announcement satisfiability

Fix a finite agent set $A$ with at least two agents and a countably infinite, effectively indexed stock of propositional atoms. For each $L\in\{\mathrm{APAL},\mathrm{GAL},\mathrm{CAL}\}$ there is a computable map from finite, finitely encoded sets $\Gamma$ of coloured [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) to formulas $\Phi^L_\Gamma$ of [the language $L$](quantified-public-announcement-logics.md) over $A$. The formula $\Phi^L_\Gamma$ holds at some world of some S5 epistemic model, with no finiteness restriction on its world set, if and only if there is a map $\lambda:\mathbb N^2\to\Gamma$ with matching colours on every horizontally or vertically adjacent pair. Tiles keep their given orientations.

## Depends on

- [Arbitrary, group and coalition announcement logics](quantified-public-announcement-logics.md)
- [Epistemic models](model.md)
- [Is S5](is-s5.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

- [Checkerboard-forcing formulas and the reduction formula](quadrant-tiling-reduction-proof/checkerboard-forcing-formulas.md)
- [A model of the reduction formula yields a quadrant tiling](quadrant-tiling-reduction-proof/satisfying-model-yields-quadrant-tiling.md)
- [A Wang tiling satisfies the epistemic tile-matching formula](wang-tiling-model-satisfies-local-formula.md)
- [The checkerboard model satisfies the forcing formulas](quadrant-tiling-reduction-proof/checkerboard-model-satisfies-forcing-formulas.md)
- [The two-agent reduction extends to more agents](quadrant-tiling-reduction-proof/more-agents-reduction.md)

## Proof sketch

For two agents, take the [reduction formula](quadrant-tiling-reduction-proof/checkerboard-forcing-formulas.md) $T_\Gamma \wedge CB_L \wedge \heartsuit$.
- **Satisfiable implies tileable:** a model satisfying it yields a valid quadrant tiling.
- **Tileable implies satisfiable:** for a valid tiling, the distinguished centre of its checkerboard model satisfies $T_\Gamma$, $\heartsuit$ and $CB_L$.

[The step to more agents](quadrant-tiling-reduction-proof/more-agents-reduction.md) gives the result for any finite $A$ with at least two agents. See [the steps of the proof](quadrant-tiling-reduction-proof/README.md).

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), Definition 3.1, p. 12; §4, pp. 12–15; §5, pp. 15–33 (including equations (9)–(12), (15), (17), and (18)); §6, pp. 33–41 (Corollary 6.1, Lemmas 6.2 and 6.3, and the proof of Theorem 6.4).
- R. Galimullin and L. B. Kuijer, *Satisfiability of arbitrary public announcement logic with common knowledge is $\Sigma^1_1$-hard*, TARK 2023, EPTCS 379, 260–271, <https://doi.org/10.4204/EPTCS.379.21>, §1, p. 261 (the established reduction for APAL, GAL and CAL without common knowledge).
