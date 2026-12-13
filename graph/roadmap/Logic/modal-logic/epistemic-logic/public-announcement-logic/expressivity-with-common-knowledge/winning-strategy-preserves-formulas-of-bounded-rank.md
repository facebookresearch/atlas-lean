# A winning strategy for II in the n-round game preserves announcement-free formulas of rank at most n

Let $M$ and $N$ be [epistemic models](../../model.md) over the same atoms and the same agents, let $w$ be a world of $M$, $v$ a world of $N$ and $n$ a natural number. If $(M, w) \sim_n (N, v)$, that is, if II has a winning strategy in the [$n$-round game](n-round-game-on-pointed-epistemic-models.md) $\mathcal G_n((M, w), (N, v))$, then for every [announcement-free formula](announcement-free-epistemic-formulas.md) $\varphi$ of [rank](rank-of-announcement-free-formulas.md) $|\varphi| \le n$, $M, w \models \varphi$ if $N, v \models \varphi$, under [satisfaction](../../sat.md) of epistemic formulas.

## Remarks

The source states: "**Proposition 6.3.** If $(\mathbf S, s) \sim_n (\mathbf T, t)$, then for all $\varphi$ with $|\varphi| \le n$, $(\mathbf S, s) \models \varphi$ if $(\mathbf T, t) \models \varphi$." (p. 140), and gives as its proof "The proof is standard, except perhaps for the easy extra step for $\Diamond^*$ moves." (p. 140).

## Depends on

- [Epistemic models](../../model.md)
- [The n-round game between two pointed epistemic models](n-round-game-on-pointed-epistemic-models.md)
- [Announcement-free epistemic formulas](announcement-free-epistemic-formulas.md)
- [Rank of announcement-free formulas](rank-of-announcement-free-formulas.md)
- [Satisfaction in an epistemic model](../../sat.md)

## Proof depends on

None.

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 6.2.1, p. 140, Proposition 6.3 and the sentence on its proof.
