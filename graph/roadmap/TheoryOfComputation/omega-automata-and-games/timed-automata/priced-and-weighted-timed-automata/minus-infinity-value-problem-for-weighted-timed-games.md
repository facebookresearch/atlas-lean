# The minus-infinity value problem for weighted timed games is undecidable

No algorithm decides, given a weighted timed game and an initial location, whether the value of the game from that location with all clocks at zero is $-\infty$.

**Theorem.** It is undecidable, given a [weighted timed game](weighted-timed-games.md) $\mathcal{G}$ and an initial location $\ell_I$, whether $\mathrm{Val}_{\mathcal{G}}(\ell_I, \mathbf{0}) = -\infty$, where $\mathbf{0}$ is the valuation with all clocks equal to $0$ (Proposition 3.12 of the source). This holds already when every final weight is $0$. Games are coded by natural numbers through a fixed coding computable in both directions.

## Remarks

The source's claims beyond the statement above.

- The problem becomes decidable, and $\mathbf{EXP}$-complete, for almost-divergent weighted timed games, in which the weight of every play along a cycle of regions is at most $-1$, exactly $0$ or at least $1$, with a further condition on cycles of weight $0$ (Proposition 3.11, p. 20:25, with Definition 3.6, p. 20:23); for such games the source states that the configurations of value $-\infty$ can be determined beforehand, before the other values are approximated (Section 3, p. 20:25).

## Depends on

- [Weighted timed games](weighted-timed-games.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reducing a strict value threshold to value minus infinity](reducing-a-strict-value-threshold-to-value-minus-infinity.md): for the reduction from the value form of the existence problem.
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): for that computable reduction.
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): for carrying undecidability along it.

## Expansion

The remaining step is the undecidability of the question that the lemma above reduces to this problem: given a weighted timed game $\mathcal{G}$ with one target location and final weights $0$, a location $\ell_0$ and a non-negative integer $\alpha$, does some strategy of Min have value below $\alpha$ from $(\ell_0, \mathbf{0})$, that is, is $\mathrm{Val}_{\mathcal{G}}(\ell_0, \mathbf{0}) < \alpha$? This is the value form of the existence problem for weighted timed games. The source takes the step from the undecidability of the existence problem, which it credits to Bouyer, Brihaye and Markey for non-negative weights and the comparison $\le$, and to Brihaye, Geeraerts, Narayanan Krishna, Manasa, Monmege and Trivedi for arbitrary weights and every comparison. The second result is stated in the pointwise form, the existence of a strategy of Min all of whose plays reach the target with a weight satisfying the comparison ([Winning priced timed games with negative prices is undecidable](winning-priced-timed-games-with-negative-prices.md)); the step needs the value form.

## Sources

- D. Busatto-Gaston, B. Monmege and P.-A. Reynier, "Optimal controller synthesis for timed systems", *Logical Methods in Computer Science* 19(1):20, 2023, doi:10.46298/lmcs-19(1:20)2023, <https://lmcs.episciences.org/7419>; numbering of arXiv:2104.12577v5: Proposition 3.12 with its proof, Proposition 3.11 (the almost-divergent case) and the definition of almost-divergent games, in Section 3.
