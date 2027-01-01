# Finding a Nash equilibrium in which every player wins reduces to finding any Nash equilibrium

Let $\mathcal G$ be an $n$-player [symmetric game network](symmetric-game-networks-with-partial-observation.md) with a symmetric representation $\pi$ and with objectives given by [formulas of linear temporal logic](../../../Logic/temporal-logic/linear-temporal-logic/formula.md) over atoms that are states of the players' copies, each objective being the set of plays that [satisfy](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md) its formula, and let $t_0$ be a configuration of $\mathcal G$. There is a polynomial-time construction that produces from these a $2n$-player symmetric game network $\mathcal G'$, with objectives again given by LTL formulas and with a symmetric representation $\pi'$, together with a configuration $t_0'$ of $\mathcal G'$, such that:

1. $\mathcal G$ has a Nash equilibrium from $t_0$ under which every player wins exactly when $\mathcal G'$ has a Nash equilibrium from $t_0'$;
2. $\mathcal G$ has a Nash equilibrium from $t_0$ that is symmetric for $\pi$ and under which every player wins exactly when $\mathcal G'$ has a Nash equilibrium from $t_0'$ that is symmetric for $\pi'$.

Both equivalences also hold when only [memoryless](succinct-symmetric-game-networks.md) strategies are allowed.

## Remarks

The source's claims beyond the statement above. Bouyer, Markey and Vester state that the equivalences also hold for strategies with bounded memory (journal, Proposition 23 and Lemma 24, p. 22; SR 2014, Proposition 13).

## Depends on

- [Symmetric game networks with partial observation](symmetric-game-networks-with-partial-observation.md)
- [Succinct symmetric game networks and memoryless strategies](succinct-symmetric-game-networks.md)
- [Formulas of linear temporal logic](../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)

## Proof depends on

- [Matching pennies has no pure Nash equilibrium](../../../GameTheory/noncooperative-games/nash-s-theorem/matching-pennies-has-no-pure-nash-equilibrium.md)

## Sources

- Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric graph games with partial observation", *Information and Computation* 254, pp. 238–258, 2017, doi:[10.1016/j.ic.2016.10.010](https://doi.org/10.1016/j.ic.2016.10.010) (not read; unverified), the journal version of the same work; read in the authors' copy on their laboratory's publication server, <http://www.lsv.fr/Publis/PAPERS/PDF/BMV-ic16.pdf> (the version its footer dates July 6, 2016, as submitted to the journal), whose numbering is used here: Proposition 23 and Lemmas 24 and 25 with their proofs (Section 3.2, pp. 22–25), including the construction of $\mathcal G'$ and of $\pi'$.
- Patricia Bouyer, Nicolas Markey and Steen Vester, *Nash equilibria in symmetric games with partial observation*, in *Proceedings of the 2nd International Workshop on Strategic Reasoning (SR 2014)*, Electronic Proceedings in Theoretical Computer Science 146, pp. 49–55, 2014, doi:[10.4204/EPTCS.146.7](https://doi.org/10.4204/EPTCS.146.7); read in arXiv:1404.0839v1 ([arXiv](https://arxiv.org/abs/1404.0839v1)), the published version, whose numbering is used: Proposition 13 (Section 3), the same reduction.
