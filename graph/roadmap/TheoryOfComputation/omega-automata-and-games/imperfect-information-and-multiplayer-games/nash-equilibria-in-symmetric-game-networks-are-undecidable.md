# No algorithm decides Nash equilibrium existence in symmetric game networks with partial observation

Whether a symmetric game network, in which identical players each observe the global state only partially, has a (symmetric) Nash equilibrium is undecidable for LTL objectives with any fixed number of at least three players, and so is whether a succinctly described network has a single strategy that, followed by all players, gives a Nash equilibrium for some number of players; for symmetric equilibria with memoryless or bounded-memory strategies in a succinct network with a given number of players, from the initial configuration that the network assigns to it, the problem is EXPSPACE-complete.

**Theorem (Bouyer, Markey and Vester).** For [symmetric game networks](symmetric-game-networks-with-partial-observation.md) whose objectives are given by formulas of [linear temporal logic](../../../Logic/temporal-logic/linear-temporal-logic/formula.md):

1. For every fixed number $n\ge3$ of players, whether a symmetric $n$-player game network with LTL objectives has a Nash equilibrium, or a symmetric one, from a given configuration is [undecidable](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) (SR 2014, Theorem 16; journal, Theorem 27). Here an instance is finite: the one-player arena is given by its finite sets of states and actions and its tables $\mathrm{Mov}$ and $\mathrm{Tab}$, each $\equiv_i$ by its finite set of pairs of configurations in $\mathrm{States}^n$, the symmetric representation by the permutations $\pi_{i,j}$, the objectives by LTL formulas over atoms that are states of the players' copies, [satisfied](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md) by the plays in the objective, and the initial configuration by a tuple of states.
2. Given a [succinct symmetric game network](succinct-symmetric-game-networks.md) $\mathcal P$ with $k$ neighbour maps, it is undecidable whether there are a one-player strategy $\sigma_0$ and a number $n\ge k$ such that the profile in which all $n$ players of $\mathcal P^n$ follow $\sigma_0$, each through its own observation, forms a Nash equilibrium from the initial configuration of $\mathcal P^n$ (such a strategy is a *parameterized* symmetric Nash equilibrium); this stays undecidable when only [memoryless](succinct-symmetric-game-networks.md) strategies are allowed (journal, Theorem 30; SR 2014, Theorem 12). The same holds for a parameterized symmetric Nash equilibrium in which every player wins, whether or not strategies must be memoryless (journal, Section 5.1 with Lemmas 31 and 32; SR 2014, Theorem 12).
3. For a succinct symmetric game network $\mathcal P$ and a number $n\ge k$ of players written in binary, the problem of deciding whether $\mathcal P^n$ has, from its initial configuration (given by $\mathcal P$), a memoryless Nash equilibrium that is symmetric for a given symmetric representation of $\mathcal P^n$ and meets given constraints on the winners and losers (the constrained existence problem) belongs to [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md), and every decision problem in EXPSPACE reduces to it by a polynomial-time many-one reduction; the same holds for strategies whose memory is bounded by a given bound, even one written in binary (journal, Section 5.2 with Theorem 33 and Remark 34; SR 2014, Theorem 14).

## Remarks

The source's claims beyond the statement above. Bouyer, Markey and Vester also state that whether a symmetric Nash equilibrium exists, with or without constraints on the winners and losers, is undecidable already for two players with perfect information when objectives may be non-regular sets of plays (SR 2014, Theorem 11; journal, Theorem 26). For networks given explicitly, as in item 1, they show that deciding, for LTL objectives, whether a memoryless symmetric Nash equilibrium meeting given constraints on the winners and losers exists is PSPACE-complete (journal, Theorem 28).

## Expansion

A good expansion links pages for the steps of the proofs that no wiki page states: (i) the undecidability of halting from the blank tape for deterministic single-tape Turing machines, from which the journal's proof of item 2 reduces (Section 5.1, p. 33); (ii) the reduction of [the page on finding a Nash equilibrium in which every player wins](positive-nash-equilibrium-existence-reduces-to-existence.md) carried over to succinct networks and the parameterized problem, which the journal only outlines (p. 36), for the first half of item 2; and (iii) the upper and lower bounds of item 3 (journal, Section 5.2, Theorem 33 and Remark 34).

## Depends on

- [Symmetric game networks with partial observation](symmetric-game-networks-with-partial-observation.md)
- [Succinct symmetric game networks and memoryless strategies](succinct-symmetric-game-networks.md)
- [Formulas of linear temporal logic](../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Distributed synthesis for CTL and LTL specifications is undecidable for architecture A₀](../../../Logic/temporal-logic/temporal-specification/lower-bounds-for-hyperltl-and-hyperctl-star/distributed-synthesis-for-a0-is-undecidable.md)
- [Reducing Nash equilibrium existence to symmetric Nash equilibrium existence](reducing-nash-equilibria-to-symmetric-nash-equilibria.md)
- [Finding a Nash equilibrium in which every player wins reduces to finding any Nash equilibrium](positive-nash-equilibrium-existence-reduces-to-existence.md)
- [Matching pennies has no pure Nash equilibrium](../../../GameTheory/noncooperative-games/nash-s-theorem/matching-pennies-has-no-pure-nash-equilibrium.md)
- [The halting problem for single-tape machines is undecidable](../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric graph games with partial observation", *Information and Computation* 254, pp. 238–258, 2017, doi:[10.1016/j.ic.2016.10.010](https://doi.org/10.1016/j.ic.2016.10.010) (not read; unverified), the journal version of the same work; read in the authors' copy on their laboratory's publication server, <http://www.lsv.fr/Publis/PAPERS/PDF/BMV-ic16.pdf> (the version its footer dates July 6, 2016, as submitted to the journal), whose numbering is used here: Section 4.2 with Theorem 27 for item 1; Section 5.1, p. 32 (the parameterized problem), with Theorem 30 and Lemmas 31 and 32, for item 2; Section 5.2 with Theorem 33 and Remark 34 for item 3; Theorems 26 and 28 for the Remarks; and the closing paragraph of Section 5.1 (p. 36) for the Expansion.
- Patricia Bouyer, Nicolas Markey and Steen Vester, "Nash equilibria in symmetric games with partial observation", in *Proceedings of the 2nd International Workshop on Strategic Reasoning (SR 2014)*, Electronic Proceedings in Theoretical Computer Science 146, pp. 49–55, 2014, doi:[10.4204/EPTCS.146.7](https://doi.org/10.4204/EPTCS.146.7); read in arXiv:1404.0839v1 ([arXiv](https://arxiv.org/abs/1404.0839v1)), the published version, whose numbering is used: Remark 5 (templates), Section 3 with Theorems 11, 12, 14 and 16, and the text accompanying Theorems 12, 14 and 16.
