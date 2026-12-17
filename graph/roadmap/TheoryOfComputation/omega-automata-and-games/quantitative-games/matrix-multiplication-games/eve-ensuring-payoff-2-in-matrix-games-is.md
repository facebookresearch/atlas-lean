# Whether the payoff Eve can ensure is below 2 in non-negative matrix multiplication games is undecidable

For matrix multiplication games with finite sets of non-negative integer matrices, it is undecidable whether the payoff that Eve can ensure stays below $2$.

**Theorem.** There is no algorithm that, given finite sets $\mathcal{A}, \mathcal{E}$ of non-negative matrices with integer entries such that in the [matrix multiplication game](matrix-multiplication-games.md) on $(\mathcal{A}, \mathcal{E})$ either Adam can ensure payoff $< 2$ (some strategy $\sigma_0$ of Adam has $P(\sigma_0, \tau) < 2$ for every strategy $\tau$ of Eve) or Eve can ensure payoff $\ge 2$ (some strategy $\tau_0$ of Eve has $P(\sigma, \tau_0) \ge 2$ for every strategy $\sigma$ of Adam), decides which of the two holds (Lemma 4 and Theorem 6 of the source; the source phrases the problem as whether "the maximal payoff that Eve can ensure is $< 2$").

The proof yields, from a two-counter machine $M$, non-negative integer games in which Adam can ensure payoff $< 2$ if $M$, started with both counters $0$, halts, and Eve can ensure payoff $\ge 2$ otherwise; when $M$ does not halt, the game is determined with value $2$, while for halting $M$ the source leaves determinacy open (appendix, proof of Lemma 4).

## Depends on

- [Matrix multiplication games](matrix-multiplication-games.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Paired exponential encoding of a counter](paired-counter-encoding.md)
- [Reset matrices for the non-negative counter simulation](nonnegative-simulation-resets.md)
- [An invalid counter branch reduces the next reset scale](false-counter-branch-loses-growth.md)
- [A state reset annihilates a product with zero state columns](state-reset-zero-state-columns.md)

## Expansion

The paired encoding and reset maps describe the local mechanics of the reduction. Non-negative matrices cannot use cancellation as in the signed construction: a false counter branch lowers the scale copied by a counter reset, and a state reset erases the product when its state columns are zero.

The full simulation argument must establish that Eve's faithful moves preserve the control state and both encoded counters, that Adam can detect a departure from this simulation, and that a wrong-state move yields the zero state columns needed by the state reset. The counter-branch estimate alone does not establish preservation of the untested counter: the printed zero-branch map swaps that counter's coordinates too.

For a machine that halts from zero counters, justify why Adam can force a violation within a bounded number of rounds after each reset and why the repeated losses give a limsup payoff strictly below $2$ against every Eve strategy. For a machine that runs forever, justify Eve's lower bound of $2$ against arbitrary Adam moves, including resets, and Adam's matching upper bound for value $2$. The halting case does not require determinacy. Finally, show that a decision procedure distinguishing the two payoff guarantees would decide whether a two-counter machine halts from zero counters.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", *33rd Symposium on Theoretical Aspects of Computer Science (STACS 2016)*, Leibniz International Proceedings in Informatics 47, 2016, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11); numbering of arXiv:1506.04885v3: Theorem 6 with Lemma 4 (simulation of two-counter machines by non-negative integer matrices) in Section 3.
