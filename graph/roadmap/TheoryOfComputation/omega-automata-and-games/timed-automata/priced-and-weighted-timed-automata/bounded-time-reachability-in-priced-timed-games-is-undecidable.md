# Bounded-time reachability in priced timed games is undecidable

No algorithm decides whether Player 1 has a winning strategy for the bounded-time reachability objective $\mathrm{TBReach}(18, 40)$ in a priced timed game with five clocks and price rates $0$ and $1$.

**Theorem.** For [priced timed games](priced-timed-games-with-constrained-price-bounde.md) with five or more clocks, location price rates in $\{0, 1\}$ and label prices $0$, the following problem is undecidable: given such a game and a configuration $(\ell_0, \nu_0)$ of it, where $\nu_0$ assigns rational values to the clocks, decide whether Player 1 has a winning strategy for the objective $\mathrm{TBReach}(18, 40)$ from $(\ell_0, \nu_0)$, that is, whether Player 1 can keep the payoff at most $18$ while the total elapsed time stays within $40$ time units.

## Remarks

The source's claims beyond the statement above.

- Section 3: “This result is particularly surprising for bounded-time reachability objective, since bounded-time restriction has been shown to recover decidability in many related problems [19,12].” The source's references [19] and [12] are J. Ouaknine and J. Worrell, "Towards a theory of time-bounded verification", in *Automata, Languages and Programming*, Lecture Notes in Computer Science 6199, pp. 22–37, Springer, 2010, and T. Brihaye, L. Doyen, G. Geeraerts, J. Ouaknine, J.-F. Raskin and J. Worrell, "Time-bounded reachability for monotonic hybrid automata: Complexity and fixed points", in *ATVA 2013*, Lecture Notes in Computer Science 8172, pp. 55–70, Springer, 2013.

## Depends on

- [Priced timed games with constrained-price, bounded-time and repeated reachability objectives](priced-timed-games-with-constrained-price-bounde.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- T. Brihaye, G. Geeraerts, S. N. Krishna, L. Manasa, B. Monmege and A. Trivedi, "Adding negative prices to priced timed games", in *CONCUR 2014 – Concurrency Theory*, Lecture Notes in Computer Science 8704, pp. 560–575, Springer, 2014, doi:10.1007/978-3-662-44584-6_38; numbering of the version arXiv:1404.5894v6: Theorem 2 (item 2), the proof sketch in Section 4, and Lemma 10 of Appendix C.3 ($\mathrm{TBReach}(18, 40)$ for price rates in $\{0, 1\}$ and five or more clocks, with zero prices on labels). The source's definition of a priced timed game (Definition 2) has no designated initial configuration; it plays reachability-cost games from a configuration of the game graph (Section 2: "A reachability-cost game begins with a token placed on some initial vertex"), and each reduction enters an instruction module with clock values determined by the counters (Appendix C), so the problems are posed from a given configuration.
