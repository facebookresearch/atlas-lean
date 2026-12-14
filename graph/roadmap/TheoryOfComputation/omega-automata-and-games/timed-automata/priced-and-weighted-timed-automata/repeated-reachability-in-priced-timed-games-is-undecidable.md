# Repeated reachability in priced timed games is undecidable

No algorithm decides whether Player 1 has a winning strategy for a repeated reachability objective in a priced timed game with three clocks.

**Theorem.** Let $\eta \ge 0$ be a rational number. For [priced timed games](priced-timed-games-with-constrained-price-bounde.md) with three or more clocks and arbitrary prices, the following problem is undecidable: given such a game with a designated initial location, decide whether Player 1 has a winning strategy for the objective $\mathrm{RReach}(\eta)$ from the initial location with all clocks at $0$.

## Depends on

- [Priced timed games with constrained-price, bounded-time and repeated reachability objectives](priced-timed-games-with-constrained-price-bounde.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- T. Brihaye, G. Geeraerts, S. N. Krishna, L. Manasa, B. Monmege and A. Trivedi, "Adding negative prices to priced timed games", in *CONCUR 2014 – Concurrency Theory*, Lecture Notes in Computer Science 8704, pp. 560–575, Springer, 2014, doi:10.1007/978-3-662-44584-6_38; numbering of the version arXiv:1404.5894v6: Theorem 2 (item 3), the proof sketch in Section 4, and Lemma 11 of Appendix C.4 ($\mathrm{RReach}(\eta)$ for three or more clocks, with location prices and no prices on labels). The source's definition of a priced timed game (Definition 2) has no designated initial configuration; its reductions start in the first instruction module with the clocks at $0$.
