# Bounded-time reachability in priced timed games is undecidable

No algorithm decides whether Player 1 has a winning strategy for a bounded-time reachability objective in a priced timed game with five clocks and price rates $0$ and $1$.

**Theorem.** For [priced timed games](priced-timed-games-with-constrained-price-bounde.md) with five or more clocks, location price rates in $\{0, 1\}$ and label prices $0$, the following problem is undecidable: given such a game with a designated initial location, decide whether Player 1 has a winning strategy for the objective $\mathrm{TBReach}(K, T)$ from the initial location with all clocks at $0$. Undecidability holds already for the constants $K = 18$ and $T = 40$.

## Remarks

The source's claims beyond the statement above.

- Section 3: “This result is particularly surprising for bounded-time reachability objective, since bounded-time restriction has been shown to recover decidability in many related problems [19,12].” The source's references [19] and [12] are J. Ouaknine and J. Worrell, "Towards a theory of time-bounded verification", in *Automata, Languages and Programming*, Lecture Notes in Computer Science 6199, pp. 22–37, Springer, 2010, and T. Brihaye, L. Doyen, G. Geeraerts, J. Ouaknine, J.-F. Raskin and J. Worrell, "Time-bounded reachability for monotonic hybrid automata: Complexity and fixed points", in *ATVA 2013*, Lecture Notes in Computer Science 8172, pp. 55–70, Springer, 2013.

## Depends on

- [Priced timed games with constrained-price, bounded-time and repeated reachability objectives](priced-timed-games-with-constrained-price-bounde.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- T. Brihaye, G. Geeraerts, S. N. Krishna, L. Manasa, B. Monmege and A. Trivedi, "Adding negative prices to priced timed games", in *CONCUR 2014 – Concurrency Theory*, Lecture Notes in Computer Science 8704, pp. 560–575, Springer, 2014, doi:10.1007/978-3-662-44584-6_38; numbering of the version arXiv:1404.5894v6: Theorem 2 (item 2), the proof sketch in Section 4, and Lemma 10 of Appendix C.3 ($\mathrm{TBReach}(18, 40)$ for price rates in $\{0, 1\}$ and five or more clocks, with zero prices on labels). The source's definition of a priced timed game (Definition 2) has no designated initial configuration; its reductions start in the first instruction module with the clocks at $0$.
