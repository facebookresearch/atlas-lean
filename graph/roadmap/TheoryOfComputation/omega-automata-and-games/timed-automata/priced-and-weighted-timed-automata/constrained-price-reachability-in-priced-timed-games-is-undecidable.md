# Constrained-price reachability in priced timed games is undecidable

No algorithm decides whether Player 1 has a winning strategy for a constrained-price reachability objective in a priced timed game with two clocks.

**Theorem.** Let ${\bowtie} \in \{<, \le, =, \ge, >\}$. For [priced timed games](priced-timed-games-with-constrained-price-bounde.md) with two or more clocks and arbitrary (possibly negative) prices, the following problem is undecidable: given such a game and a configuration $(\ell_0, \nu_0)$ of it, where $\nu_0$ assigns rational values to the clocks, decide whether Player 1 has a winning strategy for the objective $\mathrm{Reach}({\bowtie} 1)$ from $(\ell_0, \nu_0)$. Undecidability therefore holds already for the constant $K = 1$.

## Remarks

The source's claims beyond the statement above.

- Section 3: “In this subclass, the set of clocks $X$ is a singleton $\{x\}$, and price-rates of the locations come from a doubleton set $\{p^-, p^+\}$ with $p^- < p^+$ two distinct elements of $\{-1, 0, 1\}$ (no condition is made on the prices $\omega(a)$ of labels $a \in \Sigma$). We call these restricted games one-clock bi-valued priced timed games, abbreviated as 1PTG($p^-$, $p^+$), or 1BPTG if $p^-$ and $p^+$ do not matter.” Theorem 3: “We have the following results: 1. 1BPTGs are determined. 2. The value of a 1BPTG can be computed in pseudo-polynomial time. 3. Given that a 1BPTG has a finite value, an $\varepsilon$-optimal strategy for Player 1 can be computed in pseudo-polynomial time. 4. Aforementioned complexities drop to polynomial time for 1PTG(0, 1) with prices of labels taken from $\mathbb{N}$.”

## Depends on

- [Priced timed games with constrained-price, bounded-time and repeated reachability objectives](priced-timed-games-with-constrained-price-bounde.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- T. Brihaye, G. Geeraerts, S. N. Krishna, L. Manasa, B. Monmege and A. Trivedi, "Adding negative prices to priced timed games", in *CONCUR 2014 – Concurrency Theory*, Lecture Notes in Computer Science 8704, pp. 560–575, Springer, 2014, doi:10.1007/978-3-662-44584-6_38; numbering of the version arXiv:1404.5894v6: Theorem 2 (item 1), the proof sketch for constrained-price reachability in Section 4, and Theorem 4 of Appendix C.2 (the objectives $\mathrm{Reach}({\bowtie}1)$ for two or more clocks); Theorem 3 (one-clock bi-valued games), in Section 3. The source's definition of a priced timed game (Definition 2) has no designated initial configuration; it plays reachability-cost games from a configuration of the game graph (Section 2: "A reachability-cost game begins with a token placed on some initial vertex"), and each reduction enters an instruction module with clock values determined by the counters (Appendix C), so the problems are posed from a given configuration.
