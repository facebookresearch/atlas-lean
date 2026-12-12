# Winning priced timed games with negative prices is undecidable

No algorithm decides whether Player 1 has a winning strategy in a priced timed game with constrained-price reachability, bounded-time
reachability or repeated reachability objectives, already with few clocks.

**Theorem.** For a [priced timed game](priced-timed-games-with-constrained-price-bounde.md), the existence of a winning strategy
for Player 1 is undecidable for each of the following objectives:

1. $\mathrm{Reach}({\bowtie} K)$, for priced timed games with two or more clocks and arbitrary prices;
2. $\mathrm{BReach}(K, T)$, for priced timed games with five or more clocks, location price rates in $\{0, 1\}$ and label prices $0$;
3. $\mathrm{RReach}(\eta)$, for priced timed games with three or more clocks and arbitrary prices.

## Remarks

The source's claims beyond the statement above.

- Section 3: “This result is particularly surprising for bounded-time reachability objective, since bounded-time restriction has been shown to recover decidability in many related problems [19,12].”
- Section 3: “In this subclass, the set of clocks $X$ is a singleton $\{x\}$, and price-rates of the locations come from a doubleton set $\{p^-, p^+\}$ with $p^- < p^+$ two distinct elements of $\{-1, 0, 1\}$ (no condition is made on the prices $\omega(a)$ of labels $a \in \Sigma$). We call these restricted games one-clock bi-valued priced timed games, abbreviated as 1PTG($p^-$, $p^+$), or 1BPTG if $p^-$ and $p^+$ do not matter.” Theorem 3: “We have the following results: 1. 1BPTGs are determined. 2. The value of a 1BPTG can be computed in pseudo-polynomial time. 3. Given that a 1BPTG has a finite value, an $\varepsilon$-optimal strategy for Player 1 can be computed in pseudo-polynomial time. 4. Aforementioned complexities drop to polynomial time for 1PTG(0, 1) with prices of labels taken from $\mathbb{N}$.”

## Depends on

- [Priced timed games with constrained-price, bounded-time and repeated reachability objectives](priced-timed-games-with-constrained-price-bounde.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- T. Brihaye, G. Geeraerts, S. N. Krishna, L. Manasa, B. Monmege and A. Trivedi, "Adding negative prices to priced timed games", in *CONCUR 2014 – Concurrency Theory*, Lecture Notes in Computer Science 8704, pp. 560–575, Springer, 2014, doi:10.1007/978-3-662-44584-6_38; numbering of the version arXiv:1404.5894v6: Theorem 2 (undecidability for the three objectives), its proof sketch in Section 4, and Theorem 3 (decidability for one-clock bi-valued games), both in Section 3.
