# Mean-payoff games on timed automata with three clocks are undecidable

No algorithm decides, given a priced timed game with three clocks, whether the value of its mean-payoff game from the initial location is below a given bound, even when every location costs $0$ or $1$ per time unit.

**Theorem.** A *priced timed game arena* (PTGA) $T = (L_{\mathrm{Min}}, L_{\mathrm{Max}}, \mathrm{Act}, X, \mathrm{Inv}, E, \rho, \delta, p)$ consists of disjoint sets of locations controlled by players Min and Max, with $L = L_{\mathrm{Min}} \cup L_{\mathrm{Max}}$; a finite set $\mathrm{Act}$ of actions; a finite set $X$ of clocks; an invariant $\mathrm{Inv}(\ell)$ (a zone) for each location; an enabling zone $E(\ell, a)$ for each location and action; a set $\rho(a) \subseteq X$ of clocks reset by each action; a transition function $\delta : L \times \mathrm{Act} \to L$; and prices $p : L \cup (L \times \mathrm{Act}) \to \mathbb{R}$. It is *binary-priced* if $p(\ell) \in \{0, 1\}$ for every location $\ell$. From a configuration $(\ell, \nu)$ with $\nu \in \mathrm{Inv}(\ell)$, the owner of $\ell$ chooses a timed action $(t, a)$ such that $\nu + t' \in \mathrm{Inv}(\ell)$ for all $t' \in [0, t]$ and $\nu + t \in E(\ell, a)$; the play moves to $(\delta(\ell, a), \nu')$, where $\nu'$ is $\nu + t$ with the clocks in $\rho(a)$ reset, and Min pays Max $p(\ell) \cdot t + p(\ell, a)$. Min minimizes $\limsup_{n \to \infty} \frac1n \sum_{i < n} \pi_i$ and Max maximizes $\liminf_{n \to \infty} \frac1n \sum_{i < n} \pi_i$, where $\pi_i$ is the price of the $i$-th move. For a PTGA $T$, a location $\ell$ and a budget $r$, the problem $\mathrm{MPG}(T, r)$ asks whether the value of this mean-payoff game at the state $(\ell, \mathbf 0)$, with all clocks at zero, is smaller than $r$. The source lets prices and $r$ be real; as inputs of a decision problem they are taken rational (integer prices and rational $r$ suffice for the hardness results below, whose games use prices in $\{-1, 0, 1\}$ and the budgets stated). Then:

1. $\mathrm{MPG}(T, 0)$ is undecidable for PTGAs $T$ with $3$ clocks whose location prices lie in $\{0, 1, -1\}$;
2. $\mathrm{MPG}(T, r)$ is undecidable for binary-priced PTGAs $T$ with $3$ clocks and rational $r > 0$ given as input (Theorem 14 of the source, as published; arXiv:1607.08480v1 prints $r \ge 0$).

## Remarks

The source's claims beyond the statement above.

- Theorem 5: “The decision problem MPG(T, r) for binary-priced timed automata T is undecidable for automata with three clocks, and decidable for automata with one clock.”
- Section 5: “In Appendix D.2 in [15], we show how this undecidability results extends (with the same parameters) if one defines mean payoff per time unit instead of per step. This way of averaging across time spent was considered in [10], where the authors show the undecidability of MPG(T, 0) with 5 clocks. We improve this result to show undecidability already in 3 clocks.”

## Depends on

- [Timed games](../timed-games.md)
- [Zones and difference-bound matrices](../zones-and-difference-bound-matrices.md)
- [Decidability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- S. Guha, M. Jurdziński, S. N. Krishna and A. Trivedi, "Mean-Payoff Games on Timed Automata", in *36th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2016)*, Leibniz International Proceedings in Informatics 65, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2016, article 44, doi:[10.4230/LIPIcs.FSTTCS.2016.44](https://doi.org/10.4230/LIPIcs.FSTTCS.2016.44), the published version, whose numbering is used here: Definitions 3 and 4, Section 2.1 (mean-payoff objectives), Theorem 5 and Theorem 14 (Section 5). The proof details are in the full version, arXiv:1607.08480v1 (Appendix D.1), where the binary-priced case of Theorem 14 prints $r \ge 0$.
