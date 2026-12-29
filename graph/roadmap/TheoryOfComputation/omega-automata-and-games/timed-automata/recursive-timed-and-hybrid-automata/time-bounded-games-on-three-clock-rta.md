# Three-clock recursive timed automata have undecidable time-bounded reachability games

**Theorem (Krishna, Manasa and Trivedi).** For recursive timed automata with $3$ clocks, even hierarchical ones, the time-bounded reachability game problem of [recursive hybrid automata](recursive-hybrid-automata-and-their-reachability.md) is undecidable. The input is the automaton with the partition of its locations between Achilles and the tortoise, the final locations, the initial location with a rational initial valuation, and the time bound $T \in \mathbb{N}$.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

A good expansion adds pages for the steps of the source's simulation of two-counter machines, whose halting it reduces to these games (Section 4.1, pp. 253–256; the machines start at their first instruction with both counters $0$, Definition 3, p. 252):

- the encoding of the configuration reached after $k$ steps, with counter values $c$ and $d$, by the clock values $x = 1/(2^{k+c} 3^{k+d})$, $y = 1/2^k$ and $z = 0$;
- the division component $\mathit{Div}\{a, n\}$ with its checking components (Figure 3, p. 255) and its property: entered with $a = \zeta$, it is left with $a = \zeta/n$ after $2\zeta/n$ time units when Achilles chooses the delays $\zeta/n$, a check reaches a target node within fewer than $n$ time units, and after any other delay the tortoise can keep the target nodes out of reach;
- the increment, decrement and zero-test components, which all divide $y$ by $2$; for the first counter $c$ the increment and decrement divide $x$ by $12$ and $3$ and the zero test divides $x$ by $6$, and the source treats the second counter similarly, with its own factors (p. 256); each component takes fewer than $2\beta$ time units when entered with $y = \beta$;
- the correctness of the reduction, with the source's time bounds: the simulated run of the machine takes fewer than $4$ time units in total, and a check by the tortoise in a component $\mathit{Div}\{a, n\}$ fewer than $n$ further time units (p. 256).

The source gives the zero-test component only in the authors' manuscript arXiv:1406.7289 (not read; unverified).

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, *Improved undecidability results for reachability games on recursive timed automata*, in *Games, Automata, Logics and Formal Verification (GandALF 2014)*, Electronic Proceedings in Theoretical Computer Science 161, pp. 245–259, 2014, doi:[10.4204/EPTCS.161.21](https://doi.org/10.4204/EPTCS.161.21); read as arXiv:1408.5968v1, <https://arxiv.org/abs/1408.5968v1>, which carries the published pagination: Theorem 1, case 3, and its hierarchical clause (p. 252), Definition 3 (p. 252) and Lemma 1 with its proof (Section 4.1, pp. 253–256, Figure 3 on p. 255).
