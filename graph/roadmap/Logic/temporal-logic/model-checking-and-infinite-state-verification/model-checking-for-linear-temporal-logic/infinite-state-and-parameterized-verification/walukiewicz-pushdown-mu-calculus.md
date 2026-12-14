# Walukiewicz's pushdown μ-calculus model checking

Parity games played on the configuration graphs of pushdown systems can be solved in exponential time, so model checking the modal mu-calculus over pushdown systems is EXPTIME-complete.

**Theorem (Walukiewicz, 2001).** Let $\mathcal P$ be a pushdown system whose control states are partitioned between two players and labelled by priorities in $\{0, \dots, d\}$. The winner of the parity game on the configuration graph of $\mathcal P$, from a given configuration, is decidable in time exponential in $|\mathcal P|$, in $d$ and in the length of the stack of this configuration, and winning strategies can be implemented by pushdown transducers. Consequently, model checking a modal $\mu$-calculus formula against the configuration graph of a pushdown system is $\mathrm{EXPTIME}$-complete, and $\mathrm{EXPTIME}$-hardness holds already for a fixed formula.

## Expansion

The pushdown game is reduced to a finite parity game whose positions summarize, for each pushed stack symbol, the claim of Eve about which control states and maximal priorities can be reached when the symbol is popped; Adam may either accept the claim or verify it by playing below. The finite game has exponentially many positions, and its parity condition is computed from the summaries. Hardness encodes alternating linear-space Turing machines.

Key unstated prerequisites needed before this node is ready for formalization:

- Parity games on infinite configuration graphs and pushdown strategies
- Reduction of pushdown parity games to finite parity games with stack-summary claims

## Depends on

None.

## Proof depends on

- [Parity games on arbitrary arenas are positionally determined](../../../../../TheoryOfComputation/omega-automata-and-games/muller-rabin-and-streett-games/parity-games-on-arbitrary-arenas-are-positionally-determined.md)

## Sources

- I. Walukiewicz, "Pushdown processes: games and model-checking", Information and Computation 164(2) (2001), 234–263, [doi:10.1006/inco.2000.2894](https://doi.org/10.1006/inco.2000.2894) (main theorems).
