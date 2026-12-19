# Deterministic membership of a timed language

Fix a class $\mathcal D$ of deterministic timed automata: $\mathrm{DTA}$, $\mathrm{DTA}_k$, $\mathrm{DTA}_{-,m}$ or $\mathrm{DTA}_{k,m}$, with the indicated bounds fixed in advance. Given a nondeterministic timed automaton $A$ over a finite alphabet $\Sigma$, the **$\mathcal D$ membership problem** asks whether there exists an automaton $B\in\mathcal D$ over $\Sigma$ such that $L(A)=L(B)$ as sets of finite timed words. There is no prescribed bound on the number of locations of $B$. The question concerns membership of a *language* in a class of recognizable languages, not membership of an individual word in $L(A)$.

For the one-clock input problem, $A$ has one clock and no silent transitions. This input restriction does not impose a clock bound on $B$.

## Depends on

- [Timed automata with reset-point semantics](reset-point-timed-automata.md)
- [Deterministic recognizers and their resource bounds](deterministic-recognizers.md)

## Proof depends on

None.

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4), *Logical Methods in Computer Science* 18(2), article 9 (2022), §§1.2–1.3, pp. 9:3–9:5, and §5, p. 9:18, “Deterministic membership problems.”
