# Deterministic recognizers over finite nondecreasing timed words

A timed automaton in the reset-point model is **deterministic** if it has exactly one initial location and satisfies the following rule condition. For any two rules $(p,a,\varphi,Y,q)$ and $(p,a,\psi,Z,q')$ from the same location on the same letter, if some nonnegative clock valuation satisfies both guards, then $Y=Z$ and $q=q'$. Guards may overlap when the resets and the destination agree. A word need not have a run.

Write $\mathrm{DTA}$ for this class. For $k,m\in\mathbb N$, the subclasses $\mathrm{DTA}_k$, $\mathrm{DTA}_{-,m}$ and $\mathrm{DTA}_{k,m}$ restrict, respectively, the number of clocks to at most $k$, every integer guard constant $z$ to $|z|\le m$, or both. The dash means there is no prescribed bound on the number of clocks; every individual automaton still has finitely many.

## Depends on

- [Timed automata with reset-point semantics](reset-point-timed-automata.md)

## Proof depends on

None.

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4), *Logical Methods in Computer Science* 18(2), article 9 (2022), §1.2, p. 9:3, and §5, pp. 9:17–9:18, especially “Deterministic timed automata.”
