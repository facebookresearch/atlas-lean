# CTL model checking in linear time

Let $M = (S, R, P)$ be a finite Kripke structure whose transition relation $R$ is total (every state has a successor) and $f$ a CTL formula. There is an algorithm that determines, for every state $s$, whether $f$ is true in $s$, in time $O(\mathrm{length}(f) \cdot (|S| + |R|))$, where $\mathrm{length}(f)$ counts the operators and operands of $f$ and the structure is given by successor lists with constant-time tests for whether a formula atom labels a state. The bound counts unit-cost operations on these explicit lists and labels.

## Depends on

- [CTL formulas](../../computation-tree-logic/formula.md)
- [Satisfaction of CTL formulas](../../computation-tree-logic/satisfies.md)
- [Serial transition systems](../../computation-tree-logic/serial.md)

## Proof depends on

None.

## Expansion

For a backward search with only successor lists supplied, initialise one empty predecessor list per state. Scan each successor entry $uRv$ once and prepend $u$ to the list for $v$. This takes one list initialisation per state and one insertion per edge, hence $O(|S|+|R|)$ unit-cost operations. This representation step is needed only once.

The algorithm labels the states with the subformulas of $f$ they satisfy, shortest first: atoms, $\top$, Boolean connectives and the next-time operators are immediate; $\mathbf{E}[g\, \mathbf{U}\, h]$ is labelled by a backward search along the converse of $R$ from the states labelled $h$ through states labelled $g$; $\mathbf{A}[g\, \mathbf{U}\, h]$ is labelled by a depth-first search that labels a state when $h$ holds there, or when $g$ holds there and every successor is labelled; and, $R$ being total, $\mathbf{EG}\, g$ is $\neg\mathbf{A}[\top\, \mathbf{U}\, \neg g]$. Each subformula takes time $O(|S| + |R|)$.

## Related algorithm

[Finite-state CTL model checking by structural recursion](../model-checking-for-computation-tree-logic/sat.md) also computes satisfying states, by fixed-point iteration. The linear bound above is for the graph searches, not for that iteration.

## Sources

- E. M. Clarke, E. A. Emerson and A. P. Sistla, "Automatic verification of finite-state concurrent systems using temporal logic specifications", *ACM Transactions on Programming Languages and Systems* 8(2):244–263, 1986, Section 2 (structures with a total transition relation; $\mathbf{EG}\, f = \neg\mathbf{AF}\,\neg f$ with $\mathbf{AF}\, f = \mathbf{A}[\mathit{True}\, \mathbf{U}\, f]$) and Section 3 (the labelling algorithm, its cost analysis, and Theorem 3.1).
