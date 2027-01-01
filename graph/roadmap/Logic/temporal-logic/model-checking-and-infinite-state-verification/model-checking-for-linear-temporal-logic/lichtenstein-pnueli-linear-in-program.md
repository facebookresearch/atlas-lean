# Lichtenstein–Pnueli LTL model checking linear in the program

Whether a finite-state program satisfies a linear temporal logic specification can be decided in time linear in the size of the program and exponential only in the length of the formula.

**Theorem (Lichtenstein and Pnueli, 1985).** Given a finite Kripke structure $\mathcal K$ with state set $S$, total transition relation $R$ and an initial state $s_0$, and a formula $\varphi$ of propositional linear temporal logic with $\mathbf X$ and $\mathbf U$, whether every infinite path of $\mathcal K$ from $s_0$ satisfies $\varphi$ can be decided in time $O\bigl((|S| + |R|) \cdot 2^{O(|\varphi|)}\bigr)$. Lichtenstein and Pnueli extend the procedure to computations of a concurrent program that are impartial, just or fair (compassionate) with respect to the program's processes; with the processes and their fairness requirements counted as part of the program input, the running time remains polynomial in the size of the program and exponential in $|\varphi|$.

## Expansion

The algorithm constructs the tableau graph of $\neg\varphi$, whose nodes are maximal consistent sets of subformulas of $\neg\varphi$ (closed under the expansion laws), and its product with $\mathcal K$, which has $|S| \cdot 2^{O(|\varphi|)}$ nodes. Some path of $\mathcal K$ violates $\varphi$ iff the product has a reachable nontrivial strongly connected component, one containing at least one edge (a singleton without a self-loop yields no infinite path), that fulfils every eventuality $\psi\, \mathbf U\, \chi$ occurring in it, i.e. contains a node with $\chi$ whenever it contains a node with $\psi\, \mathbf U\, \chi$. Strongly connected components are computed in time linear in the product. Under fairness, a component must in addition satisfy the fairness requirements; components failing a compassion requirement are refined by deleting the offending states and recomputing components, which keeps the procedure polynomial.

Key unstated prerequisites needed before this node is ready for formalization:

- Tableau graphs of linear temporal formulas and fulfilment of eventualities
- Linear-time strongly connected component decomposition
- Fairness requirements (impartiality, justice, compassion) and iterative component refinement

## Depends on

- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)

## Proof depends on

- [Vardi–Wolper translation with an exponential state bound](exists-buchi-card-le.md)

## Sources

- O. Lichtenstein and A. Pnueli, "Checking that finite state concurrent programs satisfy their linear specification", in *Proceedings of the 12th ACM Symposium on Principles of Programming Languages* (1985), 97–107, [doi:10.1145/318593.318622](https://doi.org/10.1145/318593.318622) (main theorem and its extension to fair computations).
