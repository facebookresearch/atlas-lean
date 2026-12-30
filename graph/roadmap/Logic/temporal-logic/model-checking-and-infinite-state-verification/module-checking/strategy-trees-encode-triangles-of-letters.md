# Strategy trees of the row-reading pushdown system encode triangles of letters

Let $\Lambda$ be a finite nonempty set of letters and $\mathcal S_\Lambda$ the [open pushdown system that reads rows of letters from its stack](pushdown-system-reading-rows-from-its-stack.md).

Call a sequence $x = (x_i)_{i \ge 1}$ with $x_i = x_i[1] \cdots x_i[i] \in \Lambda^i$ a *triangle*, and let $\chi_\Lambda$ be the CTL formula

$$
\mathbf{AG}\Bigl(\mathsf t \to \bigl(\mathbf{EX}\, \mathsf t \wedge \bigvee_{\lambda \in \Lambda} \mathbf{EX}\, \lambda\bigr)\Bigr) \ \wedge\ \mathbf{AG} \bigwedge_{\lambda \ne \lambda'} \neg\bigl(\mathbf{EX}\, \lambda \wedge \mathbf{EX}\, \lambda'\bigr).
$$

For every [strategy tree](module-checking.md) $ST$ of the module $\mathcal M_{\mathcal S_\Lambda}$ that satisfies $\chi_\Lambda$ there is exactly one triangle $x$ such that, for every $i \ge 1$ and every node of $ST$ whose configuration is a trunk state with $i$ stack symbols, the paths of $ST$ that leave the trunk at this node pass through the letters

$$
x_i[i],\ x_i[i-1],\ \dots,\ x_i[1],
$$

where $x_i[k]$ is the state of the configuration in which exactly the first $k$ symbols pushed are on the stack, and end in a configuration with empty stack, whose letter is not restricted. Conversely every triangle arises from a strategy tree that satisfies $\chi_\Lambda$.

The environment cannot see which symbol is marked, so the letters are the same for all positions of the mark; this is what allows a formula to compare two rows at the marked position.

## Depends on

- [An open pushdown system that reads rows of letters from its stack](pushdown-system-reading-rows-from-its-stack.md)
- [Module checking](module-checking.md)
- [CTL formulas](../../computation-tree-logic/formula.md)

## Proof depends on

- [Characterization of $\mathsf{AX}$](../../computation-tree-logic/forall-next-iff.md), for the successors of a configuration, also at a configuration without successors.
- [$\mathrm{AG}$ holds iff every reachable state satisfies the formula](../../computation-tree-logic/forall-globally-iff-reachable.md)

## Expansion

A good expansion first gives a page for strategy trees of a module in which all states are environment states: they are determined by the set of the sequences of visible parts that occur in them. Then it reads the letters off a strategy tree, and builds a strategy tree from a triangle.

## Sources

- L. Bozzelli, *New results on pushdown module checking with imperfect information*, in GandALF 2011, Electronic Proceedings in Theoretical Computer Science 54 (2011), 162–177, <https://doi.org/10.4204/EPTCS.54.12>, Section 2, in the numbering of arXiv:1106.1239v1 (not read; unverified), for strategy trees of open pushdown systems.

The main result is derived here.
