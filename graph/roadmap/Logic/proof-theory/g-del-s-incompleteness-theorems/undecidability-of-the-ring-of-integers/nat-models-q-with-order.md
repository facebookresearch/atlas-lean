# The standard model satisfies Q with the usual order

Let $\mathfrak N$ be the structure for $\mathcal L_A=\{0,{}',+,\times,<\}$ on $\mathbb N=\{0,1,2,\ldots\}$ with zero, successor $n\mapsto n+1$, addition, multiplication and strict order interpreted as usual.

**Lemma.** $\mathfrak N\models\mathbf Q$: all eight axioms of [Robinson's arithmetic Q with a defined order symbol](q-with-order.md) hold in $\mathfrak N$. In particular, the order clause $Q_8$ says that for all $m,n\in\mathbb N$,

$$
m<n \quad\Longleftrightarrow\quad \exists r\in\mathbb N\;((r+1)+m=n).
$$

## Depends on

- [Robinson's arithmetic Q with a defined order symbol](q-with-order.md)

## Proof depends on

- [The natural numbers are a model of Q](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/nat-models-q.md)

## Sources

- The Open Logic Project, *The Open Logic Text*, release `17052d6` (2026), CC BY 4.0: [standard model and axioms](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/introduction/definitions.tex#L45-L121), lines 45–57 and 103–121; [proof of `lem:rep-q`](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/representable-comp.tex#L40-L47), lines 40–47, which explicitly uses $\mathfrak N\models\mathbf Q$.
