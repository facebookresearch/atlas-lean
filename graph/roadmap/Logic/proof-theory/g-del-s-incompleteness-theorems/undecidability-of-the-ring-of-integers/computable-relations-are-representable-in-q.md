# Computable relations are representable in Q

Let $\mathbf Q$ be [Robinson's arithmetic with a defined order symbol](q-with-order.md) in $\mathcal L_A=\{0,{}',+,\times,<\}$, and write $\overline n$ for the numeral for $n\in\mathbb N$. Let $k\ge 1$ be an integer. A relation $R\subseteq\mathbb N^k$ is computable if its characteristic function $\chi_R:\mathbb N^k\to\mathbb N$, equal to $1$ on $R$ and $0$ off $R$, is total recursive.

**Theorem.** Every such computable relation $R$ is [representable](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/predicate-represented-in-a-theory.md) in $\mathbf Q$. There exists an $\mathcal L_A$-formula $\varphi$ with free variables among the distinct variables $x_1,\ldots,x_k$ such that for every tuple $\vec n=(n_1,\ldots,n_k)\in\mathbb N^k$,

$$
\begin{aligned}
\vec n\in R &\ \Longrightarrow\ \mathbf Q\vdash\varphi(\overline{n_1},\ldots,\overline{n_k}), \\
\vec n\notin R &\ \Longrightarrow\ \mathbf Q\vdash\neg\varphi(\overline{n_1},\ldots,\overline{n_k}).
\end{aligned}
$$

Here $\vdash$ denotes [provability](../../../first-order-logic/first-order-natural-deduction/provable.md), and each $\overline{n_i}$ replaces the free occurrences of $x_i$.

## Depends on

- [Robinson's arithmetic Q with a defined order symbol](q-with-order.md)
- [Predicate represented in a theory](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/predicate-represented-in-a-theory.md)
- [Provability from a set of formulas](../../../first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

- [Q proves the inequality of distinct numerals](q-distinguishes-numerals.md)
- [Computable functions are representable in Q](computable-functions-are-representable-in-q.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [A decidable predicate is represented when its characteristic function is](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/predicate-represented-through-its-characteristic-function.md)

## Sources

- The Open Logic Project, *The Open Logic Text*, release `17052d6` (2026), CC BY 4.0: [definition `defn:representing-relations` and theorem `thm:representing-rels`](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/representing-relations.tex#L15-L56), lines 15–27 and 38–56 (the direction from computability to representability); [computability convention](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/comp-representable.tex#L16-L22), lines 16–22; [general recursive and total recursive functions](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/computability/recursive-functions/general-recursive-functions.tex#L29-L39), lines 29–39.
