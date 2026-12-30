# A formula representing a relation in Q defines it in the standard model

Let $\mathbf Q$ be [Robinson's arithmetic with a defined order symbol](q-with-order.md) in $\mathcal L_A=\{0,{}',+,\times,<\}$. Let $\mathfrak N$ be the structure on $\mathbb N$ interpreting these symbols as zero, successor, addition, multiplication and the usual strict order. Write $\overline n$ for the numeral for $n\in\mathbb N$.

Let $k\in\mathbb N$, let $R\subseteq\mathbb N^k$, and let $\varphi$ be an $\mathcal L_A$-formula with free variables among the distinct variables $x_1,\ldots,x_k$. For $\vec n=(n_1,\ldots,n_k)\in\mathbb N^k$, write $\varphi_{\vec n}$ for the sentence obtained by substituting $\overline{n_i}$ for each free $x_i$.

**Lemma.** Suppose $\varphi$ [represents](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/predicate-represented-in-a-theory.md) $R$ in $\mathbf Q$: for every $\vec n\in\mathbb N^k$, the theory [proves](../../../first-order-logic/first-order-natural-deduction/provable.md) $\varphi_{\vec n}$ if $\vec n\in R$ and proves $\neg\varphi_{\vec n}$ if $\vec n\notin R$.

The same formula $\varphi$ defines $R$ in $\mathfrak N$: for every $\vec n\in\mathbb N^k$,

$$
\vec n\in R \quad\Longleftrightarrow\quad \mathfrak N\models\varphi_{\vec n}.
$$

For $k=0$ the only tuple is the empty tuple and $\varphi_{\vec n}$ is $\varphi$ itself, a sentence.

## Depends on

- [Robinson's arithmetic Q with a defined order symbol](q-with-order.md)
- [Predicate represented in a theory](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/predicate-represented-in-a-theory.md)
- [Provability from a set of formulas](../../../first-order-logic/first-order-natural-deduction/provable.md)

## Proof depends on

- [The standard model satisfies Q with the usual order](nat-models-q-with-order.md)
- [Soundness for theories](../../../first-order-logic/first-order-natural-deduction/models.md)

## Sources

- The Open Logic Project, *The Open Logic Text*, release `17052d6` (2026), CC BY 4.0: [representation of relations](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/introduction/definitions.tex#L280-L289), lines 280–289; [definability and the proof of the first lemma in the section on undefinability of truth](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/incompleteness-provability/tarski-thm.tex#L13-L44), lines 13–28 and 37–44; [the standard model satisfies Q](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/incompleteness/representability-in-q/representable-comp.tex#L40-L47), lines 40–47.
