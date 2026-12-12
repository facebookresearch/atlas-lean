# First-order logic on process executions

A population $\mathbb{P}$ and a $\mathbb{P}$-execution $w=(a_1,p_1)(a_2,p_2)\cdots$ together determine a first-order structure whose universe is the **disjoint union** of the processes in $\mathbb{P}$ and the positions of $w$. The three unary type predicates select the system-only, environment-only and shared processes, respectively. For each action $a$, the unary predicate $a(x)$ holds exactly at positions labelled $a$. Equality is identity in this universe.

The equivalence classes of $\sim$ are the sets consisting of one process $p$ together with all positions $i$ for which $p_i=p$. In particular, an idle process forms a singleton class. The relations $<$ and $+1$ hold only between positions: they are their strict order and the relation from a position to its immediate successor.

For $R\subseteq\{\sim,<,+1\}$, the formulas of $\mathrm{FO}_A[R]$ use the type and action predicates, equality and the relations in $R$, with the usual Boolean connectives and first-order quantifiers over the entire universe. A sentence has no free variables. The fragment $\mathrm{FO}^2_A[R]$ permits at most two variable names, which may be reused under quantifiers.

## Depends on

- [Executions with system, environment and shared processes](process-executions.md)

## Proof depends on

None.

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §2, “Logic”. For the position-only word vocabulary, see [first-order logic of order over infinite words](../../../../Logic/temporal-logic/temporal-specification/first-order-logic-of-order-over-infinite-words.md).
