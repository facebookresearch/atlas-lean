# First-order LTL over action traces

$\mathrm{LTL}^{\mathrm{FO}}$ is a first-order temporal logic for runtime monitoring. It keeps the next and until operators of [linear temporal logic](../linear-temporal-logic/formula.md), adds first-order atoms, and lets quantifiers range only over the arguments of the actions observed at the current position of a trace.

**Definition (Bauer, Küster and Vegliach).** A *sorted signature* $\Gamma = (S, F, R)$ consists of a finite nonempty set $S$ of sorts, a finite set $F$ of function symbols, whose $0$-ary members are the constants, and a finite set $R = U \cup I$ of predicate symbols disjoint from $F$, where the *uninterpreted operators* in $U$ and the *interpreted operators* in $I$ form disjoint sets. Each symbol has an arity over $S$: a list of argument sorts and, for a function symbol, a result sort. There is an infinite supply of variables, each of some sort, none of them a symbol of $\Gamma$. Terms are built from variables and function symbols respecting sorts, and the formulas of $\mathrm{LTL}^{\mathrm{FO}}_\Gamma$ are the well-sorted expressions

$$
\varphi ::= p(t_1, \ldots, t_n) \mid r(t_1, \ldots, t_n) \mid \neg\varphi \mid \varphi \wedge \varphi \mid \mathsf X\varphi \mid \varphi\,\mathsf U\,\varphi \mid \forall(x_1, \ldots, x_n) : p.\,\varphi,
$$

where $p \in U$, $r \in I$, each $t_j$ is a term of the $j$-th argument sort of the symbol applied to it, and in $\forall(x_1, \ldots, x_n) : p.\,\varphi$ the variables $x_1, \ldots, x_n$ take the argument sorts of $p$ and are bound in $\varphi$. A *sentence* is a formula without free variables, and $\exists(x_1, \ldots, x_n) : p.\,\varphi$ abbreviates $\neg\forall(x_1, \ldots, x_n) : p.\,\neg\varphi$.

A *$\Gamma$-structure* $\mathcal A$ assigns to each sort a nonempty set that is finite or countable, to each constant an element of the set of its sort, to each other function symbol a function from the product of the sets of its argument sorts to the set of its result sort, and to each interpreted operator a relation on the product of the sets of its argument sorts; these functions and relations are computable. An *action* is a pair $(p, \mathbf d)$ of an uninterpreted operator $p$ and a tuple $\mathbf d$ of elements of the sets of its argument sorts, an *event* is a finite set of actions, and a *trace* $w = w_0 w_1 \cdots$ is a nonempty sequence of events, finite or infinite, whose length is written $|w|$.

A *first-order temporal structure* $(\bar{\mathcal A}, w)$ is a trace $w$ together with a sequence $\bar{\mathcal A} = \mathcal A_0 \mathcal A_1 \cdots$ of $\Gamma$-structures, one for each position of $w$, that all assign the same sets to the sorts and the same functions to the function symbols; the interpretations of the interpreted operators may change from one position to the next. At position $i$ an uninterpreted operator $p$ holds of exactly the tuples $\mathbf d$ with $(p, \mathbf d) \in w_i$. Formulas are evaluated at the positions of $w$, the natural numbers $i \lt |w|$. Given a valuation $v$ of variables, terms are evaluated at position $i$ in $\mathcal A_i$, and:

- $p(t_1, \ldots, t_n)$ holds at $i$ if $(p, \mathbf e) \in w_i$ for the tuple $\mathbf e$ of values of $t_1, \ldots, t_n$, and $r(t_1, \ldots, t_n)$ holds at $i$ if these values are in the interpretation of $r$ in $\mathcal A_i$;
- $\neg\varphi$ and $\varphi \wedge \psi$ are read classically;
- $\mathsf X\varphi$ holds at $i$ if $i + 1 \lt |w|$ and $\varphi$ holds at $i + 1$;
- $\varphi\,\mathsf U\,\psi$ holds at $i$ if $\psi$ holds at some position $k \ge i$ of $w$ and $\varphi$ holds at every $j$ with $i \le j \lt k$;
- $\forall(x_1, \ldots, x_n) : p.\,\varphi$ holds at $i$ under $v$ if, for every action $(p, (d_1, \ldots, d_n)) \in w_i$, $\varphi$ holds at $i$ under $v \cup \{x_1 \mapsto d_1, \ldots, x_n \mapsto d_n\}$.

The structure *satisfies* a sentence $\psi$, written $(\bar{\mathcal A}, w) \models \psi$, if $\psi$ holds at position $0$ under the empty valuation, and $\psi$ is *satisfiable* if some first-order temporal structure satisfies it.

On a finite trace the source's clauses for $\mathsf X$ and $\mathsf U$ (Section 3, p. 6) do not determine what holds at the end of the trace; evaluating formulas only at the positions of $w$, with the clauses above, is this page's choice.

## Depends on

- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*, in *Runtime Verification*, Lecture Notes in Computer Science, Springer, 2013, pp. 59–75, doi:[10.1007/978-3-642-40787-1_4](https://doi.org/10.1007/978-3-642-40787-1_4); read as arXiv:1303.3645v1, <https://arxiv.org/abs/1303.3645v1>, whose numbering is used: Section 3, pp. 5–7 (sorted signatures, first-order structures, actions, events and traces, first-order temporal structures, and the syntax and semantics of $\mathrm{LTL}^{\mathrm{FO}}$) and Definition 1 in Section 2, p. 2 (the nonempty traces of the propositional semantics).
