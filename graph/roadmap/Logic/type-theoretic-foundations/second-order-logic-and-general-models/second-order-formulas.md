# Formulas of second-order logic

Fix a vocabulary $L$, a set of relation, function and constant symbols, each relation and function symbol with a positive arity, as in first-order logic. Second-order logic over $L$ has three kinds of variables: individual variables $x, y, z, \ldots$; relation variables $X, Y, Z, \ldots$, each with a positive arity (unary relation variables are property variables); and function variables $F, G, H, \ldots$, each with a positive arity.

- **Terms.** Constant symbols and individual variables are terms; if $t_1, \ldots, t_n$ are terms, $U$ is an $n$-ary function symbol and $F$ an $n$-ary function variable, then $U(t_1, \ldots, t_n)$ and $F(t_1, \ldots, t_n)$ are terms. Terms denote individuals; a relation variable alone is not a term.
- **Atomic formulas.** If $t, t'$ are terms then $t = t'$ is an atomic formula; if $R$ is an $n$-ary relation symbol, $X$ an $n$-ary relation variable and $t_1, \ldots, t_n$ terms, then $R(t_1, \ldots, t_n)$ and $X(t_1, \ldots, t_n)$ are atomic formulas.
- **Formulas.** Atomic formulas are formulas; if $\varphi$ and $\psi$ are formulas then so are $\neg\varphi$, $\varphi \land \psi$, $\varphi \lor \psi$, $\varphi \to \psi$ and $\varphi \leftrightarrow \psi$; and if $\varphi$ is a formula, $x$ an individual variable, $X$ a relation variable and $F$ a function variable, then $\exists x\,\varphi$, $\forall x\,\varphi$, $\exists X\,\varphi$, $\forall X\,\varphi$, $\exists F\,\varphi$ and $\forall F\,\varphi$ are formulas.

Free and bound occurrences of variables are defined as usual, and a formula without free variables is a sentence. *Monadic* second-order logic is the fragment with no function variables in which every relation variable is unary.

## Remarks

The first-order language this extends, with its terms, formulas and substitution, is on main under [First-order syntax](../../first-order-logic/first-order-syntax/README.md).

## Sources

- J. Väänänen, *Second-order and Higher-order Logic*, Stanford Encyclopedia of Philosophy, substantive revision 31 August 2024, <https://plato.stanford.edu/entries/logic-higher-order/>, §2 "The Syntax of Second-Order Logic": the vocabulary, the three kinds of variables with their arities, terms, atomic formulas, Definition 1 (formulas), free and bound variables and sentences, and the monadic fragment.
