# Monadic second-order logic over infinite words collapses to weak monadic logic

Write $\bar X = (X_1, \dots, X_n)$ for a tuple of set variables, and encode a tuple of sets of positions as an infinite word over $\{0, 1\}^n$ whose letter at position $p$ has $j$-th bit $1$ exactly when $p \in X_j$. Over infinite words, every formula $\varphi(\bar X)$ of [monadic second-order logic](../logic-and-tree-automata/monadic-second-order-logic-over-words.md) is equivalent to a formula of weak monadic second-order logic, in which set quantifiers range only over finite sets. More precisely, $\varphi$ is equivalent over $(\{0, 1\}^n)^\omega$ to a finite disjunction

$$
\bigvee_{i=1}^{m} \bigl( \exists x \forall y \, (x < y \to \neg \alpha_i(\bar X, y)) \wedge \forall x \exists y \, (x < y \wedge \beta_i(\bar X, y)) \bigr)
$$

in which the formulas $\alpha_i$ and $\beta_i$ are bounded in $y$: they quantify only over positions $z < y$ and over subsets of $\{0, \dots, y - 1\}$.

## Depends on

- [Monadic second-order logic over words](../logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

- [Büchi's theorem on monadic second-order logic over infinite words](buchi-s-theorem-on-infinite-words.md)
- [McNaughton's theorem](../rabin-and-streett-automata/mc-naughton-wanted.md)
- [Latest appearance records turn Muller conditions into parity conditions](../muller-rabin-and-streett-games/latest-appearance-record.md)
- [Parity-to-Rabin conversion preserves the language](../rabin-and-streett-automata/language-to-rabin.md)
- [MSO-definable languages are regular](mso-definable-languages-are-regular.md), the Büchi–Elgot–Trakhtenbrot theorem

## Sources

- W. Thomas, "Languages, automata, and logic", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997, doi:10.1007/978-3-642-59126-6_7; numbering of the preprint, Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996, <https://www.cs.cornell.edu/courses/cs6860/2010fa/Handouts/thomas.pdf>: the argument before Proposition 5.11, which applies McNaughton's theorem in its deterministic Rabin form, relativizes each quantifier of the formulas for the finite automata of the Rabin pairs to the positions before $y$ and uses the direction from automata to formulas of Theorem 3.1; Proposition 5.11; and Corollary 5.12.
