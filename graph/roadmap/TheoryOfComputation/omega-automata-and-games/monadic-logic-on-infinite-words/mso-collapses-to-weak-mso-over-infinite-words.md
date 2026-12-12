# Monadic second-order logic over infinite words collapses to weak monadic logic

Over infinite words, every formula $\varphi(X_1, \dots, X_n)$ of [monadic second-order logic](../logic-and-tree-automata/monadic-second-order-logic-over-words.md) is equivalent to a formula of
weak monadic second-order logic, in which set quantifiers range only over finite sets. More precisely, $\varphi$ is equivalent
over $(\{0, 1\}^n)^\omega$ to a finite disjunction of formulas
$\exists x \forall y (x < y \to \neg \varphi_i(X, y)) \wedge \forall x \exists y (x < y \wedge \psi_i(X, y))$ in which $\varphi_i$ and $\psi_i$
quantify only over positions and finite sets below $y$.

## Depends on

- [Monadic second-order logic over words](../logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

- [Büchi's theorem on monadic second-order logic over infinite words](buchi-s-theorem-on-infinite-words.md)
- [McNaughton's theorem](../rabin-and-streett-automata/mc-naughton-wanted.md)
- [Latest appearance records turn Muller conditions into parity conditions](../muller-rabin-and-streett-games/latest-appearance-record.md)
- [Parity-to-Rabin conversion preserves the language](../rabin-and-streett-automata/language-to-rabin.md)

## Expansion

This page becomes ready once:

- The direction from finite automata to formulas of the Büchi–Elgot–Trakhtenbrot theorem over finite words, which gives the formulas for the prefixes accepted by the finite automata built from the deterministic Rabin automaton (Thomas, Theorem 3.1 and Corollary 3.2), is linked (proof prerequisite; its page moves to a new address in a pending change)

## Sources

- W. Thomas, "Languages, automata, and logic", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997, doi:10.1007/978-3-642-59126-6_7; numbering of the preprint, Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996, <https://www.cs.cornell.edu/courses/cs6860/2010fa/Handouts/thomas.pdf>: the argument before Proposition 5.11, which applies "McNaughton's Theorem in the form which yields, given a Büchi automaton as described by the formula above, a deterministic Rabin automaton R"; "Proposition 5.11 Any MSO-formula φ(X1, …, Xn) is equivalent (over ω-words from ({0,1}^n)^ω) to a formula ⋁_{i=1}^m (∃x∀y(x < y → ¬φi(X1, …, Xn, y)) ∧ ∀x∃y(x < y ∧ ψi(X1, …, Xn, y))) where the φi and ψi are bounded in y."; and "Corollary 5.12 Any MSO-formula φ(X1, …, Xn) is equivalent (over ω-words) to a weak MSO-formula."
