# Strict letter-count comparison via a unary subword

Let $A$ be a finite alphabet and $a\in A$. For $u,v\in A^*$, write $|u|_a$ and $|v|_a$ for their numbers of occurrences of $a$. In the subword ordering with constants, the predicate $|u|_a<|v|_a$ is defined by $\exists t\in a^*\; (t\sqsubseteq v\land \neg(t\sqsubseteq u))$, where $a^*$ is the set of words consisting only of copies of $a$, including the empty word. The restriction $t\in a^*$ can be expressed without quantifiers; neither free variable is restricted.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)

## Proof depends on

- [Piecewise testable languages are quantifier-free definable](piecewise-testable-quantifier-free.md)

## Sources

- Simon Halfon, Philippe Schnoebelen and Georg Zetzsche, "Decidability, complexity, and expressiveness of first-order logic over the subword ordering", LICS (2017), doi:10.1109/LICS.2017.8005141; arXiv:1701.07470v2, Section 3.1, proof of Theorem 3.3, item (1), p. 6.
