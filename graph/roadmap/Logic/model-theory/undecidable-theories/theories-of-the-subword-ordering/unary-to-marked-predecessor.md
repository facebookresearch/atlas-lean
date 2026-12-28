# A unary word and its marked predecessor are definably related

Let $A=\{c_1,\ldots,c_r\}$ be a finite alphabet with a fixed enumeration, and let $a,b\in A$ be distinct. In the subword ordering with constants, the pairs $(a^n,a^{n-1}b)$ for integers $n\ge 1$ are definable by an existential formula with a quantifier-free matrix in which all variables, free and quantified, are alternation bounded. Here $a^j$ is the word of $j$ copies of $a$, with $a^0$ the empty word, and juxtaposition denotes concatenation. An alternation bound restricts a variable to $(c_1^*\cdots c_r^*)^\ell$ for some fixed nonnegative integer $\ell$ chosen for that variable: each $c_i^*$ allows any number of copies of $c_i$, and the product of these blocks is repeated $\ell$ times. On a free variable the restriction is imposed as a conjunct.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)

## Proof depends on

- [Piecewise testable languages are quantifier-free definable](piecewise-testable-quantifier-free.md)
- [Strict letter-count comparison via a unary subword](strict-letter-count-comparison.md)

## Sources

- Simon Halfon, Philippe Schnoebelen and Georg Zetzsche, "Decidability, complexity, and expressiveness of first-order logic over the subword ordering", LICS (2017), doi:10.1109/LICS.2017.8005141; arXiv:1701.07470v2, Section 3.1, proof of Theorem 3.3, item (2), p. 6.
