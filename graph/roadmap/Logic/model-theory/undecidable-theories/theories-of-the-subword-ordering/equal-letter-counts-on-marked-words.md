# Equal letter counts on binary words with a final marker

Let $A=\{c_1,\ldots,c_r\}$ be a finite alphabet with a fixed enumeration, and let $a,b\in A$ be distinct. In the subword ordering with constants there is an existential formula with a quantifier-free matrix whose free variables $u,v$ range over $A^*$ and which holds exactly when both words use only $a$ and $b$, both end in $b$, and both contain the same number of occurrences of $a$. Each quantified variable is restricted to $(c_1^*\cdots c_r^*)^\ell$ for a fixed nonnegative integer $\ell$ chosen for that variable. Here $c_i^*$ allows any number of copies of $c_i$, and the product of these blocks is repeated $\ell$ times.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)

## Proof depends on

- [Piecewise testable languages are quantifier-free definable](piecewise-testable-quantifier-free.md)
- [A unary word and its marked predecessor are definably related](unary-to-marked-predecessor.md)

## Sources

- Simon Halfon, Philippe Schnoebelen and Georg Zetzsche, "Decidability, complexity, and expressiveness of first-order logic over the subword ordering", LICS (2017), doi:10.1109/LICS.2017.8005141; arXiv:1701.07470v2, Section 3.1, proof of Theorem 3.3, item (3), p. 6.
