# Syntactic semigroup criterion for local testability

Let $A$ be a finite alphabet, let $L\subseteq A^+$, and write $S=S(L)$ for its syntactic semigroup of nonempty words. The following conditions are equivalent:

1. $L$ is locally testable, with complements taken relative to $A^+$.
2. $S$ is finite and, at every idempotent $e\in S$, all elements of $eSe$ are idempotent and commute with one another.
3. $S$ is finite and, for all $x,y,z\in S$, the following identities hold, where $x^\omega$ is the unique idempotent positive power of $x$:

    $$
    \begin{aligned}
    x^\omega y x^\omega z x^\omega &= x^\omega z x^\omega y x^\omega,\\
    x^\omega y x^\omega y x^\omega &= x^\omega y x^\omega.
    \end{aligned}
    $$

## Depends on

- [Local testability](../is-locally-testable.md)
- [Syntactic semigroup of a language of nonempty words](../syntactic-semigroup-of-a-language.md)
- [Local monoid at an idempotent](../local-monoid-at-an-idempotent.md)
- [The unique idempotent power in a finite semigroup](../unique-idempotent-power.md)

## Proof depends on

- [The semigroup variety of locally testable languages](variety-of-locally-testable-languages.md)
- [Local monoids in the variety $\mathbf{J}_1 * \mathbf{LI}$](local-monoids-of-the-product-variety.md)

## Sources

- J.-É. Pin, “Syntactic semigroups,” *Handbook of Formal Languages*, vol. 1 (Springer, 1997), [author’s copy](https://www.irif.fr/~jep/PDF/HandBook.pdf), §5.3, Theorem 5.19 and the attribution immediately before it, p. 25 of the author’s copy; §6.3, p. 35 (proof sketch).
- J. A. Brzozowski and I. Simon, [“Characterizations of locally testable events”](https://doi.org/10.1016/S0012-365X%2873%2980005-6), *Discrete Mathematics* 4 (1973), 243–271.
- R. McNaughton, [“Algebraic decision procedures for local testability”](https://doi.org/10.1007/BF01761708), *Mathematical Systems Theory* 8 (1974), 60–76.
