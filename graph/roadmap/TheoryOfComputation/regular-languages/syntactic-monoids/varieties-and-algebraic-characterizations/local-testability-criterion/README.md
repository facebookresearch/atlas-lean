# Algebraic criterion for local testability

A language $L$ of nonempty words over a finite alphabet is locally testable exactly when its syntactic semigroup $S$ is finite and each local monoid $eSe$, for $e^2=e$, is idempotent and commutative.

## Idea

A scanner checks which short blocks occur and what appears at the ends of a word. The theorem translates these observations into a multiplication-table test: choose an idempotent $e$ and look only at products sandwiched between two copies of $e$. Inside that monoid, repeating an element changes nothing and the order of two elements does not matter.

## Statements

- [Syntactic semigroup criterion for local testability](syntactic-criterion.md)
- [The semidirect product variety $\mathbf{J}_1 * \mathbf{LI}$](semilattices-over-locally-trivial-semigroups.md)
- [The semigroup variety of locally testable languages](variety-of-locally-testable-languages.md)
- [Local monoids in the variety $\mathbf{J}_1 * \mathbf{LI}$](local-monoids-of-the-product-variety.md)
- [Computing the syntactic semigroup from the minimal automaton](compute-the-syntactic-semigroup.md)
- [Deciding local testability of a regular language](deciding-local-testability.md)

## Sources

- J.-É. Pin, “Syntactic semigroups,” *Handbook of Formal Languages*, vol. 1 (Springer, 1997), [author’s copy](https://www.irif.fr/~jep/PDF/HandBook.pdf), §§5.3–5.4, pp. 23–25 and 28 of the author’s copy.
