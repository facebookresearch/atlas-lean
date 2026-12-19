# Currying a multilinear map at its first argument

Let $R$ be a semiring, $S$ a commutative semiring, and $\sigma:R\to S$ a semiring homomorphism. For a map semilinear in each of $n+1$ module arguments with respect to $\sigma$, left currying produces a $\sigma$-semilinear map from the first factor to the module of $n$-argument maps. Evaluating at $x$ and then a tail tuple gives the original value on their concatenation.

## Idea

No argument has been discarded or summed. Only the order in which one supplies the data has changed.

## Statements

- [One semilinear argument followed by a multilinear map](one-semilinear-argument-followed-by-a-multilinea.md) (`MultilinearMap.curryLeft`)
