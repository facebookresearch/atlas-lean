# Currying a multilinear map at its first argument

Let $n$ be a natural number and let $\sigma:R\to S$ be a homomorphism from a semiring to a commutative semiring. Let $f$ be a map from a tuple of $n+1$ input $R$-modules to an $S$-module, additive in each argument and taking scaling by $r\in R$ in any one argument to scaling by $\sigma(r)$ in the output. Left currying sends a first input $x$ to the map on the remaining $n$ inputs given by $u\mapsto f(x,u)$, where $(x,u)$ prepends $x$ to the tail tuple $u$. This assignment is itself additive and respects scaling through $\sigma$.

## Idea

No argument has been discarded or summed. Only the order in which one supplies the data has changed.

## Statements

- [One semilinear argument followed by a multilinear map](one-semilinear-argument-followed-by-a-multilinea.md) (`MultilinearMap.curryLeft`)
