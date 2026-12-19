# Chains tabulated from finite indices

Let $n$ be a natural number, $f$ a function from the natural indices $i<n$ to a type $A$, and $r$ a binary relation on $A$. Tabulate $f$ in index order to form the list $(f(0),\ldots,f(n-1))$, empty when $n=0$. This list is a chain for $r$, meaning that $r$ holds from each entry to the next, exactly when $r(f(i),f(i+1))$ holds for every natural number $i$ with $i+1<n$.

## Idea

For zero or one index there are no adjacent pairs to test.

## Statements

- [Chains tabulated from finite indices (`List.isChain_ofFn`)](chains-tabulated-from-finite-indices.md).
