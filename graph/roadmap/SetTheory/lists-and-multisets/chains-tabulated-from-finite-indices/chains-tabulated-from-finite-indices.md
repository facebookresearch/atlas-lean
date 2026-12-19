# Chains tabulated from finite indices

Let $n$ be a natural number, $f$ a function from the natural indices $i<n$ to a type $A$, and $r$ a binary relation on $A$. Tabulate $f$ in index order to form the list $(f(0),\ldots,f(n-1))$, empty when $n=0$. This list is a chain for $r$, meaning that $r$ holds from each entry to the next, exactly when $r(f(i),f(i+1))$ holds for every natural number $i$ with $i+1<n$.

## Sources

- Mathlib, [`List.isChain_ofFn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/ChainOfFn.lean#L28 "List.isChain_ofFn").
