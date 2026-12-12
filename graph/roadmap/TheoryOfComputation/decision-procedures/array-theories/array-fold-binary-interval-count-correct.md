# Correctness of the binary interval counting fold

**Lemma.** Let $a$ be a finite integer array, and let $s$, $t$, and $k$ be integers with $0\le s\le t\le |a|$. Then $C(a,s,t,k)$ holds if and only if every cell $a[i]$ with $s\le i<t$ belongs to $\{0,1\}$ and exactly $k$ such indices have $a[i]=1$. In particular, if $s=t$, the formula holds exactly when $k=0$, even when $s=t=|a|$.

## Depends on

- [Binary interval counting fold](array-fold-binary-interval-count.md)

## Proof depends on

- [Array folds logic](array-folds-logic-formulas.md)

## Proof

At every index from $s$ up to but not including $t$, the bounds permit the fold to inspect the cell. A binary cell advances the index and adds its value to the counter; the first nonbinary cell would stop the fold at an index strictly less than $t$. Consequently, reaching $t$ is equivalent to every cell in the interval being binary. When the fold reaches $t$, it stops there: either $t=|a|$, or the guard $\mathbf{i}<t$ is false. The counter is then the number of ones inspected. If $s=t$, no cell is inspected and the initial vector $(t,0)$ is returned.

## Sources

- Przemysław Daca, Thomas A. Henzinger, and Andrey Kupriyanov, *Array Folds Logic*, CAV 2016, [arXiv:1603.06850v3](https://arxiv.org/html/1603.06850v3), §2.1, the implicit break rule, and §2.2, semantic clauses 3–5 for stopping, updating the vector, and advancing the index. The lemma applies those rules to the interval fold.
