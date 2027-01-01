# Binary interval counting fold

Let $a$ be a finite integer array with length $|a|$ and indices starting at $0$. For integers $s$, $t$, and $k$, define the Boolean formula $C(a,s,t,k)$ to be the assertion that the fold over $a$ with initial vector $(s,0)$ and the following two branches returns the vector $(t,k)$:

- If $\mathbf{i}<t$ and $\mathbf{e}=0$, leave the counter unchanged.
- If $\mathbf{i}<t$ and $\mathbf{e}=1$, increment the counter by $1$.

Here $\mathbf{i}$ is the current index and $\mathbf{e}$ is its cell value. The two guards are mutually exclusive. As in array folds logic, the index advances by one on each successful branch, and the implicit break terminates the fold without advancing the index if neither guard holds. The counter never decreases. This definition is a single quantifier-free vector equality; its interpretation as an interval count uses the bounds $0\le s\le t\le |a|$.

## Depends on

- [Array folds logic](array-folds-logic-formulas.md)

## Sources

- Przemysław Daca, Thomas A. Henzinger, and Andrey Kupriyanov, *Array Folds Logic*, CAV 2016, [arXiv:1603.06850v3](https://arxiv.org/html/1603.06850v3), §2.1, Table 1 and the implicit break rule; §2.2, fold semantics; and §4.1, the two counting folds in the proof of Theorem 4.2. The formula above specializes their fold syntax to an interval with a specified final index.
