# Satisfies At update

Let $L$ be a first-order language, $C$ a type of cells and $M$ an $L$-structure. Let $\sigma$ be a computation, which assigns to every cell $y \in C$ at every time $j \in \mathbb{N}$ a term $\sigma_j(y)$ of $L$ with variables in $C$, and let $v_0 : C \to M$ give each cell its initial value. For every time $i \in \mathbb{N}$, cell $x \in C$ and term $t$ of $L$ with variables in $C$, the update atom $x \leftarrow t$ (assign the term $t$ to the cell $x$) holds at time $i$ of $\sigma$, interpreted in $M$ with initial values $v_0$, if and only if $\sigma_i(x) = t$, that is, the term that $\sigma$ assigns to $x$ at time $i$ is the term $t$ itself. The equality is syntactic equality of terms, not equality of their values in $M$.

## Remarks

The condition $\sigma_i(x) = t$ mentions neither $M$ nor $v_0$, so whether an update atom holds does not depend on the interpretation or on the initial values. The term $\sigma_i(x)$ is the right-hand side that $\sigma$ assigns to $x$ at time $i$, compared as written. Finkbeiner, Heim and Passing fix a finite set of cells (§3.1, pp. 4–5); the statement here permits any cell type $C$.

Two separate declarations describe values rather than syntax. [`satisfiesAt_check`](satisfies-at-check.md) evaluates a predicate's arguments at the current cell values. By [`cellValue_succ`](cell-value-succ.md), the assignment at time $i$ is first used to compute the values at time $i+1$. A self-update $x\leftarrow x$ need not change the value of $x$.

## Sources

- B. Finkbeiner, P. Heim and N. Passing, *Temporal Stream Logic modulo Theories*, [arXiv:2104.14988v2](https://arxiv.org/abs/2104.14988v2), §3.1, pp. 4–5, the finite set of cells and the update-atom clause: the term selected by the computation is compared syntactically.
