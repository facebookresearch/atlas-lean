# Gate-list circuit

Let $R$ be a commutative semiring, for instance a field, and let $V$ be a set of variables. For $s \in \mathbb{N}$, a polynomial $f \in R[x_v : v \in V]$ *has a gate-list circuit with at most $s$ gates* if there are polynomials $\ell_0, \dots, \ell_{s-1} \in R[x_v : v \in V]$ such that

- for every $k < s$, the polynomial $\ell_k$ is a variable $x_v$ with $v \in V$, a constant $c \in R$, or one of $\ell_i + \ell_j$ and $\ell_i \ell_j$ for some $i, j < k$, where $i = j$ is allowed; and
- $\ell_k = f$ for some $k < s$.

Variables and constants count as gates, and a gate may feed any number of later gates. There is no subtraction gate. For $s = 0$ the list is empty, so no polynomial has a gate-list circuit with at most $0$ gates. The values $\ell_k$ are formal polynomials: $\ell_k = f$ means equality of coefficients, not equality of the functions the two polynomials define on $R$.

## Depends on

None.

## Proof depends on

None.

## Related formulations

Unlike gate-list circuits, the repository's [arithmetic circuits](../arithmetic-circuits/arithmetic-circuit.md) have subtraction gates and treat inputs and constants as free operands rather than as gates; their values are given by [circuit evaluation](../arithmetic-circuits/evaluate-3.md).

## Sources

- Anthropic, `vp-vnp/Statement.lean` in the formal-math repository at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, lines 20–27 (`Statement.Computes`, with its docstring), <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean#L20-L27>.
