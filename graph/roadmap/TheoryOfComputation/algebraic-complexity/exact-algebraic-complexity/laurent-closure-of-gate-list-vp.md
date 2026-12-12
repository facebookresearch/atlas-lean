# Laurent-series closure of gate-list VP

Let $F$ be a field. A family $f$ of polynomials over $F$, with variable sets $V_n$ and polynomials $f_n \in F[x_v : v \in V_n]$, is in the class $\overline{\mathrm{VP}}(F)$ if there is $a \in \mathbb{N}$ such that for every $n \in \mathbb{N}$

- the set $V_n$ has at most $n^a + a$ elements,
- the total degree of $f_n$ is at most $n^a + a$, and
- $f_n$ is approximated by a Laurent-series approximating circuit with at most $n^a + a$ gates.

These are the conditions of the gate-list class $\mathrm{VP}(F)$ with the exact circuit replaced by an approximating one. Here $0^0 = 1$, and the zero polynomial has total degree $0$.

## Depends on

- [Polynomial family with finitely many variables](polynomial-family.md)
- [Laurent-series approximating circuit](laurent-series-approximating-circuit.md)

## Proof depends on

None.

## Sources

- Anthropic, `vp-vnp/Statement.lean` in the formal-math repository at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, lines 80–83 (`Statement.VPBar`, with its docstring), <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean#L80-L83>.
