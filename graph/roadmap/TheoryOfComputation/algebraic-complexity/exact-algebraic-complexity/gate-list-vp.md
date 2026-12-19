# Gate-list class VP

Let $R$ be a commutative semiring, for instance a field. A family $f$ of polynomials over $R$, with variable sets $V_n$ and polynomials $f_n \in R[x_v : v \in V_n]$, is in the class $\mathrm{VP}(R)$ if there is $a \in \mathbb{N}$ such that for every $n \in \mathbb{N}$

- the set $V_n$ has at most $n^a + a$ elements,
- the total degree of $f_n$ is at most $n^a + a$, and
- $f_n$ has a gate-list circuit with at most $n^a + a$ gates.

One natural number $a$ gives all three bounds at every $n$. Here $0^0 = 1$, and the zero polynomial has total degree $0$.

## Depends on

- [Polynomial family with finitely many variables](polynomial-family.md)
- [Gate-list circuit](gate-list-circuit.md)

## Proof depends on

None.

## Related formulations

The [overview of Valiant's classes](../valiant-s-vp-versus-vnp-conjecture.md) defines $\mathsf{VP}_F$ instead by multiplicatively disjoint arithmetic circuits of polynomial size, with no separate bound on the number of variables or the degree.

## Sources

- Anthropic, `vp-vnp/Statement.lean` in the formal-math repository at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, lines 75–78 (`Statement.VP`), <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean#L75-L78>.
