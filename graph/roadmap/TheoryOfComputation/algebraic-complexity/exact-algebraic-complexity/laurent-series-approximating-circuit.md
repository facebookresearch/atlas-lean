# Laurent-series approximating circuit

Let $F$ be a field, let $F((\varepsilon))$ be the field of formal Laurent series in $\varepsilon$ over $F$, and let $V$ be a set of variables. For $s \in \mathbb{N}$, a polynomial $f \in F[x_v : v \in V]$ *is approximated by a circuit with at most $s$ gates* if there is a polynomial $q \in F((\varepsilon))[x_v : v \in V]$ such that

- $q$ has a gate-list circuit with at most $s$ gates over the field $F((\varepsilon))$, so that the constants of the circuit are arbitrary Laurent series; and
- for every monomial $m$ in the variables $x_v$ and every integer $i \le 0$, the coefficient of $\varepsilon^i$ in the coefficient of $m$ in $q$ is the coefficient of $m$ in $f$ if $i = 0$, and is $0$ if $i < 0$.

In other words, $q = f + \varepsilon g$ for a polynomial $g$ whose coefficients are formal power series in $\varepsilon$. The condition constrains only $q$: the intermediate gates of the circuit may have coefficients with negative powers of $\varepsilon$.

## Depends on

- [Gate-list circuit](gate-list-circuit.md)

## Proof depends on

None.

## Sources

- Anthropic, `vp-vnp/Statement.lean` in the formal-math repository at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, lines 50–55 (`Statement.Approximates`, with its docstring), <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean#L50-L55>.
