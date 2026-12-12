# Boolean-sum class VNP of gate-list families

Let $R$ be a commutative semiring, for instance a field. A family $f$ of polynomials over $R$, with variable sets $V_n$ and polynomials $f_n \in R[x_v : v \in V_n]$, is in the class $\mathrm{VNP}(R)$ if there are a function $r : \mathbb{N} \to \mathbb{N}$ and, for each $n$, a polynomial $g_n$ in the variables $x_v$ ($v \in V_n$) and $y_1, \dots, y_{r(n)}$ such that

- the family with variable sets $V_n \sqcup \{y_1, \dots, y_{r(n)}\}$ and polynomials $g_n$ is in the gate-list class $\mathrm{VP}(R)$, and
- for every $n \in \mathbb{N}$, as formal polynomials,

    $$
    f_n = \sum_{e \in \{0,1\}^{r(n)}} g_n(x, e),
    $$

    where $g_n(x, e)$ keeps each $x_v$ and substitutes for $y_i$ the zero of $R$ if $e_i = 0$ and the one of $R$ if $e_i = 1$.

The zero and one of $R$ are substituted even when $R$ has positive characteristic. Since the witness family is in $\mathrm{VP}(R)$, its variable count $|V_n| + r(n)$ is at most $n^a + a$ for its exponent $a$, which bounds $r(n)$ as well.

## Depends on

- [Gate-list class VP](gate-list-vp.md)

## Proof depends on

None.

## Sources

- Anthropic, `vp-vnp/Statement.lean` in the formal-math repository at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, lines 85–90 (`Statement.VNP`, with its docstring), <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean#L85-L90>.
