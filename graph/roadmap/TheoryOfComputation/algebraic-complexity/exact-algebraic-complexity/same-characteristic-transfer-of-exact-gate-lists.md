# Same-characteristic transfer of exact gate lists

Let $p$ be a natural number, let $F$ and $K$ be fields of characteristic $p$ with $K$ algebraically closed, let $X$ be a set of variables, and let $q\in\mathbb Z[X]$ be a polynomial with integer coefficients. Write $q_F$ and $q_K$ for the images of $q$ in $F[X]$ and $K[X]$ under the unique ring maps $\mathbb Z\to F$ and $\mathbb Z\to K$.

**Lemma.** If $q_F$ has an exact [gate-list circuit](gate-lists-for-polynomial-families.md) of size at most $S$, then $q_K$ has an exact gate-list circuit of size at most $S$.

The size is preserved, and $K$ is any algebraically closed field of the same characteristic.

## Depends on

- [Gate-list circuits](gate-lists-for-polynomial-families.md)

## Sources

- Anthropic, [Paper: Lemma lem:transfer, as `lem_transfer`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Transfer.lean#L18-L23): "Let a polynomial with integer coefficients have a circuit with S gates over a field of characteristic p. It has one with S gates over KK." Here KK is any algebraically closed field of that characteristic. The Lean statement uses the circuit notion `Computes` of [Statement.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean#L20-L27); the development proves this lemma for its own definition of `Computes` ([Nc/LowDegree.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/LowDegree.lean#L20-L31)), a list of gates each of which is a variable, a constant, or the sum or product of two earlier ones, with some gate equal to the polynomial, as on the page above.
