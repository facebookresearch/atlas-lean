# Exact gate bounds for the Hamiltonian cycle polynomial and the permanent

On an $m\times m$ array of independent variables, write $H_m=\sum_\sigma\prod_i x_{i,\sigma(i)}$ summing over permutations that are one cycle on the entire index set, and $P_m=\sum_\sigma\prod_i x_{\sigma(i),i}$ summing over all permutations.

There is one real $c>0$ such that for every natural characteristic $p$ there is $m_0\in\mathbb N$ with the following property. Over every field of characteristic $p$, for every $m\ge m_0$ and natural $s$, if an exact circuit of size at most $s$ serves $H_m$, then $s>m^{c(\log_2 m)^{1/3}}$. If $p\ne 2$, an exact circuit serving $P_m$ has the same strict lower bound. The field may vary after the threshold is chosen; the permanent clause is absent in characteristic two.

## Proof

Take $c=1/1600^2$. Fix $p$, zero or a prime (for any other $p$ no field has characteristic $p$, so the claim is empty, as in the case split of `Solution.mainTheorem`), and let $K$ be an algebraically closed field of characteristic $p$ (the algebraic closure of $\mathbb Q$, or of $\mathbb F_p$).

1. By the [dichotomy for fields](every-field-is-flat-or-contracting.md), $K$ is in the flat case or in the contracting case. In the flat case the [flat-case bound](the-flat-case-exact-gate-bound.md) gives $M_1$ with: for $m\ge M_1$, every exact circuit over $K$ for $H_m$ has more than $2^{(\log_2 m)^{4/3}/1600^2}$ gates. In the contracting case the [contracting-case bound](the-contracting-case-exact-gate-bound.md) gives $c'>0$ and $M_1$ such that every such circuit has more than $2^{c'(\log_2 m)^2/\log_2\log_2 m}$ gates, and for large $m$ this exponent is at least $(\log_2 m)^{4/3}/1600^2$, so the same bound holds after enlarging $M_1$.
2. If $p\ne2$ then $2\ne0$ in $K$, and the same argument with the permanent clauses of the two bounds gives $M_2$ such that for $m\ge M_2$ every exact circuit over $K$ for $P_m$ has more than $2^{(\log_2 m)^{4/3}/1600^2}$ gates.
3. Let $F$ be any field of characteristic $p$ and $m\ge M_1+M_2+2$. The polynomials $H_m$ and $P_m$ over $F$ are the images of the corresponding polynomials with integer coefficients. By the [same-characteristic transfer](same-characteristic-transfer-of-exact-gate-lists.md), an exact circuit with $s$ gates over $F$ for $H_m$, or for $P_m$ when $p\ne2$, gives one with $s$ gates over $K$, so $s>2^{(\log_2 m)^{4/3}/1600^2}$.
4. Finally $2^{(\log_2 m)^{4/3}/1600^2}=m^{(\log_2 m)^{1/3}/1600^2}=m^{c(\log_2 m)^{1/3}}$, which is the stated bound. Take $m_0=M_1+M_2+2$.

## Depends on

- [Gate-list circuits](gate-lists-for-polynomial-families.md)

## Proof depends on

- [Same-characteristic transfer of exact gate lists](same-characteristic-transfer-of-exact-gate-lists.md)
- [Every field is in the flat case or in the contracting case](every-field-is-flat-or-contracting.md)
- [The flat case: exact gate bound for the Hamiltonian cycle polynomial and the permanent](the-flat-case-exact-gate-bound.md)
- [The contracting case: exact gate bound for the Hamiltonian cycle polynomial and the permanent](the-contracting-case-exact-gate-bound.md)

## Expansion

The page is not ready until the three pages it depends on for the proof that are not ready (the dichotomy, the flat-case bound and the contracting-case bound) are, each of which needs the notion of a price over a field and the steps of its own proof as pages; see their `## Expansion` sections.

## Sources

- Anthropic, [Solution.mainTheorem](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Challenge.lean#L17-L18).
- [Exact lower-bound proposition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean#L20-L46).
- [The grid-sum cases and the transfer between fields](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L50-L110): the proof above is that of `thm_allfields` ([Paper: Theorem thm:allfields](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L80-L86)), with its comparison of the two exponents (`thm_allfields_exceeds`) and the change of form of the bound (`beyond_of_rate`).
- Why the statement is settled: the Lean proof of `Solution.mainTheorem` is checked by the repository's [comparator.json](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/comparator.json) with [PrintAxioms.lean](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/scripts/PrintAxioms.lean) and the [comparator-check.sh](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/.github/scripts/comparator-check.sh) script. The repository's `paper.pdf` does not settle it.
