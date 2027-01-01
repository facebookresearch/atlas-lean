# Laurent-series approximation bounds for the Hamiltonian cycle polynomial and the permanent

On an $m\times m$ array of independent variables, write $H_m=\sum_\sigma\prod_i x_{i,\sigma(i)}$ summing over permutations that are one cycle on the entire index set, and $P_m=\sum_\sigma\prod_i x_{\sigma(i),i}$ summing over all permutations.

There is one real $c>0$ such that for every natural characteristic $p$ there is $m_0\in\mathbb N$ with the following property. Over every field of characteristic $p$, for every $m\ge m_0$ and natural $s$, if a Laurent-series approximating circuit of size at most $s$ serves $H_m$, then $s>m^{c(\log_2 m)^{1/3}}$. If $p\ne 2$, a Laurent-series approximating circuit serving $P_m$ has the same strict lower bound. The field may vary after the threshold is chosen; the permanent clause is absent in characteristic two.

## Depends on

- [Laurent-series approximating circuit](../exact-algebraic-complexity/laurent-series-approximating-circuit.md)

## Proof depends on

- [Approximating circuits for integer polynomials descend to an algebraically closed field of the same characteristic](approximating-circuits-transfer-between-fields-of-the-same-characteristic.md)
- [Approximate lower bounds for the Hamiltonian cycle polynomial and the permanent over a fixed field](approximate-lower-bounds-for-the-hamiltonian-cycle-polynomial-and-the-permanent-over-a-fixed-field.md)
- [Every field has an algebraic closure](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [A positive characteristic of an integral domain is prime](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-of-an-integral-domain.md)

## Sources

- Anthropic, [`Solution.mainTheoremApprox`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Challenge.lean#L20-L21), with [`Statement.Approximates` and `Statement.MainTheoremApprox`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean#L50-L60); the proof [`Paper.thm_approx`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Approximate.lean#L266-L300), which fixes for each characteristic $p$ the algebraic closure $K$ of the prime field ([`Paper.exists_closed`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L34-L38)), transfers every approximating circuit to $K$, and converts the bound with [`Paper.beyond_of_rate`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L76-L78), taking $c = 1/1600^2$; at commit `11b6c7e3c927` of the anthropics/formal-math repository. The repository's [README](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/README.md) documents the check: `lake build`, an axiom printout that should name only `propext`, `Classical.choice` and `Quot.sound`, and a Comparator run against [`Challenge.lean`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Challenge.lean) re-checked by a second kernel.
