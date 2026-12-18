# A polynomial test for bounded power-of-p divisibility

Fix a prime $p$ and integers $N,n,m$ with $0<n\le m<N/3$. Write $R_N=\mathbb F_p[t]/(t^N)$, where $\mathbb F_p=\mathbb Z/p\mathbb Z$ and $t$ also denotes the class of the indeterminate. The relation $n\mid_p m$ in $I_N$ holds if and only if there is an element $a\in R_N$ satisfying

$$
a^p(t^n-t^m)=t^{n+m}(1-a^{p-1})\quad\text{and}\quad a^{3p}\ne0.
$$

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Truncated addition and power-of-p divisibility](truncated-p-divisibility-structure.md)

## Proof depends on

None.

## Sources

- Konstantinos Kartas, "An undecidability result for the asymptotic theory of p-adic fields", Annals of Pure and Applied Logic 174(2):103203 (2023), doi:10.1016/j.apal.2022.103203; arXiv:2105.03771v4, Lemma 3.2.4, p. 9.
