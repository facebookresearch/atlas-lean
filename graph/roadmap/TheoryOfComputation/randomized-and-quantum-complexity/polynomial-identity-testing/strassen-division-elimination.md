# Strassen's division elimination for arithmetic circuits

Let $C$ be an arithmetic circuit of size $s$ over $\mathbb{Q}$ with divisions that computes a polynomial $f(x_1, \dots, x_n)$ of total degree $d$. Let $\vec{a} = (a_1, \dots, a_n) \in \mathbb{Z}^n$ be an integer point at which $C$ is defined, and write $|\vec{a}|$ for the bit-length of $\vec{a}$. Then, given $C$ and $\vec{a}$, one can construct in deterministic time $\mathrm{poly}(s, d, |\vec{a}|)$ an arithmetic circuit $C'$ of size $\mathrm{poly}(s, d, |\vec{a}|)$ over $\mathbb{Q}$ such that:

1. $C'$ computes $f$, and
2. the only divisions in $C'$ are by nonzero constants (independent of the input variables to $C'$).

## Depends on

- [Polynomial identity testing problems (ACIT, AFIT, SDIT, and hitting sets)](polynomial-identity-testing-problems.md)

## Proof depends on

None beyond truncated power-series arithmetic and Newton iteration.

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.3, Theorem 2.17, pp. 13–14 (crediting Strassen 1973 and Kaltofen 1988, §7 (not read; unverified)).
