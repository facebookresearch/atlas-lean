# Fractional ideals containing a nonzerodivisor

Let $R$ be a commutative Noetherian ring and let $Q(R)$ be the localization of $R$ at its nonzerodivisors. In this folder a *fractional ideal* of $R$ is a finitely generated $R$-submodule of $Q(R)$ that contains a nonzerodivisor of $R$.

For fractional ideals $I$ and $J$ the notation $I:J$ stands for the existing quotient $I/J$ of $R$-submodules of $Q(R)$: its elements are the $u\in Q(R)$ with $uj\in I$ for every $j\in J$. In Mathlib this is `Submodule.mem_div_iff_forall_mul_mem` in `Mathlib/Algebra/Algebra/Operations.lean`.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jürgen Herzog, Shinya Kumashiro and Dumitru I. Stamate, "The tiny trace ideals of the canonical modules in Cohen–Macaulay rings of dimension one", Journal of Algebra 619 (2023), 626–642, doi:10.1016/j.jalgebra.2022.12.026; arXiv:2106.09404v1, Section 1, notation paragraph defining fractional ideals and colons, p. 2.
