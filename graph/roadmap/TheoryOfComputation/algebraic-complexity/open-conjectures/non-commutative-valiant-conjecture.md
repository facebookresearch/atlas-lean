# Non-Commutative Valiant Conjecture: Superpolynomial Circuit Lower Bounds for the Non-Commutative Permanent

It is conjectured that the non-commutative permanent requires non-commutative arithmetic circuits of superpolynomial size, that is, $\mathsf{VP}_{nc} \ne \mathsf{VNP}_{nc}$; Nisan proved exponential lower bounds for non-commutative formulas and branching programs, but nothing superpolynomial is known for general circuits.

Fix a field $F$ and the free algebra $F\langle X \rangle$ over variables $X = \{x_{ij} : 1 \le i, j \le n\}$, whose monomials are words and whose variables do not commute. A non-commutative arithmetic circuit is an arithmetic circuit over $F$ in which every product gate has an ordered pair of children and computes their product in that order. The non-commutative permanent is

$$\mathrm{PER}_n = \sum_{\sigma \in S_n} x_{1\sigma(1)}\, x_{2\sigma(2)} \cdots x_{n\sigma(n)},$$

with variables multiplied in row order. Let $s_F(n)$ be the least size of a non-commutative circuit over $F$ computing $\mathrm{PER}_n$.

**Conjecture.** For every field $F$, $s_F(n)$ is not bounded by any polynomial in $n$.

Hrubeš, Wigderson and Yehudayoff prove that $\mathrm{PER}_n$ is complete for $\mathsf{VNP}_{nc}$, the non-commutative analogue of $\mathsf{VNP}$, so the conjecture says $\mathsf{VP}_{nc} \ne \mathsf{VNP}_{nc}$ over $F$. Forgetting the order turns a non-commutative circuit for $\mathrm{PER}_n$ into a commutative circuit for the permanent, so the commutative statement that the permanent needs superpolynomial circuits implies the conjecture.

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)

## Proof depends on

None.

## What would settle it

A proof is a superpolynomial lower bound on $s_F(n)$ for every field; it would follow from [Valiant's conjecture](../valiant-s-vp-versus-vnp-conjecture.md) for the permanent, and Hrubeš, Wigderson and Yehudayoff reduce it to a lower bound for a sum-of-squares problem on bilinear forms. A refutation is a family of polynomial-size non-commutative circuits for $\mathrm{PER}_n$ over some field.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Nisan proved that non-commutative formulas and algebraic branching programs computing $\mathrm{PER}_n$, and even the non-commutative determinant, need size $2^{\Omega(n)}$. For general non-commutative circuits no superpolynomial lower bound for an explicit polynomial is known.

## Sources

- N. Nisan, "Lower bounds for non-commutative computation", *STOC 1991*, 410-418, [doi:10.1145/103418.103462](https://doi.org/10.1145/103418.103462).
- P. Hrubeš, A. Wigderson, A. Yehudayoff, "Relationless completeness and separations", *CCC 2010*, [doi:10.1109/CCC.2010.34](https://doi.org/10.1109/CCC.2010.34).
- P. Hrubeš, A. Wigderson, A. Yehudayoff, "Non-commutative circuits and the sum-of-squares problem", *Journal of the American Mathematical Society* 24(3) (2011) 871-898, [doi:10.1090/S0894-0347-2011-00694-2](https://doi.org/10.1090/S0894-0347-2011-00694-2).
