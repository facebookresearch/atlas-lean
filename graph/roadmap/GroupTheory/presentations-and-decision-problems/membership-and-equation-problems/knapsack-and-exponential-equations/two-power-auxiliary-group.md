# The range-indexed auxiliary group for the two-power problem

Let $f:\mathbb{Z}_{>0}\to\mathbb{Z}_{>0}$ be a total computable injection whose range has no membership algorithm. For every positive integer $j$, take three generator symbols $a_j,b_j,c_j$, with all symbols distinct across letters and indices. Define $G_f$ by the presentation

$$G_f=\left\langle a_j,b_j,c_j\ (j\ge 1)\ \middle|\ c_{f(i)}=a_{f(i)}^{i}b_{f(i)}^{i}\ (i\ge 1)\right\rangle.$$

That is, $G_f$ is the quotient of the free group on these symbols by the smallest normal subgroup containing the words $c_{f(i)}^{-1}a_{f(i)}^{i}b_{f(i)}^{i}$ for all $i\ge 1$.

## Depends on

- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- O. Bogopolski and A. Ivanov, "Decidability problem for exponential equations in finitely presented groups", Canadian Mathematical Bulletin 66 (2023), 731–748, doi:10.4153/s0008439522000698; arXiv:2105.06842v1, Section 2, proof of Proposition 2.1, equation (2.1), p. 3.
