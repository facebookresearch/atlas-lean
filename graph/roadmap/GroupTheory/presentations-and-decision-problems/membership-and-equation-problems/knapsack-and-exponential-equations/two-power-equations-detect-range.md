# Two-power equations detect the range of the indexing map

Let $f$ and $G_f$ be as in the range-indexed auxiliary presentation. For every positive integer $k$, the equation $c_k=a_k^x b_k^y$ in $G_f$ has no integer solution $(x,y)$ if $k$ is outside the range of $f$. If $k=f(i)$, its solution set is exactly $\{(i,i)\}$. Consequently, no algorithm on triples of words in the generators of $G_f$ and their inverses can decide whether the element represented by the first word is a product, in order, of integer powers of the elements represented by the second and third.

## Depends on

- [The range-indexed auxiliary group for the two-power problem](two-power-auxiliary-group.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- O. Bogopolski and A. Ivanov, "Decidability problem for exponential equations in finitely presented groups", Canadian Mathematical Bulletin 66 (2023), 731–748, doi:10.4153/s0008439522000698; arXiv:2105.06842v1, Section 2, proof of Proposition 2.1, equation (2.2) and Claim 2, p. 4.
