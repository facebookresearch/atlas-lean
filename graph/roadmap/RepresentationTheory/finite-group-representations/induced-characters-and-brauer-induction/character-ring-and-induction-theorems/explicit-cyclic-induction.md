# The explicit cyclic induction formula for a virtual character

Let $G$ be a finite group and $\chi\in R(G)$ a virtual complex character. Write $\mu(K,H)$ for the Möbius function on the poset of subgroups under inclusion: $\mu(K,K)=1$ and $\sum_{K\le L\le H}\mu(K,L)=0$ if $K<H$. Then

$$
\chi=\frac{1}{|G|}\sum_{\substack{K\le H\le G\\H\ \mathrm{cyclic}}}|K|\,\mu(K,H)\,\operatorname{Ind}_K^G(\chi|_K).
$$

The sum uses the actual subgroups, not just representatives up to conjugacy; $\chi|_K$ is restriction to $K$.

## Depends on

- [Incidence algebras and the Möbius function](../../../../Order/ordered-sets/incidence-algebras-and-the-m-bius-function/README.md)
- [The character ring of a finite group](character-ring.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Induced class function](../../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-class-function.md)

## Proof depends on

- [Virtual representations and their characters](virtual-characters.md)
- [Maschke's theorem](../../maschke-s-theorem/maschke-decomposition.md)
- [Lifting compatible virtual characters from cyclic subgroups](compatible-cyclic-characters.md)
- [Frobenius formula for induced class functions](../induced-apply.md)
- [Cyclic groups](../../../../GroupTheory/group-basics/cyclic-groups/README.md), for closure under taking subgroups

## Informally uses

- [Philip Hall's theorem](../../../../Order/ordered-sets/incidence-algebras-and-the-m-bius-function/mu-eq-sum-chain-count.md)

## Expansion

- The canonical induction formula for the cyclic family in Boltje, Theorem (3.2), pp. 52–53, used in Corollary (3.3), p. 54.

## Sources

Source: R. Boltje, [*A canonical Brauer induction formula*](https://www.numdam.org/item/AST_1990__181-182__31_0.pdf), Astérisque 181–182 (1990), §3, Corollary (3.3)(b) and its displayed specialization to cyclic groups, p. 54. In §2, just before Corollary (2.25), p. 50, Boltje counts chains to identify the subgroup-poset Möbius coefficients.

Source: P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s copy of 23 February 2016. Rational cyclic induction for ordinary complex characters is posed as an exercise in §4.7, Exercise 18(c), pp. 71–72. For the explicit coefficients, see Boltje’s display cited above.
