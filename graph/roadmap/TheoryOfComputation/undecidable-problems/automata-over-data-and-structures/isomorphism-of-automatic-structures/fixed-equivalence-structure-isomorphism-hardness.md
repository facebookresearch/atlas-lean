# Hardness of isomorphism to one automatic equivalence structure

Set $C(y,z)=(y+z)^2+3y+z$. Let $\mathcal E_{\mathrm{Good}}$ be the countable equivalence structure specified up to isomorphism by the following multiplicities: it has countably infinitely many classes of each size $C(y,z)$ for distinct positive integers $y,z$, and no other classes. In particular it has no infinite class. This structure has an automatic presentation, and the set of automatic presentations of structures isomorphic to it is $\Pi^0_1$-hard under computable many-one reductions.

## Proof sketch

Kuske, Liu and Lohrey reduce the problem of whether two nonzero polynomials $p_1,p_2\in\mathbb N[x_1,\ldots,x_k]$, $k\ge2$, differ on every positive integer tuple. They use three polynomials:

$$
S_1=C(p_1,p_2),\qquad S_2=C(x_1+x_2,x_1),\qquad S_3=C(x_1,x_1+x_2).
$$

Take the disjoint union of countably many copies of each of the three automatic equivalence structures realizing these polynomial ranges as class sizes. The second and third ranges supply exactly the off-diagonal sizes. Since $C$ is injective, an equality $p_1(\mathbf c)=p_2(\mathbf c)=y$ introduces the forbidden size $C(y,y)$. If there is no equality, the first range adds no new size, and every size present already occurs countably infinitely often. The resulting structure is then isomorphic to $\mathcal E_{\mathrm{Good}}$.

## Depends on

- [Automatic structures and presentations](automatic-structure.md)
- [Equivalence relation](../../../../Order/ordered-sets/equivalence-relation.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Computable many-one reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Realizing a polynomial range by equivalence-class sizes](polynomial-class-sizes.md)
- [Class-size profiles characterize isomorphism](isomorphism-by-class-size-profile.md)

## Sources

- D. Kuske, J. Liu and M. Lohrey, [*The Isomorphism Problem on Classes of Automatic Structures with Transitive Relations*](https://doi.org/10.1090/S0002-9947-2013-05766-2), *Transactions of the American Mathematical Society* 365 (2013), §3, the definition of $\mathcal E_{\mathrm{Good}}$, the hardness proposition and the proof of the completeness theorem. See also [arXiv:1001.2086v1](https://arxiv.org/abs/1001.2086v1), §3, equation (1), Proposition 4 and the proof of Theorem 5.
