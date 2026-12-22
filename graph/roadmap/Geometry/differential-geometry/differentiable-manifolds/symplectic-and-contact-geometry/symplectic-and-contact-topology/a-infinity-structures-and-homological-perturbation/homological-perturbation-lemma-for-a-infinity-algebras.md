# Homological perturbation lemma for $A_\infty$-algebras

Given a homotopy retract between cochain complexes and an $A_\infty$-structure on the larger complex, homological perturbation transfers an $A_\infty$-structure onto the retract together with an $A_\infty$-quasi-isomorphism extending the inclusion.

Let $R$ be a commutative ring, let $(A, d_A)$ and $(B, d_B)$ be cochain complexes of $R$-modules, and suppose $(i, p, h)$ is a **homotopy retract** (contraction data): cochain maps $i : B \to A$ and $p : A \to B$ of degree $0$ and an $R$-linear homotopy $h : A \to A$ of degree $-1$ satisfying

$$
\mathrm{id}_A - i \circ p = d_A \circ h + h \circ d_A.
$$

Suppose further that $A$ carries an $A_\infty$-algebra structure $\{\mu^d\}_{d \ge 1}$ with $\mu^1 = d_A$.

1. **Transferred operations:** There exists an $A_\infty$-algebra structure $\{\nu^d\}_{d \ge 1}$ on $B$ with $\nu^1 = d_B$ defined for each $d \ge 2$ as a finite sum over planar rooted trees $T$ with $d$ leaves whose internal vertices each have arity $k \ge 2$:

$$
\nu^d = \sum_{T \in \mathrm{PRT}_d} \pm \, p \circ \mu_T(i^{\otimes d}; h),
$$

where $\mu_T(i^{\otimes d}; h)$ places $i$ at every leaf, $\mu^k$ at every internal vertex of arity $k$, and $h$ at every internal edge; on the shifted suspension $A[1]$, the tree sign is fixed by the Loday–Vallette Koszul sign rule from commuting the degree-$0$ operator $sh$ past shifted inputs (Loday–Vallette 2012, §10.3.2).

2. **Transferred morphism:** The companion tree sum $F^1 = i$ and $F^d = \sum_{T \in \mathrm{PRT}_d} \pm \, h \circ \mu_T(i^{\otimes d}; h)$ ($d \ge 2$) defines an $A_\infty$-morphism $F : (B, \{\nu^d\}) \to (A, \{\mu^d\})$. If $p \circ i$ is a quasi-isomorphism (in particular, if $p \circ i = \mathrm{id}_B$, a strong deformation retract), then $F$ is an $A_\infty$-quasi-isomorphism.

3. **Special case of a dg-algebra:** When $(A, d_A, \mu^2)$ is a differential graded algebra ($\mu^k = 0$ for $k \ge 3$), only planar binary rooted trees contribute, and the transferred structure is the Merkulov–Kontsevich–Soibelman binary tree expansion.

## Depends on

- [Homotopy equivalence of homological complexes](../../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)
- [Of Homotopy Retract](../../../../../../CategoryTheory/homological-algebra/split-and-zero-differential-complexes/splittings-transferred-through-homotopy-retracts/of-homotopy-retract.md)
- [$A_\infty$-algebras and the Stasheff quadratic relations](a-infinity-algebra-and-stasheff-relations.md)
- [$A_\infty$-functors and quasi-equivalences](a-infinity-functors-and-quasi-equivalences.md)

## Proof depends on

- [Homotopy equivalence of homological complexes](../../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)
- [Of Homotopy Retract](../../../../../../CategoryTheory/homological-algebra/split-and-zero-differential-complexes/splittings-transferred-through-homotopy-retracts/of-homotopy-retract.md)
- [Bar coalgebra and coderivation characterization of $A_\infty$-algebras](a-infinity-bar-construction-and-coderivations.md)
- [$A_\infty$-functors and quasi-equivalences](a-infinity-functors-and-quasi-equivalences.md)

## Sources

- J.-L. Loday and B. Vallette, *Algebraic Operads*, Springer, 2012, §10.3 (Theorem 10.3.1 and Proposition 10.3.2, Homotopy Transfer Theorem), [doi:10.1007/978-3-642-30362-3](https://doi.org/10.1007/978-3-642-30362-3).
- S. A. Merkulov, *Strong homotopy algebras of a Kähler manifold*, Internat. Math. Res. Notices 1999, no. 3, 153–164, Theorem 3.4, [doi:10.1155/S1073792899000070](https://doi.org/10.1155/S1073792899000070).
- M. Kontsevich and Y. Soibelman, *Homological mirror symmetry and torus fibrations*, in *Symplectic Geometry and Mirror Symmetry*, World Scientific, 2001, 203–263, §6.4, [doi:10.1142/9789812799821_0007](https://doi.org/10.1142/9789812799821_0007).
