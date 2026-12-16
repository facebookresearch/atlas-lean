# Decomposition of an induced module into coset summands

Let $R$ be a [commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), let $G$ be a finite group, let $H$ be a [subgroup](../../../../GroupTheory/group-basics/subgroup.md) of $G$, and let $V$ be an $RH$-module, where $RG$ and $RH$ are the [group algebras](../../modular-representations-of-finite-groups/group-algebra-of-a-finite-group.md). Write $|G:H|$ for the number of left cosets and let $g_1H,\dots,g_{|G:H|}H$ be a list of the left cosets $G/H$, with representatives $g_1,\dots,g_{|G:H|}$. Let $V\uparrow_H^G = RG\otimes_{RH} V$ be the [induced module](../../../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md), with $G$ acting by left multiplication on $RG$. For each $i$ with $1\le i\le |G:H|$, let $g_i\otimes V = \{g_i\otimes v : v\in V\}\subseteq RG\otimes_{RH} V$. Then $V\uparrow_H^G$ is the direct sum, as $R$-modules, of the $R$-modules $g_1\otimes V,\dots,g_{|G:H|}\otimes V$, each a [submodule](../../../../Algebra/modules/submodule.md) of $V\uparrow_H^G$. Each $g_i\otimes V$ is isomorphic to $V$ as an $R$-module. If $V$ is free as an $R$-module then $\operatorname{rank}_R V\uparrow_H^G = |G:H|\operatorname{rank}_R V$. If $x\in G$ and $xg_i = g_jh$ for some $j$ with $1\le j\le |G:H|$ and some $h\in H$, then $x(g_i\otimes V) = g_j\otimes V$. If $V\neq 0$, the action of $G$ on the set $\{g_i\otimes V\}$ by left multiplication is transitive, and if $g_1\in H$ then the [stabilizer](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md) $\operatorname{Stab}_G(g_1\otimes V)$ equals $H$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Group algebra of a finite group](../../modular-representations-of-finite-groups/group-algebra-of-a-finite-group.md)
- [Induce Scalars](../../../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)

## Proof depends on

None.

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §4.3, Proposition 4.3.1, pp. 54–55.
