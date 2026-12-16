# Decomposition of an induced module into coset summands

Let $R$ be a [commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), let $G$ be a finite group, let $H$ be a [subgroup](../../../../GroupTheory/group-basics/subgroup.md) of $G$, and let $V$ be an $RH$-module, where $RG$ and $RH$ are the [group algebras](../../modular-representations-of-finite-groups/group-algebra-of-a-finite-group.md). Choose a left transversal of $H$ in $G$ indexed by $i$ from $1$ to the index $|G:H|$ of $H$ in $G$, writing its elements as $g_i$. Let $V\uparrow_H^G = RG\otimes_{RH} V$ be the [induced module](../../../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md), with $G$ acting by left multiplication on $RG$. For each $i$ with $1\le i\le |G:H|$, let $g_i\otimes V = \{g_i\otimes v : v\in V\}\subseteq RG\otimes_{RH} V$. Then $V\uparrow_H^G$ is the direct sum, as $R$-modules, of the $R$-modules $g_1\otimes V,\dots,g_{|G:H|}\otimes V$, each a [submodule](../../../../Algebra/modules/submodule.md) of $V\uparrow_H^G$. For each $i$ the $R$-linear map $v\mapsto g_i\otimes v$ identifies $V$ with summand $i$. If $1\neq 0$ in $R$ and $V$ is free as an $R$-module then $\operatorname{rank}_R V\uparrow_H^G = |G:H|\operatorname{rank}_R V$. If $x\in G$ and $xg_i = g_jh$ for some $j$ with $1\le j\le |G:H|$ and some $h\in H$, then $x(g_i\otimes V) = g_j\otimes V$. The action of $G$ on the set $\{g_i\otimes V\}$ by left multiplication is transitive. If $V\neq 0$ and $g_1\in H$, then the [stabilizer](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md) $\operatorname{Stab}_G(g_1\otimes V)$ equals $H$.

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
