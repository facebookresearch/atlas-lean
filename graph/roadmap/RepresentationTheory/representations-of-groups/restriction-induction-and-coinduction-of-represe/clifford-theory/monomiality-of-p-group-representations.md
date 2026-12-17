# Simple representations of finite p-groups are induced from lines

Let $k$ be an algebraically closed field, $p$ a prime, and $P$ a finite $p$-group. For any simple $k[P]$-module $S$ there are a subgroup $H\le P$ and a one-dimensional $k[H]$-module $L$ such that $S\cong\operatorname{Ind}_H^P L$.

## Depends on

- [A finite group is a p-group exactly when its order is a power of p](../../../../GroupTheory/finite-p-groups/basic-structure-of-finite-p-groups/a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Induce Scalars](../../../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [The one-dimensional representation of a character](../../../../GroupTheory/group-rings/torsion-endotrivial-modules/character-rep.md)

## Proof depends on

- [Recovering a simple module by induction from its inertia group](clifford-induction-from-a-component.md)
- [Simple finite-dimensional representations of commutative monoids are one-dimensional](../../../finite-group-representations/representations-of-finite-abelian-groups/finrank-eq-one-of-is-mul-commutative.md)
- [A nontrivial finite p-group has nontrivial center](../../../../GroupTheory/finite-p-groups/basic-structure-of-finite-p-groups/a-nontrivial-finite-p-group-has-nontrivial-center.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Expansion

- Prove that every simple $k[P]$-module is finite-dimensional (used without proof in Webb, 2016, §5.3, proof of Corollary 5.3.4, p. 80).
- Prove that if the kernel $N$ of the representation on $S$ is nontrivial, then $S$ is a simple $k[P/N]$-module (Webb, 2016, §5.3, proof of Corollary 5.3.4, p. 80).
- Prove that if $N\trianglelefteq P$, $N\le H\le P$ and $L$ is a $k[H/N]$-module, then $k[P/N]\otimes_{k[H/N]}L$, made into a $k[P]$-module through $P\to P/N$, is isomorphic to $k[P]\otimes_{k[H]}L$ with $L$ made into a $k[H]$-module through $H\to H/N$ (stated without proof in Webb, 2016, §5.3, proof of Corollary 5.3.4, p. 80).
- Prove that a nontrivial finite $p$-group has nontrivial centre ([A nontrivial finite p-group has nontrivial center](../../../../GroupTheory/finite-p-groups/basic-structure-of-finite-p-groups/a-nontrivial-finite-p-group-has-nontrivial-center.md)).
- Prove that a nonabelian finite $p$-group $P$ has a normal abelian subgroup $A$ not contained in $Z(P)$, namely $A=\langle Z(P),x\rangle$ for any $x$ in the preimage of $Z(P/Z(P))$ outside $Z(P)$ (stated without proof in Webb, 2016, §5.3, proof of Corollary 5.3.4, p. 80).
- Prove that if $A\trianglelefteq P$, $C$ is a homogeneous component of the restriction of $S$ to $k[A]$ and $K$ its [stabilizer](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md) for the action of $P$ on the components, then $C$ is a simple $k[K]$-module and $S\cong k[P]\otimes_{k[K]}C$ ([Recovering a simple module by induction from its inertia group](clifford-induction-from-a-component.md)).
- Prove that induction is transitive: for subgroups $H\le K\le P$ and a $k[H]$-module $L$, $k[P]\otimes_{k[K]}(k[K]\otimes_{k[H]}L)\cong k[P]\otimes_{k[H]}L$ (Webb, 2016, §4.3, Lemma 4.3.7(3) and its proof, pp. 58–59).
- Prove that every finite-dimensional simple module for an [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) over the algebraically closed field $k$ is one-dimensional ([Simple finite-dimensional representations of commutative monoids are one-dimensional](../../../finite-group-representations/representations-of-finite-abelian-groups/finrank-eq-one-of-is-mul-commutative.md)).
- Prove that if $A\trianglelefteq P$ is abelian and the restriction of $S$ to $k[A]$ is a single homogeneous component, then $A$ acts on $S$ by scalars (Webb, 2016, §5.3, proof of Corollary 5.3.4, p. 81).
- Prove that if $P$ acts faithfully on $S$ and $A\le P$ acts on $S$ by scalars, then $A\subseteq Z(P)$ (Webb, 2016, §5.3, proof of Corollary 5.3.4, p. 81).

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §5.3, Corollary 5.3.4 and proof, pp. 80–81.
