# Conjugacy and equal multiplicities of the constituents of a restriction

Let $N\trianglelefteq G$ with $G$ finite, let $k$ be any field, and let $U$ be a simple $k[G]$-module. Write its restriction as $\bigoplus_{i=1}^r S_i^{\oplus a_i}$, using pairwise nonisomorphic simple $k[N]$-modules $S_i$ and their positive multiplicities. The group $G$ acts transitively on the homogeneous components: translating the component of type $S_i$ by $g$ gives the component of type ${}^gS_i$. All $a_i$ are equal, and all $S_i$ have the same $k$-dimension.

## Depends on

- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Restriction of a group representation to a subgroup](restriction-to-a-subgroup.md)
- [Simple module over a ring](../../../../Algebra/modules/simple-module.md)
- [Homogeneous component of a simple module type](homogeneous-component.md)
- [Conjugate representation on a conjugate subgroup](conjugate-representation.md)
- [Transitive action](../../../../GroupTheory/permutation-groups/group-actions/transitive-action.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [A translate realizes the conjugate normal-subgroup module](translate-realizes-conjugate-module.md)
- [Clifford’s theorem on semisimplicity of restriction](semisimple-restriction-to-a-normal-subgroup.md)
- [Semisimple modules and complements](../../../../Algebra/modules/simple-and-semisimple-modules/complements.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Expansion

- Prove that the restriction of $U$ to $k[N]$ is a direct sum of simple $k[N]$-modules ([Clifford’s theorem on semisimplicity of restriction](semisimple-restriction-to-a-normal-subgroup.md)).
- Prove that in a [semisimple](../../../../Algebra/modules/simple-and-semisimple-modules/complements.md) module $\bigoplus_{i=1}^r S_i^{\oplus a_i}$ over a ring with $1$, with pairwise nonisomorphic simple $S_i$, each summand $S_i^{\oplus a_i}$ is the unique largest [submodule](../../../../Algebra/modules/submodule.md) that is a direct sum of copies of $S_i$ (Webb, 2016, §1.2, Corollary 1.2.7 and its proof, p. 10).
- Prove that for $g\in G$ and a simple $k[N]$-submodule $W$ of the restriction of $U$, the map ${}^gW\to gW$, $w\mapsto g\cdot w$, is an isomorphism of $k[N]$-modules, where $gW$ carries the action inherited from $U$ ([A translate realizes the conjugate normal-subgroup module](translate-realizes-conjugate-module.md)).
- Prove that each $g\in G$ maps the homogeneous component of type $S_i$ onto a homogeneous component (Webb, 2016, §5.3, proof of Theorem 5.3.2, pp. 79–80).
- Prove that the sum of the translates $gC$, $g\in G$, of one homogeneous component $C$ is a nonzero $G$-invariant submodule of $U$, and hence equals $U$ (Webb, 2016, §5.3, proof of Theorem 5.3.2, p. 80).

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §5.3, paragraph after Theorem 5.3.1 and Theorem 5.3.2(1–2) with proof, pp. 79–80.
