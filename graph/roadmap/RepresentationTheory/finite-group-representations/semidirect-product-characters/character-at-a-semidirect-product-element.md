# Character formula for a little-group representation

Let $A$ be a finite abelian group and let a finite group $H$ act on $A$ by automorphisms. For a character $x:A\to\mathbb C^\times$, let $H_x$ be its stabilizer under $(t\cdot x)(a)=x(t^{-1}(a))$. Put $G=A\rtimes H$ and $K=A\rtimes H_x$. For an irreducible complex representation $U$ of $H_x$, let $\theta$ be the character of the representation $(b,s)\mapsto x(b)U(s)$ of $K$. Inducing this representation to $G$ gives the little-group representation $V(x,U)$.

Choose a set $T$ consisting of one representative for each left coset of $K$ in $G$. At $g=(a,h)\in G$ the induced character is

$$
\chi_{V(x,U)}(g)
=\sum_{\substack{t\in T\\t^{-1}gt\in K}}\theta(t^{-1}gt)
=\frac{1}{|K|}\sum_{\substack{t\in G\\t^{-1}gt\in K}}\theta(t^{-1}gt).
$$

## Depends on

- [The function model for a little-group representation](little-group-function-model.md)
- [Semidirect product of groups](../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Multiplication-preserving maps and group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Stabilizer of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Character of a representation](../characters-of-representations/representation-character.md)

## Proof depends on

- [Character of an induced representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-of-an-induced-representation.md)

## Sources

- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), 23 February 2016 version, §4.3, Proposition 4.3.5 and its proof, p. 57 (the induced-character sum over coset representatives and its equivalent normalized sum).
- G. I. Lehrer, [*Discrete series and the unipotent subgroup*](https://www.numdam.org/item/CM_1974__28_1_9_0.pdf), §1, proof of Proposition 1.2, p. 10 (the common coset representatives in the acting group and the conjugation test).
- T. Ceccherini-Silberstein, F. Scarabotti and F. Tolli, [*Homogeneous spaces of semidirect products and finite Gelfand pairs*](https://arxiv.org/pdf/2405.08371v1), arXiv:2405.08371v1, §3, (3.1)–(3.3), p. 5, and §4, (4.2), p. 9, and (4.7), p. 10 (semidirect product law and the inducing representation to which the character formula is applied).
- H. Wang, [*Representation theory of semidirect products of a compact quantum group with a finite group*](https://arxiv.org/pdf/1909.02359v3), preprint, Remark 1.3, pp. 7–8, especially (1.10); Proposition 5.1, (5.2)–(5.3), p. 18, and Remark 5.4, p. 21 (the corresponding normalized sum over the acting group for ordinary compact groups).
- S. Andrews, *Supercharacter theories constructed by the method of little groups*, arXiv:1405.5479v2, §3, p. 4; Corollary 3.5, equation (1), Lemma 3.6 and its proof, pp. 5–6; *Communications in Algebra* 44 (2016), 2152–2179.
