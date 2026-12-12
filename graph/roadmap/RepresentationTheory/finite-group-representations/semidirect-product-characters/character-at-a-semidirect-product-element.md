# Character formula for a little-group representation

Let $A$ be finite abelian, let the finite group $H$ act on $A$ by automorphisms, and let $x:A\to\mathbb C^\times$ be a character. Write $H_x$ for its stabilizer under $(t\cdot x)(a)=x(t^{-1}(a))$. Let $U$ be an irreducible complex representation of $H_x$ with character $\chi_U$. For $a\in A$ and $h\in H$, the character of the little-group representation $V(x,U)$ of $A\rtimes H$ is

$$
\chi_{V(x,U)}(a,h)=\frac{1}{|H_x|}\sum_{\substack{t\in H\\tht^{-1}\in H_x}} x(t(a))\,\chi_U(tht^{-1}).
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
