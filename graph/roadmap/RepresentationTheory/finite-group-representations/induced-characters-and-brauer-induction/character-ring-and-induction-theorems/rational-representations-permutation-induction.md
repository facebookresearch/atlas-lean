# Cyclic permutation characters for representations defined over the rationals

Let $G$ be a finite group and let $C_1,\ldots,C_s$ represent the conjugacy classes of its cyclic subgroups. If $\chi$ is the character of a finite-dimensional representation of $G$ over $\mathbb Q$, with its values viewed in $\mathbb C$ via the standard inclusion, there are integers $a_1,\ldots,a_s$ such that

$$
|G|\,\chi=\sum_{j=1}^{s}a_j\,\operatorname{Ind}_{C_j}^G\mathbf 1_{C_j}.
$$

Here $\mathbf 1_{C_j}$ is the trivial character; its induction is the permutation character on the left cosets of $C_j$.

## Depends on

- [Character of a representation](../../characters-of-representations/representation-character.md)
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Conjugate Subgroups](../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/conjugate-subgroups.md)
- [Character of the trivial representation](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun-triv.md)
- [Induced class function](../../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-class-function.md)
- [Complex permutation character on the cosets of a subgroup](../../../../GroupTheory/characters-of-finite-groups/permutation-characters/perm-char.md)

## Proof depends on

None.

## Expansion

- Define $R_{\mathbb Q}(G)$ as the character ring of the rational representations of $G$, the group of $\mathbb Z$-linear combinations of characters of finite-dimensional representations of $G$ over $\mathbb Q$ (Boltje, 1990, §3, p. 57).
- Define the *Artin exponent* of $G$ as $A(G)=\min\{d\in\mathbb N : d\cdot R_{\mathbb Q}(G)\subseteq\sum_{H}\operatorname{Ind}_H^G R_{\mathbb Q}(H)\}$, the sum running over the cyclic subgroups $H$ of $G$ (Boltje, 1990, §3, before (3.15), p. 57).
- Prove that for a finite cyclic group $H$ the group $R_{\mathbb Q}(H)$ is spanned over $\mathbb Z$ by the permutation characters $\operatorname{Ind}_K^H\mathbf 1_K$ for the subgroups $K\le H$ (used without proof in Boltje, 1990, §3, before (3.15), p. 57, citing C. W. Curtis and I. Reiner, *Methods of representation theory II*, Wiley, 1987, (76.6)).
- Prove that the Artin exponent $A(G)$ divides $|G|$ (Boltje, 1990, (3.5) and Theorem (3.17)(a)).

## Sources

Source: T.-Y. Lam, *Induction theorems for Grothendieck groups and Whitehead groups of finite groups*, Ann. Sci. École Norm. Sup. (4) 1 (1968), Chapter 2, Theorem 1, formula (*), p. 104.

Source: P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s prepublication version of 23 February 2016, §4.3, Example 4.3.4, p. 56, for the permutation representation on the left cosets. Rational cyclic induction for complex characters is posed as an exercise in §4.7, Exercise 18(c), pp. 71–72; the accompanying hint notes that for characters of rational modules the inducing characters may be taken to be trivial.

Source: R. Boltje, [*A canonical Brauer induction formula*](https://www.numdam.org/item/AST_1990__181-182__31_0.pdf), Astérisque 181–182 (1990), §3, (3.4)–(3.5), p. 54; (3.15) and Theorem (3.17)(a), p. 57, with its proof on pp. 57–58. These identify the exponent for the rational-representation ring and show that it divides the group order.

Source: Kay Yang, [*Rational Valued Characters*](https://www.math.toronto.edu/murnaghan/courses/mat445/kayyang.pdf) (PDF SHA-256 `0e2533b24adc73c3635b7428433e9ceb058a00a5cdacb4144f52a454f5fbc6cc`), §II, cyclic-subgroup representatives before Theorem 3, p. 2, and Corollary 4, p. 4, for the group-order multiple with integral coefficients, in the more general rational-valued character setting.

Source: J.-P. Serre, [*Linear Representations of Finite Groups*, Chapter 12 (publisher’s open preview)](https://page-one.springer.com/pdf/preview/10.1007/978-1-4684-9458-7_12), §12.1, p. 90, for preservation of the character under scalar extension.
