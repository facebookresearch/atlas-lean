# Converse of Maschke's theorem

Let $G$ be a finite group and $k$ an algebraically closed field. Let $k[G]$ be the group algebra:
the $k$-vector space with basis $\{a_g : g \in G\}$ and multiplication $a_g a_h = a_{gh}$. If
$k[G]$ is semisimple, that is, if the only element of $k[G]$ that acts by $0$ in every irreducible
representation of $k[G]$ is $0$, then the characteristic of $k$ does not divide $|G|$.

## Depends on

- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations of $k[G]$, which are the simple $k[G]$-modules

## Proof depends on

- [Schur's lemma](../../finite-group-representations/schur-s-lemma-and-multiplicities/schur-lemma.md)
- [Schur's lemma over an algebraically closed field](../../finite-group-representations/schur-s-lemma-and-multiplicities/schur-lemma-algebraically-closed.md), for the scalar endomorphisms of simple modules in Webb’s block decomposition (Theorems 2.1.1 and 2.1.3)

## Remarks

The radical and semisimplicity used here are those of a finite-dimensional algebra (Webb,
Proposition 6.3.2). For the forward implication in Kowalski’s Theorem 4.1.1, see
[Maschke's theorem: the group algebra is semisimple](maschke-group-algebra-semisimple.md).

## Sources

- E. Kowalski, [*Representation theory*](https://people.math.ethz.ch/~kowalski/representation-theory.pdf), version of 17 February 2017, Theorem 4.1.1 and its proof, pp. 123–124 (the converse, including the regular representation).
- P. Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), version of 23 February 2016, §1.1, pp. 4–5 (group algebra); §2.1, Theorems 2.1.1 and 2.1.3, pp. 14–16 (Schur’s lemma and the semisimple block decomposition); §6.3, Proposition 6.3.2(1), (3)(b), p. 91 (the radical).
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, §1.2, p. 7; Definitions 2.9 and 2.15, pp. 26–27; Proposition 2.16; Proposition 3.2, pp. 33–34. (not read; unverified)
