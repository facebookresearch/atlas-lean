# Characters of Gal(Q̄/Q) of finite order unramified outside N come from Dirichlet characters

Let $N \ge 1$, let $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$, and let $\chi \colon G \to \mathbb{C}^*$ be a linear representation of
degree $1$, continuous for the discrete topology of $\mathbb{C}$, unramified at every prime $p \nmid N$. Then there are an
integer $M \ge 1$ whose prime factors divide $N$ and a Dirichlet character $\psi$ mod $M$ such that $\chi = \psi \circ \kappa_M$,
with $\kappa_M \colon G \to (\mathbb{Z}/M\mathbb{Z})^*$ as on
[Dirichlet characters as characters of Gal(Q̄/Q)](../../../cyclotomic-character/dirichlet-character-comp-kappa.md);
in particular

$$F_{\chi,p} = \chi(\mathrm{Frob}_p) = \psi(p) \qquad \text{for every prime } p \nmid N,$$

with the character of $G$ in the middle and the Dirichlet character on the right.

This is the identification Deligne and Serre make in §8.7, where they say that the two characters of a reducible
representation would correspond to characters $\chi_1$ and $\chi_2$ unramified outside $N$; in Remarque 4.4 they identify a
Dirichlet character mod $N$ with the character of $G$ that corresponds to it by class field theory, the composite of the
Dirichlet character with the map $G \to (\mathbb{Z}/N\mathbb{Z})^*$ given by the action of $G$ on the $N$-th roots of unity.

## Depends on

- [Dirichlet characters as characters of Gal(Q̄/Q)](../../../cyclotomic-character/dirichlet-character-comp-kappa.md), for $\kappa_M$ and the values at the Frobenius substitutions

## Proof depends on

- [The Galois group of a cyclotomic field over Q](../../../../cyclotomic-fields/galois-group-of-a-cyclotomic-field.md), for $\operatorname{Gal}(\mathbb{Q}(\mu_m)/\mathbb{Q}) \cong (\mathbb{Z}/m\mathbb{Z})^*$
- [Exists is Maximal inertia eq map restrict Normal Hom](../../../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-the-cyclotomic-character/exists-is-maximal-inertia-eq-map-restric.md), for the image in $\operatorname{Gal}(\mathbb{Q}(\mu_m)/\mathbb{Q})$ of the inertia subgroup of a valuation subring of $\overline{\mathbb{Q}}$ lying over $p$

## Expansion

This node is still to be broken down. Beside the pages linked above, a good expansion states and links:

- [the Kronecker–Weber theorem](../../../../cyclotomic-fields/subfields-of-cyclotomic-fields/kronecker-weber-theorem.md): each abelian extension of $\mathbb{Q}$ lies in a cyclotomic extension
  (Milne, Theorem I.4.16), applied to the finite cyclic extension of $\mathbb{Q}$ cut out by the open kernel of $\chi$;
- the inertia group of a prime $p \mid m$ in $\operatorname{Gal}(\mathbb{Q}(\mu_m)/\mathbb{Q}) \cong (\mathbb{Z}/m\mathbb{Z})^*$, the factor
  $(\mathbb{Z}/p^a\mathbb{Z})^*$ for $p^a$ the exact power of $p$ dividing $m$, so that a subfield of $\mathbb{Q}(\mu_m)$ unramified outside
  $N$ lies in $\mathbb{Q}(\mu_M)$, with $M$ the largest divisor of $m$ whose prime factors divide $N$;
- the inertia subgroup in $G$ of a valuation subring $A$ of $\overline{\mathbb{Q}}$ lying over a prime $p$ is contained in the
  inertia group of its centre $\{x \in \overline{\mathbb{Z}} : v_A(x) < 1\}$, a maximal ideal of the integral closure
  $\overline{\mathbb{Z}}$ of $\mathbb{Z}$ in $\overline{\mathbb{Q}}$ lying over $p$, so that a character unramified at $p$ in the
  sense of [Dirichlet characters as characters of Gal(Q̄/Q)](../../../cyclotomic-character/dirichlet-character-comp-kappa.md)
  is trivial on the inertia subgroup of $A$ that
  [Exists is Maximal inertia eq map restrict Normal Hom](../../../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-the-cyclotomic-character/exists-is-maximal-inertia-eq-map-restric.md)
  restricts. None of the sources below states this step.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.7, p. 526, where the two characters of a reducible
  representation would correspond to characters $\chi_1$ and $\chi_2$ unramified outside $N$; Remarque 4.4, p. 514, where a
  Dirichlet character mod $N$ is identified with the character of $G$ that corresponds to it by class field theory, its
  composite with the action of $G$ on the $N$-th roots of unity.
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Theorem I.4.16, p. 49: each abelian extension of $\mathbb{Q}$ lies in a cyclotomic extension.
