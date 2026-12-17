# Characters of Gal(Q̄/Q) of finite order unramified outside N come from Dirichlet characters

Let $N \ge 1$, let $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$, and let $\chi \colon G \to \mathbb{C}^*$ be a linear representation of
degree $1$, continuous for the discrete topology of $\mathbb{C}$, unramified at every prime $p \nmid N$. Then there are an
integer $M \ge 1$ whose prime factors divide $N$ and a Dirichlet character $\psi$ mod $M$ such that $\chi = \psi \circ \kappa_M$,
with $\kappa_M \colon G \to (\mathbb{Z}/M\mathbb{Z})^*$ as on
[Dirichlet characters as characters of Gal(Q̄/Q)](../../../../l-adic-representations/cyclotomic-character/dirichlet-character-comp-kappa.md);
in particular

$$F_{\chi,p} = \chi(\mathrm{Frob}_p) = \psi(p) \qquad \text{for every prime } p \nmid N,$$

with the character of $G$ in the middle and the Dirichlet character on the right.

This is the identification Deligne and Serre make in §8.7, where the two characters of a reducible representation
"correspondraient à des caractères $\chi_1$ et $\chi_2$, non ramifiés en dehors de N"; in Remarque 4.4 they attribute it to
class field theory.

## Depends on

- [Dirichlet characters as characters of Gal(Q̄/Q)](../../../../l-adic-representations/cyclotomic-character/dirichlet-character-comp-kappa.md), for $\kappa_M$ and the values at the Frobenius substitutions

## Expansion

This node is still to be broken down. A good expansion states and links:

- [the Kronecker–Weber theorem](../../../../../cyclotomic-fields/subfields-of-cyclotomic-fields/kronecker-weber-theorem.md): every abelian extension of $\mathbb{Q}$ is contained in a cyclotomic extension
  (Milne, Theorem I.4.16), applied to the finite cyclic extension of $\mathbb{Q}$ cut out by the open kernel of $\chi$;
- the inertia group of a prime $p \mid m$ in $\operatorname{Gal}(\mathbb{Q}(\mu_m)/\mathbb{Q}) \cong (\mathbb{Z}/m\mathbb{Z})^*$, the factor
  $(\mathbb{Z}/p^a\mathbb{Z})^*$ for $p^a$ the exact power of $p$ dividing $m$, so that a subfield of $\mathbb{Q}(\mu_m)$ unramified outside
  $N$ lies in $\mathbb{Q}(\mu_M)$, with $M$ the largest divisor of $m$ whose prime factors divide $N$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.7, p. 526 ("celles-ci correspondraient à des
  caractères $\chi_1$ et $\chi_2$, non ramifiés en dehors de N"); Remarque 4.4, p. 514 ("par la théorie du corps de
  classes").
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Theorem I.4.16, p. 49 ("Every abelian extension of Q is contained in a cyclotomic extension").
