# Characters of Gal(Q̄/Q) with open kernel come from Dirichlet characters

Let $\overline{\mathbb{Q}}$ be an algebraic closure of $\mathbb{Q}$ and $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$, with its
Krull topology. Let $\chi \colon G \to \mathbb{C}^\times$ be a group homomorphism whose kernel is an open subgroup of $G$.
Then there are an integer $m \ge 1$ and a Dirichlet character $\psi$ mod $m$, with values in $\mathbb{C}$, such that $\chi$
is the [Galois character](galois-char.md) of $\psi$:

$$\chi(\sigma) = \psi(\kappa_m(\sigma)) \qquad \text{for every } \sigma \in G,$$

where $\kappa_m(\sigma) \in (\mathbb{Z}/m\mathbb{Z})^\times$ is the class $a$ with $\sigma(\zeta) = \zeta^a$ for every $m$-th root of
unity $\zeta \in \overline{\mathbb{Q}}$, the [cyclotomic character](../cyclotomic-character-and-tate-twists.md) of $\sigma$
reduced modulo $m$.

## Depends on

- [The Galois character of a Dirichlet character](galois-char.md), for the character $\sigma \mapsto \psi(\kappa_m(\sigma))$ of $G$
- [Cyclotomic character and Tate twists](../cyclotomic-character-and-tate-twists.md), for $\kappa_m$, the cyclotomic character modulo $m$

## Proof depends on

- [Kronecker–Weber theorem](../../cyclotomic-fields/subfields-of-cyclotomic-fields/kronecker-weber-theorem.md), for a cyclotomic field containing the fixed field of the kernel of $\chi$
- [The Galois group of a cyclotomic field over Q](../../cyclotomic-fields/galois-group-of-a-cyclotomic-field.md), for $\operatorname{Gal}(\mathbb{Q}(\mu_m)/\mathbb{Q}) \cong (\mathbb{Z}/m\mathbb{Z})^\times$
- [Kernel of a Galois representation as a fixing subgroup](../../../../FieldTheory/not-yet-classified/exists-intermediate-field-is-galois-fixi.md), for the finite Galois extension of $\mathbb{Q}$ whose fixing subgroup is the kernel of $\chi$

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>:
  Theorem 7.13(b), p. 98: a closed subgroup $H$ of $G$ is open if and only if $\Omega^H$ is of finite degree over $F$, and
  then $(G : H) = [\Omega^H : F]$; Theorem 7.13(d), p. 98: a closed subgroup $H$ of $G$ is normal if and only if $\Omega^H$ is
  Galois over $F$, and then $\operatorname{Gal}(\Omega^H/F) \simeq G/H$.
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Theorem I.4.16, p. 49: each abelian extension of $\mathbb{Q}$ lies in a cyclotomic extension.
