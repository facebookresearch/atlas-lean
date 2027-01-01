# Local existence theorem and the norm correspondence

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$. Fix an algebraic closure
$\overline K$. For a finite abelian extension $L/K$ in $\overline K$ write
$N_L=\mathrm{Nm}_{L/K}(L^\times)$ for its group of field norms.

Every open subgroup $H$ of finite index in $K^\times$ is $N_L$ for a unique such $L$. The map

$$L \longmapsto N_L$$

is an inclusion-reversing bijection from the finite abelian extensions of $K$ in $\overline K$
to the open subgroups of finite index in $K^\times$: for two such extensions $E,L$,

$$E \subseteq L \quad\Longleftrightarrow\quad N_L \subseteq N_E.$$

## Expansion

Separate the existence of an extension with prescribed norm group from the inclusion criterion
for norm groups of abelian extensions. The existence statement imposes no roots-of-unity
hypothesis on $K$.

## Depends on

- [The field of p-adic numbers](../p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Norm of an element of an algebra](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-norm.md)

## Proof depends on

- [The local fundamental class and Tate's isomorphism](local-fundamental-class.md), for the finite reciprocity isomorphisms
- [Restriction and Frobenius for the finite local Artin maps](finite-local-artin-maps.md), for compatibility with restriction
- [The order-reversing Galois correspondence](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)
- [Powers detected by cyclic norms over a local field](cyclic-norms-and-powers.md)
- [Local norm limitation theorem](local-norm-limitation.md)
- [Openness of finite-index subgroups of a local multiplicative group](open-finite-index-subgroups.md)
- [Composition of norms in a free algebra tower](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/norm-in-a-tower.md)

## Sources

Theorem I.1.4, Corollaries I.1.2 and I.1.5, Theorem III.5.1:

- J. S. Milne, *Class Field Theory*, version 4.03 (2020): Chapter I, Section 1 (Corollary 1.2, Lemma 1.3,
  Theorem 1.4, Corollary 1.5, 1.6, 1.7, Theorem 1.13); Chapter II, Remark 3.5 and Theorem 3.11 (Tate's
  theorem); Chapter III, Sections 1–5 (Propositions 1.1, 1.2 and 1.9, Theorem 2.1, Lemmas 2.4 and 2.5,
  Theorem 3.1, 3.3 with its footnote 3, Theorems 3.4 and 3.5, Proposition 3.6, Lemma 3.7, Propositions
  4.1 and 4.3, Theorem 4.4, Theorem 5.1); Section VIII.4 (the invariant map of $\mathbb{R}$).
