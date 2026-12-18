# Vanishing of quasimorphisms and second bounded cohomology on Z^2

Passing from $F_2$ to its abelianization $F_2^{\mathrm{ab}} \cong \mathbb{Z}^2$ (which is abelian and hence amenable) collapses the space of non-homomorphism homogeneous quasimorphisms to zero and yields $H^2_b(\mathbb{Z}^2, \mathbb{R}) = 0$.

**Lemma.** Let $\mathrm{ab} \colon F_2 \to F_2 / [F_2, F_2] \cong \mathbb{Z}^2$ be the abelianization of the free group $F_2 = \langle a, b \rangle$. Then:

1. $\mathbb{Z}^2$ is abelian and amenable, and every homogeneous quasimorphism on $\mathbb{Z}^2$ is a group homomorphism: $Q^h(\mathbb{Z}^2) = \mathrm{Hom}(\mathbb{Z}^2, \mathbb{R})$ (isomorphic to $\mathbb{R}^2$).
2. Every element of $[\mathbb{Z}^2, \mathbb{Z}^2] = \{0\}$ has $\mathrm{scl}_{\mathbb{Z}^2}(0) = 0$.
3. $H^n_b(\mathbb{Z}^2, \mathbb{R}) = 0$ for all $n \ge 1$; in particular, $H^2_b(\mathbb{Z}^2, \mathbb{R}) = 0$.

**Proof.** Because $\mathbb{Z}^2$ is abelian, every pair of elements commutes, so by the abelian specialization lemma $Q^h(\mathbb{Z}^2) = \mathrm{Hom}(\mathbb{Z}^2, \mathbb{R})$. Because every abelian group is amenable, the vanishing theorem for amenable groups gives $H^n_b(\mathbb{Z}^2, \mathbb{R}) = 0$ for all $n \ge 1$, in particular $H^2_b(\mathbb{Z}^2, \mathbb{R}) = 0$. Consequently, the degree-two exact sequence for $\mathbb{Z}^2$ degenerates to the identity on $\mathrm{Hom}(\mathbb{Z}^2, \mathbb{R})$, contrasting with $\dim_{\mathbb{R}} H^2_b(F_2, \mathbb{R}) = \infty$ on the non-amenable free group $F_2$.

## Depends on

- [Abelianization of a group](../../../commutators-and-engel-conditions/abelianization.md)
- [Abelian group](../../../group-basics/abelian-group.md)
- [Bounded cohomology of a discrete group](../foundations/bounded-cohomology-of-a-group.md)
- [Homogeneous quasimorphism](homogeneous-quasimorphism.md)

## Proof depends on

- [Conjugacy invariance and abelian additivity of homogeneous quasimorphisms](conjugacy-invariance-and-commutator-bounds.md)
- [Abelian groups admit left-invariant means](../../../../Geometry/geometric-group-theory/amenable-groups/invariant-means/abelian-groups-admit-invariant-means.md)
- [Vanishing of bounded cohomology for amenable groups](../foundations/vanishing-of-bounded-cohomology-for-amenable-groups.md)
- [Exact sequence relating quasimorphisms and second bounded cohomology](quasimorphisms-and-exact-bounded-cohomology-sequence.md)

## Sources

- Roberto Frigerio, *Bounded Cohomology of Discrete Groups*, Mathematical Surveys and Monographs, vol. 227, American Mathematical Society (2017), [DOI 10.1090/surv/227](https://doi.org/10.1090/surv/227); verified in [arXiv:1610.08339v2](https://arxiv.org/abs/1610.08339v2), Chapter 3, Corollary 3.7 and Chapter 2, Corollary 2.11.
- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Proposition 2.65.
