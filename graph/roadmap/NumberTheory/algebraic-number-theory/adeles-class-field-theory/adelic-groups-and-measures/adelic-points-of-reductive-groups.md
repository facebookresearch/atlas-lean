# Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups

This node is still to be broken down. It covers the structure of the adelic points of a reductive group that the
automorphic pages use beside reduction theory. Let $k$ be a number field, $\mathbf{G}$ a connected reductive group over
$k$, $\mathbf{P} = \mathbf{M}\mathbf{N}$ a parabolic $k$-subgroup with Levi factor $\mathbf{M}$, and $G(\mathbb{A})^1$,
$A_G$ and $H_G$ as in [reduction theory](reduction-theory-for-adelic-groups.md).

Write $\mathbb{A}$ for the adele ring of $k$, $k_v$ for the completion at a place $v$, and $G$, $P$, $M$, $N$
for the groups of points of the corresponding algebraic groups, with $\mathbf{N}$ the unipotent radical of $\mathbf{P}$.
For $L=G$ or $M$, let $X_k(L)$ be the group of algebraic characters of $\mathbf{L}$ defined over $k$ and put
$\mathfrak{a}_L=\operatorname{Hom}(X_k(L),\mathbb{R})$. For $x\in L(\mathbb{A})$ and $\chi\in X_k(L)$,
$H_L(x)(\chi)=\log |\chi(x)|_{\mathbb{A}}$ with the [adelic norm](../adeles-and-ideles/adelic-norm.md),
and $L(\mathbb{A})^1=\ker H_L$. Use the same convention for $A_M$ as for $A_G$ below;
the superscript $0$ on real points denotes the identity component.

- **The norm-one subgroup.** Here $A_G$ is the maximal $\mathbb{Q}$-split torus in the centre of the restriction of
  scalars of $\mathbf{G}$ to $\mathbb{Q}$, embedded in $G(\mathbb{A})$ through the archimedean places. $G(\mathbb{A})$ is the
  direct product of $G(\mathbb{A})^1$ and $A_G(\mathbb{R})^0$, and $H_G$ restricts to an isomorphism of $A_G(\mathbb{R})^0$ onto
  $\mathfrak{a}_G$; likewise $M(\mathbb{A}) = M(\mathbb{A})^1 \times A_M(\mathbb{R})^0$.
- **Good maximal compact subgroups.** At each finite place $v$ where $\mathbf{G}$ is unramified, so at almost all finite
  places, $G(k_v)$ has hyperspecial maximal compact subgroups, and there is a maximal compact subgroup
  $K = \prod_v K_v$ of $G(\mathbb{A})$, hyperspecial at almost all finite places, with $G(\mathbb{A}) = P(\mathbb{A})K$; then
  $G(\mathbb{A}) = N(\mathbb{A}) M(\mathbb{A})^1 A_M(\mathbb{R})^0 K$.
- **Finiteness.** For every maximal compact subgroup $K$ of $G(\mathbb{A})$ the double coset space
  $P(\mathbb{A}) \backslash G(\mathbb{A}) / K$ is finite.

## Expansion

The remaining inputs are the character pairing identifying $A_L(\mathbb{R})^0$ with $\mathfrak{a}_L$ under $H_L$,
the restricted-product descriptions of $G(\mathbb{A})$ and $P(\mathbb{A})$ with compatible integral models,
good reduction at almost all finite places, and the existence of maximal compact subgroups in good
position, hyperspecial at unramified finite places and equal to the integral subgroups outside a finite set.

## Depends on

- [Siegel sets and reduction theory for adelic groups](reduction-theory-for-adelic-groups.md)
- [Adelic norm](../adeles-and-ideles/adelic-norm.md)
- [Linear algebraic groups over local fields and their groups of rational points](../../../../RepresentationTheory/reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md)
- [Weil restriction along a finite free extension](../../../../RingTheory/algebras-and-differentials/tensor-products-and-base-change-of-algebras/exists-weil-restriction-points-equiv.md)
- [Parabolic subgroups over a field](../../../../GroupTheory/linear-groups/parabolic-k-subgroup.md)
- [Levi decompositions of parabolic subgroups](../../../../GroupTheory/linear-groups/parabolic-levi-decomposition.md)
- [Iwasawa decomposition and Haar integration for p-adic reductive groups](../../../../RepresentationTheory/reductive-groups-over-local-fields/reductive-structure-and-satake-theory/p-adic-iwasawa-decomposition.md), for the unramified and hyperspecial conventions
- [The set of two-sided translates of an element](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/double-cosets/the-set-of-two-sided-translates-of-an-element.md)

## Proof depends on

- [The kernel of a homomorphism from a group is a normal subgroup](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md)
- [Recognition of a group as the direct product of two normal subgroups](../../../../GroupTheory/group-basics/products-and-standard-examples/internal-direct-product-criterion.md)
- [Parabolic subgroups and the rational Bruhat decomposition of reductive groups](../../../../GroupTheory/linear-groups/parabolic-subgroups-and-rational-bruhat-decomposition.md)
- [Iwasawa and Langlands decompositions of real reductive groups](../../../../RepresentationTheory/reductive-groups-over-local-fields/representations-of-real-reductive-groups/iwasawa-and-langlands-decompositions.md)
- [Iwasawa decomposition and Haar integration for p-adic reductive groups](../../../../RepresentationTheory/reductive-groups-over-local-fields/reductive-structure-and-satake-theory/p-adic-iwasawa-decomposition.md)
- [Parabolic subgroups, Bruhat–Tits buildings and Moy–Prasad filtrations](../../../../RepresentationTheory/reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/parabolic-subgroups-buildings-and-moy-prasad-filtrations.md), for compactness of the local flag spaces
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Coinduced topology and the quotient topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Maximal compact subgroups of a restricted product](maximal-compact-subgroups-of-a-restricted-product.md)
- [Double cosets in a restricted product](double-cosets-in-a-restricted-product.md)

## Sources

- J. Arthur, "An introduction to the trace formula", in *Harmonic Analysis, the Trace Formula, and
  Shimura Varieties*, Clay Math. Proc. 4, American Mathematical Society, 2005, 1–263,
  <https://www.claymath.org/library/proceedings/cmip04c.pdf>: §3, p. 16 ($A_G$, $\mathfrak{a}_G$, $H_G$, and $G(\mathbb{A})$ as the direct product of $G(\mathbb{A})^1$ and
  $A_G(\mathbb{R})^0$), §4, p. 24 ($K = \prod_v K_v$ with $G(\mathbb{A}) = P_0(\mathbb{A})K$, citing Tits, (3.3.2) and (3.9);
  $G(\mathbb{A}) = N_P(\mathbb{A}) M_P(\mathbb{A})^1 A_P(\mathbb{R})^0 K$), and §26, p. 181 (at a place where $G$ is unramified, a
  hyperspecial maximal compact subgroup $K_v$ in the apartment of a maximal torus, after Tits).
- R. P. Langlands, "On the notion of an automorphic representation", Proc. Sympos. Pure Math. 33, Part 1, 1979,
  203–207, <https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/notion-ps.pdf>: pp. 3–4 (coset
  representatives $\{g_i\}$ for $P(\mathbb{A}) \backslash G(\mathbb{A}) / K$, finitely many, for a maximal compact $K$).
- J. Tits, "Reductive groups over local fields", Proc. Sympos. Pure Math. 33, Part 1, 1979, 29–69, §3, as cited by
  Arthur.
