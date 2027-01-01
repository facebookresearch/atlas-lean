# Iwasawa and Langlands decompositions of real reductive groups

This node is still to be broken down. It covers the structure of the real points of reductive groups that
reduction theory, the principal series and the automorphic pages use. Let $\mathbf{G}$ be a connected
reductive group over $\mathbb{R}$, $G = \mathbf{G}(\mathbb{R})$, and $K$ a maximal compact subgroup of $G$, with
Cartan involution $\theta$ and Cartan decomposition $\mathfrak{g} = \mathfrak{k} \oplus \mathfrak{p}$.

- **Iwasawa decomposition.** For a maximal abelian subspace $\mathfrak{a} \subseteq \mathfrak{p}$, an ordering of the
  roots of $\mathfrak{a}$ in $\mathfrak{g}$ and $\mathfrak{n}$ the sum of the positive root spaces, with $A = \exp \mathfrak{a}$ and
  $N = \exp \mathfrak{n}$, the multiplication map $K \times A \times N \to G$ is a homeomorphism (a diffeomorphism).
  $AN$ is the identity component of the real points of a maximal $\mathbb{R}$-trigonalizable subgroup, and for
  every parabolic $\mathbb{R}$-subgroup $\mathbf{P}$ of $\mathbf{G}$, $G = \mathbf{P}(\mathbb{R}) K$.
- **Langlands decompositions.** Let $P_{\min} = MAN$ be the minimal parabolic subgroup containing $AN$, with
  $M = Z_K(\mathfrak{a})$. Each parabolic subgroup $P \supseteq P_{\min}$ corresponds to a subset $F$ of the simple roots
  of $\mathfrak{a}$ in $\mathfrak{n}$ and has a Langlands decomposition $P = N_P A_P M_P$, with $N_P$ its unipotent radical,
  $A_P = \{a \in A : a^\alpha = 1 \text{ for all } \alpha \in F\}$, $M_P A_P = Z_G(A_P)$ and $K \cap P = K \cap M_P$;
  every parabolic subgroup of $G$ is conjugate to one of these.
- **Cartan subalgebras.** Every Cartan subalgebra of $\mathfrak{g}$ is conjugate under $G$ to a $\theta$-stable one
  $\mathfrak{h} = (\mathfrak{h} \cap \mathfrak{k}) \oplus (\mathfrak{h} \cap \mathfrak{p})$; any two maximally split, and any two
  maximally compact, $\theta$-stable Cartan subalgebras are conjugate under $K$. A Cartan subgroup is the
  centralizer in $G$ of a Cartan subalgebra.

## Expansion

The following steps still need sources and separate statements:

- Establish $G=\mathbf P(\mathbb R)K$ for every real parabolic $\mathbf P$ and every maximal compact $K$.
  Distinguish this from the compact model for the associated minimal parabolic and from the adelic
  formula for a suitably chosen compact subgroup.
- Relate the Lie group and algebraic descriptions: identify the associated
  minimal parabolic, relate $Z_K(A)$ to $Z_K(\mathfrak a)$, identify $N_P$ with the unipotent radical and
  establish $K\cap P=K\cap M_P$ for all standard $P$. Maximal compactness of $K\cap M_P$ in $M_P$ alone
  is not the intersection statement.
- Supply the reduction from reductive groups to the semisimple case via the connected centre, derived
  group and component group, in particular for the algebraic description of $AN$ and for Cartan
  conjugacy. Specify the class of subgroups in the maximality assertion for $AN$: the compact quotient
  criterion in Borel and Tits, Proposition 9.3, concerns connected trigonalizable subgroups. Include
  the centralizer definition of a Cartan subgroup.
- State the conjugacy of Cartan subalgebras of a real semisimple Lie algebra under the adjoint group:
  every Cartan subalgebra is conjugate to a $\theta$-stable one, and the maximally split and the maximally
  compact $\theta$-stable ones are each unique up to conjugacy under $K$, from a usable source at a precise locator.
- Treat connected semisimple Lie groups with finite centre that are not linear. Specify the cover of the
  identity component of the adjoint real group, the lifting of the decompositions and the position of the
  kernel in $K$ and $M$.

## Depends on

- [Linear algebraic groups over local fields and their groups of rational points](../linear-algebraic-groups-over-local-fields.md), for the setting
- [Parabolic subgroups and the rational Bruhat decomposition of reductive groups](../../../GroupTheory/linear-groups/parabolic-subgroups-and-rational-bruhat-decomposition.md), for parabolic
  $\mathbb{R}$-subgroups and their Levi factors
- [Lie groups: the exponential map, closed subgroups and maximal compact subgroups](../../lie-and-topological-representations/lie-groups-exponential-map-and-maximal-compact-subgroups.md), for $K$ and the
  Cartan decomposition
- [Relative roots, root space decompositions and root subgroups of reductive groups](../../../GroupTheory/linear-groups/relative-root-systems-and-root-subgroups.md), for the restricted roots of $\mathfrak{a}$ in $\mathfrak{g}$ and their root spaces, the relative roots of the maximal $\mathbb{R}$-split torus whose real points contain $A$
- [Cartan subalgebra](../../../Algebra/nonassociative-algebras/cartan-subalgebra.md), for the general Lie algebra notion
- [Standard parabolic subgroups](../../../GroupTheory/linear-groups/standard-parabolic-k-subgroup.md), for the choice of a minimal parabolic
- [Levi decompositions of parabolic subgroups](../../../GroupTheory/linear-groups/parabolic-levi-decomposition.md), for the algebraic Levi factor and unipotent radical

## Proof depends on

- [Iwasawa decomposition of real reductive Lie groups](real-iwasawa-decomposition.md), for the diffeomorphism under the finite-kernel hypothesis and the algebraic description of $AN$ in the semisimple case
- [Compact model of the minimal parabolic quotient](minimal-parabolic-compact-quotient.md), for $P_{\min}\backslash G$ and $K\cap P_{\min}$
- [Langlands factors of standard real parabolic subgroups](langlands-factors-of-standard-parabolics.md), for the split components, centralizers and compact subgroups of $M_P$
- [Parabolic subgroups and the rational Bruhat decomposition of reductive groups](../../../GroupTheory/linear-groups/parabolic-subgroups-and-rational-bruhat-decomposition.md), for conjugacy over $\mathbb R$ to a standard parabolic
- [Maximal compact preimage under a finite Lie group cover](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/maximal-compact-preimage-under-a-finite-lie-cover.md), for the compact factor in the covering problem
- [Lie groups: the exponential map, closed subgroups and maximal compact subgroups](../../lie-and-topological-representations/lie-groups-exponential-map-and-maximal-compact-subgroups.md), for the conjugacy
  of maximal compact subgroups, including those of Lie groups with finitely many components
- [Finiteness of the connected components of real algebraic varieties and groups](../connected-components-of-real-algebraic-groups.md),
  for the components of $G$ in the reductive case

## Sources

- B. Krötz and H. Schlichtkrull, *Harmonic Analysis for Real Spherical Spaces*, Acta Math. Sinica (English Ser.) 34 (2018), 341–370, arXiv:1612.01841v2, pp. 14–15 and §5.1, pp. 17–18 (finite-kernel realization, $KAN$ and the product $KP_{\min}$).
- A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §§5.12–5.14, pp. 99–100 (standard parabolics and conjugacy), Proposition 9.3, pp. 126–127 and §14.7, pp. 147–148 (the connected trigonalizable subgroup in the semisimple case).
- P. Etingof, *Lie Groups and Lie Algebras*, lecture notes, arXiv:2201.09397v5 (2026), §44.6, Theorem 44.20(i)–(v), pp. 229–231 (split dimension and conjugacy), and §51.6, Theorem 51.14 and Exercise 51.15, p. 265 (real semisimple forms) (not read; unverified).
- J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J. Math. 199 (2014), 45–111, arXiv:0812.1684v3, §4, p. 22, §9.3, p. 39 and §12.1.3, p. 54 (the standard factors, maximal compactness in $M_P$ and the quotient by $P_{\min}$).
- A. Borel and J. Tits, "Groupes réductifs", Publ. Math. IHÉS 27 (1965), 55–150,
  <http://www.numdam.org/item?id=PMIHES_1965__27__55_0>: 14.7, pp. 147–148 (for $G$ semisimple over $\mathbb{R}$, the Cartan and Iwasawa decompositions,
  $(k, a, n) \mapsto kan$ a homeomorphism of $K \times A \times N$ onto $G_{\mathbb{R}}$, and $A \cdot N$ the identity component of
  the real points of a maximal $\mathbb{R}$-trigonalizable subgroup).
- P. Etingof, "Lie groups and Lie algebras", lecture notes, arXiv:2201.09397 (version 5), <https://arxiv.org/abs/2201.09397>: §44.6, Theorem 44.20 (θ-stable Cartan subalgebras of real semisimple Lie algebras: every Cartan
  subalgebra is conjugate to a θ-stable one, and the conjugacy of the maximally split and of the maximally compact
  ones), and §51, Theorem 51.14 and Exercise 51.15 (the Iwasawa decomposition and the minimal parabolic subalgebra
  $\mathfrak{m} \oplus \mathfrak{a} \oplus \mathfrak{n}$).
- J. Bernstein and B. Krötz, "Smooth Fréchet globalizations of Harish-Chandra modules", Israel J. Math. 199 (2014),
  45–111, arXiv:0812.1684 (version 3): §9.3 (a parabolic subgroup $P \supseteq P_{\min}$ with Langlands decomposition
  $P = N_P A_P M_P$, $M_P A_P = Z_G(A_P)$, the parametrization by subsets $F$ of the simple roots with
  $A_F = \{a \in A \mid a^\alpha = 1 \ (\alpha \in F)\}$, and $K_P = K \cap M_P$).
- J. Arthur, "An introduction to the trace formula", in *Harmonic Analysis, the Trace Formula, and
  Shimura Varieties*, Clay Math. Proc. 4, American Mathematical Society, 2005, 1–263,
  <https://www.claymath.org/library/proceedings/cmip04c.pdf>: §4, p. 24 ($G(\mathbb{A}) = P(\mathbb{A})K = N_P(\mathbb{A}) M_P(\mathbb{A}) K$ for a suitable maximal compact $K$,
  and the decomposition of $M_P(\mathbb{A})$, citing J. Tits, "Reductive groups over local fields", (3.3.2) and (3.9)).
