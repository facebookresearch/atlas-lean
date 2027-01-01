# Langlands–Shahidi method for meromorphic continuation of automorphic L-functions

For a Chevalley group $G$ over $\mathbb{Q}$, a maximal parabolic $P = MN$ and an unramified cuspidal representation $\pi$ of $M(\mathbb{A})$, the constant terms of Eisenstein series express the unramified intertwining operator as a ratio of partial $L$-functions $L^S(s, \pi, r_i)$ and, when $r$ has a single constituent $r_1$, give the meromorphic continuation of $L^S(s, \pi, r_1)$.

Let $G$ be a Chevalley group over $K = \mathbb{Q}$, and $P = MN$ a maximal parabolic subgroup with Levi subgroup $M$ and unipotent radical $N$. Let ${}^L M \subset {}^L P \subset {}^L G$ be the corresponding dual parabolic and Levi subgroups, and decompose the adjoint representation $r$ of ${}^L M$ on the Lie algebra ${}^L \mathfrak{n} = \mathrm{Lie}({}^L N)$ into irreducible constituents

$$r = \bigoplus_{i=1}^{m} r_i,$$

ordered by the eigenvalue $i \in \{1, \dots, m\}$ of the fundamental weight attached to $P$. Let $\pi = \bigotimes'_v \pi_v$ be a cuspidal automorphic representation of $M(\mathbb{A})$ that is unramified (has a spherical vector) at every place.

**Theorem (Langlands, *Euler Products*).**

1. **Constant-term ratio (Langlands).** For a finite set $S$ of places containing the archimedean place, the Gindikin–Karpelevich formula expresses the unramified intertwining operator on induced spherical vectors as the ratio

    $$\prod_{i=1}^{m} \frac{L^S(i s, \pi, r_i)}{L^S(1 + i s, \pi, r_i)},$$

    and, if $m = 1$, Langlands's meromorphic continuation of Eisenstein series implies that $L^S(s, \pi, r_1)$ extends meromorphically to $\mathbb{C}$.

## Expansion

1. Establish the decomposition of the adjoint action of ${}^L M$ on ${}^L\mathfrak n$ into irreducible constituents $r_1,\ldots,r_m$ for maximal parabolic subgroups.
2. Establish the Gindikin–Karpelevich formula for unramified intertwining operators.
3. Establish the Casselman–Shalika formula for unramified Whittaker functions.
4. For the finite-place split $G_2$ construction, use the [Whittaker functional](local-whittaker-functional.md), [stabilization of the local Whittaker integral](g2-whittaker-integral-stabilization.md), [meromorphic proportionality](g2-local-coefficient-proportionality.md), and [local coefficient](g2-shahidi-local-coefficient.md). The proportionality step takes the analytic and representation-theoretic inputs as hypotheses. Establish separately the absolute convergence and meromorphic continuation of the intertwining integral on flat sections (Shahidi 1978, Proposition 3.6); Whittaker equivariance, entirety, and nonvanishing of the stabilized source functional, with the corresponding equivariance and entirety for the primed functional (§3, Corollaries 3.3–3.5 and the primed construction); Whittaker multiplicity one for the induced representation (§3, p. 185); and generic nonvanishing of the primed functional composed with the intertwining operator (Theorem 5.5). The construction in the general local setting and multiplicativity of the local coefficients also remain separate steps.
5. Carry out induction on $m$ to separate the individual factors $L(s,\pi,r_i)$ and establish their meromorphic continuation and functional equations. Establish separately the nonvanishing of the generic $r_1$ factors on $\operatorname{Re}(s)=1$ using Shahidi (1981), §5.

## Depends on

- [Automorphic Langlands L-function attached to an L-group representation](automorphic-langlands-l-function.md), for the partial Langlands $L$-functions $L^S(s, \pi, r_i)$
- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md), for meromorphic continuation and functional equations of Eisenstein series

## Proof depends on

- [Eisenstein series and their meromorphic continuation](../automorphic-forms-on-reductive-groups/eisenstein-series.md), for constant terms and global functional equations of Eisenstein series
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for unramified intertwining calculations on spherical vectors

## Sources

- R. P. Langlands, *Euler Products*, Yale Mathematical Monographs 1, Yale University Press, 1971, §4–§6 ([IAS](https://publications.ias.edu/rpl/section/21)).
- F. Shahidi, "A proof of Langlands' conjecture on Plancherel measures; complementary series for p-adic groups", Ann. of Math. (2) 132 (1990), 273–330, Theorem 3.5 ([DOI](https://doi.org/10.2307/1971524)).
- F. Shahidi, "On certain L-functions", Amer. J. Math. 103 (1981), 297–355, §5, Theorem 5.2 ([DOI](https://doi.org/10.2307/2374219)).
- F. Shahidi, *Eisenstein Series and Automorphic L-Functions*, AMS Colloquium Publications 58, AMS, 2010, Chapters 4–6 ([DOI](https://doi.org/10.1090/coll/058)).
