# Square-integrable K-finite and Z-finite functions are automorphic forms

The decomposition of the cuspidal spectrum uses the following regularity result on arithmetic quotients.
Let $\mathbf{G}$ be a reductive group over a number field $k$, $G = G_\infty^1$ the subgroup of $\mathbf{G}(k \otimes_{\mathbb{Q}} \mathbb{R})$ on which
$\prod_{v \mid \infty} \lvert \chi(g_v) \rvert_v = 1$ for every $k$-rational character $\chi$, and $\Gamma = \mathbf{G}(k) \cap g L g^{-1}$ for a compact open subgroup
$L$ of $\mathbf{G}(\mathbb{A}_f)$ and $g \in \mathbf{G}(\mathbb{A}_f)$, a congruence subgroup, so that $\Gamma \backslash G$ has finite volume; let $K$ be a maximal
compact subgroup of $G$ and $\mathcal{Z}$ the centre of the enveloping algebra. For a fixed $L$,
$\mathbf{G}(k) \backslash \mathbf{G}(\mathbb{A})^1 / L$ is the finite union of the quotients $\Gamma_i \backslash G$ for representatives $g_i$, so the
statements below also hold for functions on $\mathbf{G}(k) \backslash \mathbf{G}(\mathbb{A})^1$ invariant under $L$. Borel proves them for every
arithmetic subgroup; the restriction to congruence subgroups is that of the adelic convolution identity linked below.

Here $\mathbb{A}$ and $\mathbb{A}_f$ are the adeles and finite adeles of $k$. The subscript $v$ denotes a local component,
and the superscript $1$ on the adelic group uses the same character condition over all places. The $g_i$ represent
$\mathbf{G}(k) \backslash \mathbf{G}(\mathbb{A}_f) / L$, and $\Gamma_i = \mathbf{G}(k) \cap g_i L g_i^{-1}$.

The enveloping algebra is that of the complexification of the real Lie algebra $\mathfrak{g}$ of $G$.
The centre of $\mathfrak{g}$ need not vanish: the norm-one torus of a real quadratic field has a positive-dimensional
real Lie algebra, all central, and an arithmetic quotient of finite volume.
The right $K$-translates of a $K$-finite class span a finite-dimensional complex vector space.
Moderate growth means a polynomial bound in the two-sided height on the group, and $\mathcal{Z}$-finiteness is the
distributional annihilation condition below.

- **Regularity.** Let $f$ be a class in $L^p(\Gamma \backslash G)$ for some $p \ge 1$ that is $K$-finite and is annihilated, in the
  sense of distributions, by an ideal of finite codimension of $\mathcal{Z}$. Then $f$ has a unique representative that is
  smooth and of moderate growth, and this representative is an
  [automorphic form](automorphic-forms-and-automorphic-representations.md). Other representatives need not be smooth, since a
  class does not see the values of a function on a null set.
- **Discrete spectrum.** In particular every $K$-finite, $\mathcal{Z}$-finite class in $L^2(\Gamma \backslash G)$ has a unique
  smooth representative of moderate growth, which is an automorphic form.

## Depends on

- [Automorphic forms, cusp forms and automorphic representations](automorphic-forms-and-automorphic-representations.md)
- [Siegel sets and reduction theory for adelic groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/reduction-theory-for-adelic-groups.md)
- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md)
- [Integration over quotients of locally compact groups](../../../MeasureTheory/haar-measure/integration-over-quotients-of-locally-compact-groups.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md)
- [Universal enveloping algebra of a Lie algebra](../../../Algebra/nonassociative-algebras/universal-enveloping-algebra.md)
- [Vector-valued integrals and distributions on Lie groups](../../lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md)

## Proof depends on

- [Product formula for principal ideles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/adelic-norm-principal-embedding.md)
- [Adelic points of reductive groups: the norm-one subgroup and maximal compact subgroups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adelic-points-of-reductive-groups.md)
- [Siegel sets and reduction theory for adelic groups](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/reduction-theory-for-adelic-groups.md)
- [Inclusion between Lebesgue spaces of a probability measure](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/lp-inclusion.md)
- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)
- [Analytic elliptic regularity](../../../Analysis/partial-differential-equations/elliptic-equations/analytic-regularity-for-elliptic-operators/distributional-regularity-and-invariant-operators.md), for the real analyticity of a class annihilated by a nonconstant polynomial in the elliptic operator $\Omega + \sum_j Z_j^2$
- [Vanishing after every compactly supported smooth test](../../../Analysis/distributions/smooth-tests-detect-almost-everywhere-vanishing/vanishing-after-every-compactly-supported-smooth.md)
- [Harish-Chandra's convolution identity and uniform moderate growth](harish-chandra-convolution-identity.md)
- [Integration over quotients of locally compact groups](../../../MeasureTheory/haar-measure/integration-over-quotients-of-locally-compact-groups.md)

## Sources

- A. Borel, "Automorphic forms on reductive groups", lecture notes (Park City),
  <http://homepages.math.uic.edu/~rtakloo/papers/borel/borel3.pdf>: §3.1, p. 2 ((A1)–(A4), with $\mathcal{Z}$-finiteness in the
  sense of distributions for a function that is not smooth), §4.1, p. 4 (analyticity, by a regularity theorem, from an
  annihilating polynomial in $\Omega$, with $\Omega$ built from the Killing form, for semisimple $\mathfrak{g}$; the central squares are this
  page's extension), §4.2 (the convolution identity, after Harish-Chandra), §4.4 and Lemma 4.5, pp. 5–6 (the
  counting estimates and the bound for $u \star \alpha$), Proposition 4.1, p. 6 (on a finite-volume quotient, a function satisfying
  (A1)–(A3) that lies in some $L^p$ has moderate growth, hence is an automorphic form), and "Discrete spectrum
  and L²-automorphic forms", pp. 27–28 (the $K$-finite, $\mathcal{Z}(\mathfrak{g})$-finite elements of $L^2(\Gamma \backslash G)$ are
  automorphic forms).
