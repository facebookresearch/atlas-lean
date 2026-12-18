# Eventual degree bounds for the index of reducibility

Let $(R,\mathfrak m)$ be a commutative Noetherian local domain and let $0\ne I\subsetneq R$ be an ideal. All powers below are ordinary ideal powers, with $I^0=R$.

- For a proper ideal $J$, write $J$ as an intersection of irreducible ideals without any redundant factor. The **index of reducibility** $\operatorname{ir}_R(J)$ counts the factors. Noether's theorem, as recalled in Definition 2.1, makes the count independent of this choice.
- The **big height** $\operatorname{bight}(I)$ is the largest height of a prime minimal over $I$; primes that are merely associated to $R/I$ but not minimal over $I$ do not enter this maximum.
- The **analytic spread** $\ell(I)$ is the Krull dimension of the graded $R/\mathfrak m$-algebra $\bigoplus_{j\ge0} I^j/\mathfrak m I^j$, the special fiber of the Rees algebra of $I$.

**Theorem (Cuong–Quy–Truong, Theorem 4.1, local domain case with $M=R$).** There are a polynomial $P\in\mathbb Q[T]$ and an integer $n_0\ge1$ such that $\operatorname{ir}_R(I^n)=P(n)$ for every integer $n\ge n_0$. Its degree satisfies

$$
\operatorname{bight}(I)-1\ \le\ \deg P\ \le\ \ell(I)-1.
$$

## Expansion

A good expansion of this node links each result it uses:

- the index of reducibility, with Noether's theorem that it is well defined;
- big height;
- analytic spread, through the special fiber (fiber cone);
- eventual stability of the associated primes of $R/I^n$ (Brodmann);
- the formula of the index as a sum of local socle dimensions (Lemma 2.3);
- the eventual polynomiality of socle dimensions and its degree bound (Lemma 4.2(i)), with the inequality $\ell(IR_{\mathfrak p})\le\ell(I)$;
- the $\mathfrak m$-primary case (Lemma 4.2(ii)).

## Depends on

- Use [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../../Algebra/rings-and-fields/domain.md), [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md) and [Local ring](../../../../local-rings/local-rings-and-residue-fields/local-ring.md) for the three ring hypotheses.
- Start with an [Ideal of a ring](../../ideal.md); iteration of the product in [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md) defines the powers whose indices are counted.
- [Irreducible ideals under intersection](../../../../noetherian-and-artinian-rings/primary-decomposition/irreducible-ideal.md) defines the factors, and [Decomposition into irreducible ideals in a Noetherian ring](../../../../noetherian-and-artinian-rings/primary-decomposition/irreducible-decomposition.md) gives a finite intersection from which redundant terms can be removed.
- Use [Height of a prime ideal](../../../../local-rings/krull-dimension/height-of-prime-ideal.md) for the lower bound. For the upper bound the degree-zero field is the [Residue field of a local ring](../../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md), and the dimension is [Krull dimension of a commutative semiring](../../../../local-rings/krull-dimension/krull-dimension.md) applied to the special fiber.

## Proof depends on

- Brodmann's stability result, as used in §4, gives a single finite set of associated primes of $R/I^n$ for all sufficiently large $n$; for each $n$ that set is finite by [A finitely generated module over a Noetherian ring has only finitely many associated primes](../../../../noetherian-and-artinian-rings/associated-primes-of-modules/associated-primes-finite.md).
- Lemma 2.3 expresses the index as a sum over those primes $\mathfrak p$, with each term the residue-field dimension of the socle of $(R/I^n)_{\mathfrak p}$, the subspace killed by $\mathfrak p R_{\mathfrak p}$.
- Lemma 4.2(i), using the [Hilbert polynomial of a finitely generated graded module](../../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md), gives eventual polynomials for these local terms with degrees at most the corresponding local analytic spreads minus one, hence at most $\ell(I)-1$.
- Each prime minimal over $I$ is associated to $R/I^n$ by [Minimal primes over the annihilator of a finitely generated module over a Noetherian ring are associated primes](../../../../noetherian-and-artinian-rings/associated-primes-of-modules/minimal-primes-associated.md), so it appears in the sum. At each such prime, the localized ideal is primary for the maximal ideal of $R_{\mathfrak p}$, so Lemma 4.2(ii) gives a contribution of degree $\operatorname{ht}(\mathfrak p)-1$, which yields the lower bound since all contributions are eventually nonnegative.

## Related results

- [Analytic spread as the dimension of the fiber cone](https://github.com/facebookresearch/atlas-lean/blob/cffbd5df087b91b42ec594e3dbb5d6f9b593ddde/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/fiber-cones-and-analytic-spread/analytic-spread.md) describes the invariant used for the upper degree bound.
- [An odd-cycle test for an embedded associated prime](https://github.com/facebookresearch/atlas-lean/blob/eb9686201990662c4882afc2c7cd1a1134f8265b/graph/roadmap/RingTheory/noetherian-and-artinian-rings/primary-decomposition/odd-cycles-and-embedded-primes/odd-cycle-test-for-an-embedded-prime.md) detects embedded primes for powers of an edge ideal; such primes can contribute to the socle sum but not to the big height.
- [The absorption index of an extended ideal](https://github.com/facebookresearch/atlas-lean/blob/08c628dc3d70ff9615f766bdfe041118ec68fa09/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/absorption-indices-in-content-algebras/absorption-index-of-an-extended-ideal.md) concerns a different index: absorption tests products of elements for ideal membership rather than counting irreducible factors of an intersection.

## Sources

- N. T. Cuong, P. H. Quy and H. L. Truong, [*On the index of reducibility in Noetherian modules*](https://doi.org/10.1016/j.jpaa.2015.02.029), *Journal of Pure and Applied Algebra* **219** (2015), no. 10, 4510–4520; Zbl 1329.13005. Locators for [arXiv:1405.1136v2](https://arxiv.org/abs/1405.1136v2): Definition 2.1 on p. 2; Remark 2.2 and Lemma 2.3 on pp. 3–4; §4 conventions and Theorem 4.1 on p. 7; Lemma 4.2 and the proof of Theorem 4.1 on pp. 7–9.
