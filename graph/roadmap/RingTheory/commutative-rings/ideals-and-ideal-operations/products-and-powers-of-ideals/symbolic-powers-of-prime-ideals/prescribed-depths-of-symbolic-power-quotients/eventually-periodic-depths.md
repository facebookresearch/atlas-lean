# Realizing positive eventually periodic depths of symbolic power quotients

**Theorem (Nguyen–Trung, 6.1).** Fix a field $k$ and a sequence $\varphi(1),\varphi(2),\ldots$ of positive integers. Suppose there are integers $N,p\ge 1$ such that $\varphi(t+p)=\varphi(t)$ whenever $t\ge N$. Then there exist a purely transcendental extension $K/k$, a standard graded polynomial ring $R=K[x_1,\ldots,x_r]$, and a homogeneous ideal $I\subsetneq R$ such that, for $\mathfrak m=(x_1,\ldots,x_r)$,

$$
\operatorname{depth}_{\mathfrak m}(R/I^{(t)})=\varphi(t)\qquad\text{for every integer }t\ge 1.
$$

Here $I^{(t)}$ is formed from a minimal primary decomposition of the ordinary power $I^t$: intersect just the components whose radicals are minimal primes over $I$. The depth is taken on the quotient module at the homogeneous maximal ideal. The same $K,R,I$ realize the initial values and the periodic tail. The conclusion requires neither a prime ideal nor a monomial ideal as witness.

## Depends on

- [Eventually periodic sequences](../../../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-eventually-periodic.md) gives the periodic-tail condition, here with indices starting at $1$.
- The given [Field](../../../../../../Algebra/rings-and-fields/field.md) need not be infinite; a [Purely transcendental extension](../../../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/purely-transcendental-extension.md) allows rational functions in algebraically independent parameters as coefficients.
- In the [Standard Graded Presentation](../../../../../syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/finite-degree-one-presentations-of-graded-algebr/standard-graded-presentation.md) used here, $R$ is a polynomial ring with $\deg x_i=1$; [Homogeneous generators characterize homogeneous ideals](../../../../homogeneous-ideals-and-their-radicals/characterization-by-homogeneous-generators.md) explains the condition on $I$.
- Take $I^t$ using the ideal product in [Sum, intersection and product of two ideals](../../../operations-on-ideals/sum-intersection-product-of-ideals.md); the [Second uniqueness theorem for isolated primary components](../../../../../noetherian-and-artinian-rings/primary-decomposition/second-uniqueness.md) identifies the component for each minimal prime $P$ as $I^tR_P\cap R$, even when $I$ is not radical.
- The [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../../../../../noetherian-and-artinian-rings/hilbert-basis-theorem.md) makes $R$ Noetherian, so the [Lasker–Noether theorem: primary decomposition in a Noetherian module](../../../../../noetherian-and-artinian-rings/lasker-noether-theorem.md) gives a minimal primary decomposition of $I^t$.
- Form $R/I^{(t)}$ as in [Quotient ring of a commutative ring by an ideal](../../../quotient-ring.md), then apply [Depth of a module over a local ring](../../../../../local-rings/depth-and-regular-sequences/local-depth.md) to $(R/I^{(t)})_{\mathfrak m}$ over $R_{\mathfrak m}$.

## Proof depends on

- Section 4 supplies basic symbolic depth functions taking values $1$ and $2$: a step from $1$ to $2$, a single $2$, and the constant $1$ or a $2$ repeated in one residue class of a period (types A, B and C).
- Corollary 5.4 cuts by a generic linear form over a purely transcendental extension when a realized function $a$ satisfies $a(t)\ge2$ everywhere; [Depth drops by one modulo a nonzerodivisor](../../../../../local-rings/depth-and-regular-sequences/depth-quot-smul-top.md) gives the new value $a(t)-1$ on the resulting symbolic power quotients.
- For realized functions $a,b$ over a common field, Corollary 5.5 uses a product of ideals in disjoint variables and two generic linear cuts to realize $a(t)+b(t)-1$ after purely transcendental extension.
- Lemma 6.2 assembles every prescribed positive eventually periodic function from finitely many of the basic functions by those two operations, with subtraction performed only when every value is at least $2$.

## Expansion

Formalize the minimal-prime convention for $I^{(t)}$ and the two operations on depth functions, keeping the field extension and the ideal fixed across the entire sequence in the conclusion.

## Related results

- [Realizing an eventually constant sequence as the depths of power quotients](https://github.com/facebookresearch/atlas-lean/blob/04c50ab2d46b7b010347d819139723f25888523d/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/prescribing-the-depths-of-ordinary-ideal-powers/depth-sequence-of-power-quotients.md) concerns ordinary powers, nonnegative eventually constant values, and a monomial ideal over the given field.

## Sources

- Hop Dang Nguyen and Ngo Viet Trung, *Depth functions of symbolic powers of homogeneous ideals*, *Inventiones Mathematicae* **218** (2019), 779–827, DOI `10.1007/s00222-019-00897-y`. Locators for [arXiv:1907.06468v2](https://arxiv.org/abs/1907.06468v2), using the original article's printed page numbers after the prefixed corrigendum: convention p. 1; statement in the introduction p. 5; basic functions §4; Corollaries 5.4–5.5 p. 34; Theorem 6.1 and Lemma 6.2 pp. 36–38.
