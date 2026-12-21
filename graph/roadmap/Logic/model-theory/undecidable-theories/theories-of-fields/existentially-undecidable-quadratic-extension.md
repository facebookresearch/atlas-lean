# An existentially decidable field with an existentially undecidable quadratic extension

For every prime $p$ there is a field of characteristic $p$ whose existential theory in the language of rings is decidable, while some separable quadratic extension of it has undecidable existential theory; so existential decidability does not pass to finite extensions.

**Existential decidability.** A field $K$ is *existentially decidable* if its existential theory in the language of rings $\{+,-,\cdot,0,1\}$ (sentences $\exists \bar{x}\,\psi$ with $\psi$ quantifier-free, no parameters) is decidable; equivalently, one can decide which systems of polynomial equations and inequations with coefficients in the prime field have a solution in $K$.

**Theorem (Dittmann).** Let $p$ be a prime number. There is an existentially decidable field $K$ of characteristic $p$ with a separable quadratic extension $L/K$ whose existential theory is undecidable. Moreover $K$ can be chosen so that the relative algebraic closure of $\mathbb{F}_p$ in $K$ is finite (Theorem 1.2, Corollary 4.4).

The construction also gives (Theorem 3.6): for the specific field $\mathbf{K}$ built in Section 3, which has the same existential theory as $\mathbb{F}_p((s))$, every $\aleph_0$-saturated elementary extension $\mathbf{K}^*$ and every set $S$ of primes, there is a cyclic extension $L/\mathbf{K}^*$ of degree $4$ such that $S$ is many-one reducible to the existential theory of $L$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)

## Proof depends on


- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Effective finite-field point tests by extension degree](effective-finite-field-point-tests.md)
- [Smooth affine point tests determine the existential theory of a regular extension](smooth-affine-points-existential-theory.md)

## Expansion

For the point tests, take $q=p$ and $n=l$ in the [effective finite-field family](effective-finite-field-point-tests.md). This gives a computable choice of $V_l$ for each prime $l$, with no points over $\mathbb F_{p^m}$ when $m\mid l$ and at least one point when $\operatorname{lcm}(m,l)\ge 4l$.

The remaining base-field argument is to construct $\mathbf K$ regular over $\mathbb F_p(t)$ with Ershov’s local–global principle (Proposition 3.1), and to show that smooth geometrically integral affine varieties over $\mathbb F_p$ have points over $\mathbf K$ exactly when they have points over $\mathbb F_p((s))$ (Lemma 4.1). The [smooth-affine criterion](smooth-affine-points-existential-theory.md) turns that comparison into equality of existential theories. Decidability then uses Anscombe and Fehm’s result for $\mathbb F_p((s))$, as in Proposition 4.3.

For the quartic construction, the remaining steps are to prescribe residue-field behavior in cyclic degree-$4$ extensions, first over $\mathbb F_p(t)$ and then over $\mathbf K$ (Lemmas 3.4–3.5), and to use the residue-field criterion of Lemma 3.3 to realize every finite pattern of presence and absence of $V_l$-points for primes $l>4$. Saturation then gives one cyclic degree-$4$ extension $L/\mathbf K^*$ satisfying $V_l(L)\ne\varnothing$ exactly when $l\in S$ for all primes $l>4$. The effective translation of these point tests into existential ring sentences gives the many-one reduction, with membership for the two smaller primes handled separately. Choosing $S$ undecidable makes the existential theory of $L$ undecidable (Theorem 3.6).

Finally, the existential decidability of $\mathbf K^*$ and the existential undecidability of $L$ force one of the two separable quadratic steps through the unique intermediate field $L_0$ to have a decidable base and an undecidable top, in the existential sense. The finite-algebraic-constants conclusion uses that $\mathbb F_p$ is relatively algebraically closed in $\mathbf K^*$ and $L/\mathbf K^*$ is finite (Corollary 4.4). Dittmann credits Kesavan Thanagopal’s thesis, Theorem 3.3.1, with a characteristic-zero example obtained by a similar method.

## Sources

- Philip Dittmann, "Two examples concerning existential undecidability in fields", *The Journal of Symbolic Logic* 90(2):552–563, 2025, doi:10.1017/jsl.2023.87; read as arXiv:2211.01775v1, <https://arxiv.org/abs/2211.01775v1>: Theorem 1.2, Theorem 3.6, Proposition 4.3 and Corollary 4.4 of arXiv:2211.01775v1.
