# Presburger arithmetic with the generalized polynomial ⌊βn⌊αn⌉⌉ is undecidable

**Theorem A (Konieczny).** Fix $\alpha,\beta\in\mathbb R$ with $\beta\ne 0$ such that $1,\alpha,\alpha^2$ are linearly independent over $\mathbb Q$. Let $g:\mathbb Z\to\mathbb Z$ be the [twice-rounded product](twice-rounded-product.md)

$$
g(n)=\bigl\lfloor\beta n\lfloor\alpha n\rceil\bigr\rceil,
\qquad \lfloor x\rceil=\lfloor x+1/2\rfloor.
$$

Then the first-order theory of $(\mathbb Z;<,+,g)$ is undecidable. There is no algorithm that, given a sentence with strict order, addition and a unary function symbol for $g$, decides whether it is true in this structure.

## Remarks

The source's claims beyond the statement above.

- The base theory of $(\mathbb Z;<,+)$ is a presentation of [decidable Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md). For an ordinary integer-valued polynomial of degree at least two, addition and that polynomial already define multiplication (§1.1, pp. 1:1–1:2).
- Konieczny uses multiplication on finite sets at a common scale (§1.3, p. 1:3). In §§3.5–3.6 the [definable endpoints](definable-progression-endpoints.md) and the [second-difference test](quadratic-progression-test.md) select progressions on which $g$ agrees with a quadratic. For positive integers $m,a,b,c$, the test in (3.19) asks for such a progression of step $m$ containing $a,b,a+b,m+c$, together with the equality $D_g(m,c)=D_g(a,b)$, where $D_g(x,y)=g(x+y)-g(x)-g(y)+g(0)$ by (3.3). The undecidability criterion is [Proposition 2.1](poor-mans-multiplication.md).
- [Corollary 1.2](twice-rounded-product-without-order.md) treats the language with $1$ instead of order. The wider growth conjecture is described under [generalized polynomials](generalized-polynomials.md).
- Theorem B (§1.2, p. 1:3) gives a bounded example. For real $\alpha,\rho$ with $0<\rho<1/4$ and $\alpha\notin\mathbb Q+\mathbb Q\rho$, let $b(n)$ be $1$ when the [distance to the nearest integer](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/littlewood-conjecture/dist-to-nearest-int.md) of $\alpha n^2$ is less than $\rho$, and $0$ otherwise. Then the first-order theory of $(\mathbb Z;<,+,b)$ is undecidable.

## Depends on

- [The twice-rounded product ⌊βn⌊αn⌉⌉](twice-rounded-product.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Deciding membership in a set of sentences](../decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability with addition, 1 and poor man's multiplication](poor-mans-multiplication.md)
- [Definable endpoints of progressions for the twice-rounded product](definable-progression-endpoints.md)
- [A second-difference test for quadratic behavior on a progression](quadratic-progression-test.md)

## Sources

- Jakub Konieczny, [*Decidability of extensions of Presburger arithmetic by generalised polynomials*](https://arxiv.org/abs/2402.09647v4), Logical Methods in Computer Science 21(4), paper 1 (2025), doi:10.46298/lmcs-21(4:1)2025. §§1.1–1.3, pp. 1:1–1:3, Conjecture 1.1, Theorem A, (1.3), Corollary 1.2, (1.4), Theorem B and proof outline; §2, Proposition 2.1, p. 1:6; §3.2, (3.3), p. 1:8; §§3.5–3.6, pp. 1:12–1:14, Lemma 3.7 and (3.16)–(3.19).
