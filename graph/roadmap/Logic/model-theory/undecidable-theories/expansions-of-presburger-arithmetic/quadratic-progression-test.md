# A second-difference test for quadratic behavior on a progression

Let $\alpha,\beta>0$ be real, let $1,\alpha,\alpha^2$ be linearly independent over $\mathbb Q$, and suppose $\beta$ is an integer or is irrational. Let $g(n)=\lfloor\beta n\lfloor\alpha n\rceil\rceil$ be the [twice-rounded product](twice-rounded-product.md). Take positive integers $m,h$ with

$$
3m\le h\le m\left\lfloor\frac{1}{2\|\alpha m\|_{\mathbb R/\mathbb Z}}\right\rfloor,
$$

where $\|x\|_{\mathbb R/\mathbb Z}$ is the distance to the nearest integer. For a positive integer $u$, write $P_{m,u}=\{tm:t\in\mathbb Z,\ 1\le t\le u/m\}$.

**Lemma 3.7 (Konieczny).** The following are equivalent:

1. Some real polynomial of degree exactly two agrees with $g$ at every point of $P_{m,h}$.
2. There is one nonzero integer $a$ such that for every $n\in P_{m,h-2m}$,

    $$
    g(n+2m)-2g(n+m)+g(n)=a.
    $$

## Depends on

- [The twice-rounded product ⌊βn⌊αn⌉⌉](twice-rounded-product.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Distance to the nearest integer](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/littlewood-conjecture/dist-to-nearest-int.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)

## Sources

- Jakub Konieczny, [*Decidability of extensions of Presburger arithmetic by generalised polynomials*](https://arxiv.org/abs/2402.09647v4), Logical Methods in Computer Science 21(4), paper 1 (2025), §1.2, p. 1:2 (real polynomials); §§3.1–3.2, p. 1:8, (3.1)–(3.2); §3.5, pp. 1:12–1:13, (3.16), Lemma 3.7 with its proof and (3.17).
