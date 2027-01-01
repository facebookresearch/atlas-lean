# Definable endpoints of progressions for the twice-rounded product

Let $\alpha,\beta>0$ be real numbers with $1,\alpha,\alpha^2$ linearly independent over $\mathbb Q$ and with $\beta$ either an integer or irrational. Put $g(n)=\lfloor\beta n\lfloor\alpha n\rceil\rceil$, the [twice-rounded product](twice-rounded-product.md). Write $\|x\|_{\mathbb R/\mathbb Z}$ for the distance from $x$ to the nearest integer.

For each positive integer $m$ set

$$
\ell(m)=m\left\lfloor\frac{1}{2\|\alpha m\|_{\mathbb R/\mathbb Z}}\right\rfloor.
$$

**Definability.** The map $\ell$ on the positive integers is first-order definable in $(\mathbb Z;<,+,g)$. That is, a formula in this language defines the graph of $\ell$: the pairs $(m,h)$ with $m$ a positive integer and $h=\ell(m)$.

## Depends on

- [The twice-rounded product ⌊βn⌊αn⌉⌉](twice-rounded-product.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Distance to the nearest integer](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/littlewood-conjecture/dist-to-nearest-int.md)

## Proof depends on

- [The rounded orbit has the origin in the interior of its closure](rounded-orbit-closure.md)

## Expansion

Konieczny first uses vanishing differences of $g$ to test how close $\alpha m$ is to an integer (§§3.2–3.3, Lemmas 3.1–3.3). Separate the tests (3.5) and (3.6) from the divisibility formula $\delta$ in (3.15). The orbit lemma enters the proof of Lemma 3.5. The endpoint step in §3.5 singles out the positive integer $h$ satisfying $\delta(m,h)$ but not $\delta(m,h+m)$.

## Sources

- Jakub Konieczny, [*Decidability of extensions of Presburger arithmetic by generalised polynomials*](https://arxiv.org/abs/2402.09647v4), Logical Methods in Computer Science 21(4), paper 1 (2025), §3.1, p. 1:8 (standing assumptions); §§3.2–3.4, Lemmas 3.1–3.6, pp. 1:8–1:12; §3.5, p. 1:12, first paragraph before (3.16).
