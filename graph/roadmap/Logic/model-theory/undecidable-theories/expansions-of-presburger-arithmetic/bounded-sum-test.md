# The bounded-sum predicate in the argument for order

Let $\alpha,\beta\in\mathbb R$ with $\beta\ne 0$ and $1,\alpha,\alpha^2$ linearly independent over $\mathbb Q$. Write $g(n)=\lfloor\beta n\lfloor\alpha n\rceil\rceil$ for the [twice-rounded product](twice-rounded-product.md).

For a fixed positive integer $s$, put $r_0=|\beta|+s$. The test considered before Corollary 1.2 is the following predicate on an integer $m$: there exist $n_1,\ldots,n_s,r\in\mathbb Z$ such that

$$
0\le r<r_0\qquad\text{and}\qquad m=g(n_1)+\cdots+g(n_s)+r.
$$

The bound is on the remainder $r$, not on the arguments $n_i$.

## Depends on

- [The twice-rounded product ⌊βn⌊αn⌉⌉](twice-rounded-product.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

None.

## Sources

- Jakub Konieczny, [*Decidability of extensions of Presburger arithmetic by generalised polynomials*](https://arxiv.org/abs/2402.09647v4), Logical Methods in Computer Science 21(4), paper 1 (2025), §1.2, pp. 1:2–1:3, (1.3) and the bounded remainder and sum condition in the paragraph between Theorem A and Corollary 1.2.
