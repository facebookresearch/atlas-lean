# Separation of global and local survival on homogeneous trees

Take the [contact process on a homogeneous tree](contact-process-on-a-homogeneous-tree.md) with $n+1$ neighbours per vertex, $n>2$ and recovery rate one. Its global-survival threshold $\lambda_1$ and its threshold $\lambda_a$ for arbitrarily late infections of the root satisfy

$$
\frac1n\le\lambda_1\le\frac{\sqrt{9+16/(n-1)}-1}{2(n+1)}<\frac1{n-1},
\qquad \lambda_a\ge\frac1{2\sqrt n}.
$$

Writing $s=\sqrt n-1$, the sharper bound on the root threshold is

$$
\lambda_a\ge\frac{4+2/s-\sqrt{8+16/s+4/s^2}}{2s}.
$$

The upper bound for $\lambda_1$ in the first display is below the first lower bound for $\lambda_a$ when $n\ge5$, and below the sharper bound when $n=3$ or $4$. These comparisons give $0<\lambda_1<\lambda_a$. The threshold ordering and the finiteness of $\lambda_2$ in Pemantle's Theorem 2.1 then give $0<\lambda_1<\lambda_a\le\lambda_b\le\lambda_2<\infty$. For any $\lambda_1<\lambda<\lambda_a$, survival from the root alone has positive probability, but almost surely the root is infected only at bounded times. This is the weak-survival interval; the statement makes no assertion about survival at its endpoints.

For $n=2$, each vertex has three neighbours. Pemantle's Theorem 2.1 gives $0<\lambda_1\le\lambda_2<\infty$ in this case, without establishing strict separation.

## Depends on

- [Contact process on a homogeneous tree](contact-process-on-a-homogeneous-tree.md)

## Proof depends on

- [Optional stopping for supermartingales at a bounded stopping time](../../../martingales/optional-stopping-theorem/expected-stopped-value-le.md): the global-survival upper bound uses a reciprocal weight on the stopped jump process.

## Sources

- R. Pemantle, [*The Contact Process on Trees*](https://doi.org/10.1214/aop/1176989541), *Annals of Probability* 20 (1992), 2089–2116, Definitions 1.1 (threshold comparisons and monotonicity), Theorems 2.1 and 2.2(i)–(iv), and the paragraph following Theorem 2.2 (comparison of the bounds).
