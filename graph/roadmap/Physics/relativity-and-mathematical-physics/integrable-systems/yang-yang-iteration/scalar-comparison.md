# Scalar comparison point for the thermal iteration

Let $c,T>0$ and $\mu\in\mathbb R$. Define for $x\in\mathbb R$

$$
b(x)=-\mu-T\int_{\mathbb R}\frac{c}{\pi(c^2+t^2)}\log\!\left(1+e^{-(t^2+x)/T}\right)\,dt.
$$

The function $x\mapsto b(x)-x$ is continuous and strictly decreasing from $+\infty$ at $-\infty$ to $-\infty$ at $+\infty$. It has a unique zero $a$, with $a<-\mu$.

## Depends on

- [Lieb integral operator on a finite interval](../lieb-integral-equation/lieb-operator.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Sources

- K. K. Kozlowski, [*Low-T Asymptotic Expansion of the Solution to the Yang–Yang Equation*](https://arxiv.org/pdf/1112.6199v1), Lett. Math. Phys. 104 (2014), 55–74, arXiv:1112.6199v1, §1, proof of Theorem 1.1, (1.4)–(1.7) and the comparison of the zero with $-\mu$ on p. 4.
