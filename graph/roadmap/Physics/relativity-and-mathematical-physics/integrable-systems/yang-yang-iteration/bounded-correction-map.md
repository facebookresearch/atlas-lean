# Integral map for the bounded energy correction

Let $c,T>0$ and $\mu\in\mathbb R$. For bounded measurable $v:\mathbb R\to\mathbb R$ use the map

$$
(\mathcal L v)(k)=-\mu-T\int_{\mathbb R}C_c(k-t)\log\!\left(1+e^{-(t^2+v(t))/T}\right)\,dt,
\qquad C_c(s)=\frac{c}{\pi(c^2+s^2)}.
$$

The Yang–Yang iteration for the correction starts at $v_1(k)=-\mu$ and sets $v_{n+1}=\mathcal L v_n$ for integers $n\ge1$.

## Depends on

- [Lieb integral operator on a finite interval](../lieb-integral-equation/lieb-operator.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Sources

- K. K. Kozlowski, [*Low-T Asymptotic Expansion of the Solution to the Yang–Yang Equation*](https://arxiv.org/pdf/1112.6199v1), Lett. Math. Phys. 104 (2014), 55–74, arXiv:1112.6199v1, §1, proof of Theorem 1.1, (1.1) and the iteration preceding (1.3).
