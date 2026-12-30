# Real dressed energy of the repulsive gas

Let $c,T>0$ and $\mu\in\mathbb R$. In units $\hbar=2m=k_{\mathrm B}=1$, there is exactly one measurable real function $\varepsilon$ on $\mathbb R$ with $k\mapsto\varepsilon(k)-k^2$ bounded satisfying, at every $k\in\mathbb R$,

$$
\varepsilon(k)=k^2-\mu-\frac{T}{2\pi}\int_{\mathbb R}
\frac{2c}{c^2+(k-t)^2}\log\!\left(1+e^{-\varepsilon(t)/T}\right)\,dt.
$$

It is given by $\varepsilon(k)=k^2+\lim_{n\to\infty}v_n(k)$ for the Yang–Yang iteration from $v_1=-\mu$.

## Depends on

- [Integral map for the bounded energy correction](bounded-correction-map.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Pointwise limit of the energy corrections](limit-of-the-corrections.md)
- [Uniqueness of the bounded correction](uniqueness-of-the-bounded-fixed-point.md)

## Sources

- K. K. Kozlowski, [*Low-T Asymptotic Expansion of the Solution to the Yang–Yang Equation*](https://arxiv.org/pdf/1112.6199v1), Lett. Math. Phys. 104 (2014), 55–74, arXiv:1112.6199v1, (0.2) and §1, Theorem 1.1, real bounded fixed point argument (1.1)–(1.11).
- Z. Ristivojevic, [*The Lieb–Liniger model*](https://arxiv.org/pdf/2604.24784v1), J. Phys. A 59 (2026), 373001, arXiv:2604.24784v1, §8.1, (8.4).
- C. N. Yang and C. P. Yang, [*Thermodynamics of a One-Dimensional System of Bosons with Repulsive Delta-Function Interaction*](https://doi.org/10.1063/1.1664947), J. Math. Phys. 10 (1969), 1115–1122, Theorems 1–3 (not read; unverified) for the positive-temperature equation.
