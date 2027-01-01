# Goldie-Steutel theorem on mixtures of exponentials

Every scale mixture of exponential distributions, equivalently every law on the half-line with a completely monotone density, is infinitely divisible; the same holds for mixtures of geometric laws.

**Theorem (Goldie; Steutel).** Let $\mu$ be a probability measure on $[0,\infty)$ of the form

$$
\mu(dx)=p\,\delta_0(dx)+(1-p)\Big(\int_{(0,\infty)}\lambda e^{-\lambda x}\,\pi(d\lambda)\Big)dx,\qquad x\ge0,
$$

with $p\in[0,1]$ and a probability measure $\pi$ on $(0,\infty)$, i.e. a mixture of a point mass at $0$ and exponential laws; equivalently, by Bernstein's theorem, $\mu$ has a completely monotone density on $(0,\infty)$ plus a possible atom at $0$. Then $\mu$ is infinitely divisible. Likewise every mixture of geometric distributions $q^k(1-q)$, $k=0,1,2,\dots$, over $q\in[0,1)$ is infinitely divisible on $\{0,1,2,\dots\}$.

## Expansion

Goldie's argument writes a mixture of exponentials as the law of a product $EV$ with $E$ standard exponential and $V\ge0$ independent, and shows that its Laplace transform $s\mapsto E(1+sV)^{-1}$ has the form $\exp(-\int(1-e^{-sx})\nu(dx))$ with a nonnegative Lévy measure, using the logarithmic convexity of completely monotone functions and a canonical representation of their logarithms. Pages needed: completely monotone functions and Bernstein's theorem, and the characterization of infinitely divisible laws on the half-line through Laplace exponents.

## Depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)

## Proof depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Subordinators and the Lévy–Khintchine Laplace exponent](../levy-processes-and-functional-limits/subordinators-and-laplace-exponent.md)

## Sources

- C. M. Goldie, A class of infinitely divisible random variables, Mathematical Proceedings of the Cambridge Philosophical Society 63(4) (1967), 1141-1143, main theorem, <https://doi.org/10.1017/s0305004100042225>
- F. W. Steutel, Note on the infinite divisibility of exponential mixtures, Annals of Mathematical Statistics 38(4) (1967), 1303-1305, main theorem, <https://doi.org/10.1214/aoms/1177698806>
