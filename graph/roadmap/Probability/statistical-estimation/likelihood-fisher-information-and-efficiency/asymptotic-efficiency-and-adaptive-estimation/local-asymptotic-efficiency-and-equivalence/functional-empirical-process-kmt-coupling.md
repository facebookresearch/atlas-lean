# Functional KMT coupling for the uniform empirical process

Let $L^2=L^2([0,1],dx)$ for Lebesgue measure $dx$. For each integer $n\ge2$, let $Z_1,\ldots,Z_n$ be independent uniform random variables on $[0,1]$ and define the empirical process $U_n$ and the centered Gaussian bridge process $B$ by

$$
U_n(g)=n^{-1/2}\sum_{i=1}^n\left(g(Z_i)-\int_0^1g(u)\,du\right),\qquad g\in L^2,
$$

$$
\mathbb E[B(g)B(k)]=\int_0^1g(u)k(u)\,du-\left(\int_0^1g(u)\,du\right)\left(\int_0^1k(u)\,du\right),\qquad g,k\in L^2.
$$

In evaluating $g(Z_i)$ one may use any measurable representative of $g$; finite-dimensional laws do not depend on that choice. For $g\in L^2$, define the increment seminorm, possibly infinite, by

$$
S(g)=\sup_{0<h<1}\left(\frac{1}{h}\int_0^{1-h}|g(u+h)-g(u)|^2\,du\right)^{1/2}.
$$

There are a constant $C>0$ and, on a common probability space, versions of $U_n$ and copies $B_n$ of $B$ for all integers $n\ge2$, such that for every deterministic $g\in L^2$ with finite $S(g)$ and finite essential supremum norm $\|g\|_\infty$, and every $t\ge0$,

$$
\mathbb P\left(\sqrt n\,|U_n(g)-B_n(g)|>C(\|g\|_\infty+S(g))(t+\log n)\sqrt{\log n}\right)\le C e^{-t}.
$$

The logarithm is natural. The versions and constant do not depend on $g$; the probability is for a single fixed $g$, not for a supremum over test functions inside the event.

## Proof sketch

The full-interval increment integral defining $S(g)$ bounds the increment integral in equation (43), so $S(g)$ can replace the seminorm in Proposition 2.3. Apply that proposition to each fixed nonzero $g$ in the same coupling. For the zero element of $L^2$ the strict-tail event has probability zero.

## Proof depends on

- The dyadic empirical-process coupling and projection estimate: Nussbaum (1996), §5, Proposition 5.1 and the estimate following equation (43), as used in the proof of Proposition 2.3.

## Sources

- Michael Nussbaum, [Asymptotic equivalence of density estimation and Gaussian white noise](https://doi.org/10.1214/aos/1032181160), *Annals of Statistics* 24 (1996), 2399–2430. Proposition 2.3, p. 2406; §5, definitions of the two processes, Proposition 5.1, equation (43), and proof of Proposition 2.3, pp. 2415–2416. The statement uses a full-interval increment seminorm that bounds the seminorm used there.
