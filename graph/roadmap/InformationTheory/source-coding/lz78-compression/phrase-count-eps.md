# Lempel–Ziv correction term

For an alphabet size $k$ and a length $n$,

$$\varepsilon_n = \frac{2 \, (1 + \log_k \log_k (k n))}{\log_k n},$$

with logarithms `Real.logb k`. It depends only on $k$ and $n$ and tends to $0$
(`tendsto_phraseCountEps`). With Mathlib's conventions its value is $0$ when
$\log_k n = 0$, that is, when $n \le 1$ or $k \le 1$.
