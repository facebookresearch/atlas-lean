# Goldfeld's dichotomy lemma for L(1, χ)

Let $g \ge 0$ and $N \ge 1$ be integers, let $\chi \pmod d$ be a real primitive Dirichlet character with $d > \max(16, \exp(500 g^3))$, and let $\mu \in \{1, 2\}$ satisfy $\chi(-N) = (-1)^{g - \mu}$. Put

$$
P = \prod_{\substack{p < (\log d)^{8g} \\ \chi(p) \neq -1}} \bigl(1 + p^{-1/2}\bigr)^{-4},
$$

the product over the [primes](../../../primes-primality/prime-number.md) $p < (\log d)^{8g}$ with $\chi(p) \neq -1$. Then either

$$
L(1, \chi) > (\log d)^{g - \mu - 1} d^{-1/2}
\qquad\text{or}\qquad
|\log P| < 20 g^{1/2} (\log \log d)^{1/2}.
$$

## Depends on

- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

None.

## Expansion

- Prove that for $d > 4$, $\sum_{n < \sqrt d / 4} v_n < \frac{1}{4 \log 2} L(1, \chi) \sqrt d$, where $v_n$ is the $n$-th coefficient of the Dirichlet series of $\zeta(s) L(s, \chi) / \zeta(2s)$ (Goldfeld, 1976, Lemma 4).

## Sources

- Dorian M. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 623–663, Lemma 9 and its proof (pp. 643–644), [https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/](https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/).
