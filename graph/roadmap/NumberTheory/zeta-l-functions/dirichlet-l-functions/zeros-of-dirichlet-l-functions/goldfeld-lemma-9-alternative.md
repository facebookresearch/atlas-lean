# Goldfeld's dichotomy lemma for L(1, χ)

Let $g \ge 1$ and $N \ge 1$ be integers, let $\chi \pmod d$ be a real primitive Dirichlet character with $d > \exp(500 g^3)$, and let $\mu \in \{1, 2\}$ satisfy $\chi(-N) = (-1)^{g - \mu}$. Put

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

- Prove that for $d > 4$, $\sum_{n < \sqrt d / 4} v_n < \frac{1}{4 \log 2} L(1, \chi) \sqrt d$, where $v_n$ is the $n$-th coefficient of the Dirichlet series of $\zeta(s) L(s, \chi) / \zeta(2s)$ (Goldfeld, 1976, Lemma 4, p. 637).
- Prove that $v_n \ge 1$ for every squarefree $n$ divisible only by primes $p$ with $\chi(p) \ne -1$, from the Euler product of $\zeta(s) L(s, \chi)/\zeta(2s)$ (stated without proof in Goldfeld, 1976, proof of Lemma 9, p. 643).
- Prove that if $L(1, \chi) < (\log d)^{g - \mu - 1} d^{-1/2}$ and the set $\mathcal P$ of primes $p < (\log d)^{8g}$ with $\chi(p) \ne -1$ satisfies $|\mathcal P| < \log(\tfrac14 \sqrt d)/(8 g \log \log d)$, then $2^{|\mathcal P|} < \frac{1}{4 \log 2} (\log d)^{g - \mu - 1}$ (Goldfeld, 1976, proof of Lemma 9, p. 644).
- Prove that in that case $|\log P| < 8 \sum_{p \in \mathcal P} p^{-1/2} \le 20 g^{1/2} (\log \log d)^{1/2}$ (stated without proof in Goldfeld, 1976, proof of Lemma 9, p. 644).
- Find a source for the case in which $L(1, \chi) < (\log d)^{g - \mu - 1} d^{-1/2}$ and $|\mathcal P| \ge \log(\tfrac14 \sqrt d)/(8 g \log \log d)$.

## Sources

- Dorian M. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 623–663, Lemma 9 and its proof (pp. 643–644), [https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/](https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/).
