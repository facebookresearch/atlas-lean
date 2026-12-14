# Prime-factorization formula for a cyclic order sum

Let $n=\prod_{i=1}^r p_i^{a_i}$, where the $p_i$ are distinct primes and each $a_i\geq 1$, and write $\psi$ for the [sum of element orders](sum-of-element-orders.md) and $C_n$ for a cyclic group of order $n$. Then

$$
\psi(C_n)=\prod_{i=1}^r\frac{p_i^{2a_i+1}+1}{p_i+1}.
$$

The products are evaluated in $\mathbb Q$. The empty product is allowed: $r=0$ means $n=1$ and gives $\psi(C_1)=1$.

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), Lemma 1.2(1),(4).
