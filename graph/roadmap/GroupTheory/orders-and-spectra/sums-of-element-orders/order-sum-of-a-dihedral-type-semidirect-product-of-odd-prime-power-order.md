# The square-normalized order sum of a nontrivial semidirect product C_{p^n} ⋊ C_2 is at most 13/36

Let $p$ be an odd prime, $n \ge 1$, and $G$ a nontrivial semidirect product $C_{p^n} \rtimes C_2$. Then

$$\sigma(G) = \frac{p^{2n+1} + 2p^{n+1} + 2p^n + 1}{4(p^{2n+1} + p^{2n})} \le \frac{13}{36},$$

with equality if and only if $p = 3$ and $n = 1$, that is, $G \cong S_3$.

The nontrivial action is inversion: its exponent $a$ satisfies $a^2=1$ modulo $p^n$, and $p$ odd means at most one of $a-1,a+1$ is divisible by $p$. Every member of the nontrivial coset of $C_{p^n}$ then has order $2$. Adding their contributions to $\psi(C_{p^n})=(p^{2n+1}+1)/(p+1)$ gives the displayed value, also obtained by the general semidirect-product formula used in the source. Rewrite it as

$$\frac{p}{4(p+1)}+\frac1{2p^n}+\frac1{4(p+1)p^{2n}}.$$

For fixed $p$ it decreases strictly with $n$. At $n=1$ it equals $(1+p^{-1}+p^{-2})/4$, decreasing strictly in $p$. At $p=3,n=1$ it is $13/36$, and the semidirect product is $S_3$.

## Depends on

- [Normalization by the square of the group order](square-normalized-sum.md)
- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)

- [Order sum of a semidirect product with a normal cyclic p-subgroup of coprime index](order-sum-of-a-semidirect-product-with-a-cyclic-sylow-kernel.md)

## Proof depends on

- [Cyclic prime-power formula](cyclic-prime-power-formula.md)

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340v1), read in version 1, whose numbering is used (the source writes $\psi''$ for $\sigma$): Lemma 2.3 and its proof.
