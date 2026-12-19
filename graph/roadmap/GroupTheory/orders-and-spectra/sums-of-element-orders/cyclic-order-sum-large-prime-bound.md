# A cyclic order-sum lower bound with largest prime at least eleven

Let

$$
n=\prod_{i=1}^{r}p_i^{\alpha_i}
$$

be a positive integer, where $r\geq1$, the $p_i$ are primes with $p_1<\cdots<p_r=p$, and each $\alpha_i$ is a positive integer. Let $C_n$ be a [cyclic group](../../group-basics/cyclic-groups/cyclic-group.md) of order $n$, and let $\psi(C_n)$ be its [sum of element orders](sum-of-element-orders.md). If $p\geq11$, then

$$
\psi(C_n)\geq\frac{385}{96}\frac{n^2}{p+1}.
$$

## Depends on

- [Sum of element orders of a finite group](sum-of-element-orders.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [Prime-factorization formula for a cyclic order sum](cyclic-factorization-formula.md)

## Expansion

- Define $f(t)=\prod_{i=1}^{t}\frac{q_i}{q_i+1}$ for positive integers $t$, with $f(0)=1$, and $h(t)=f(t-1)\,q_t$, where $q_1<q_2<\cdots$ are the primes in increasing order (Herzog, Longobardi and Maj, 2018, Notations 2.1 and 2.2).
- Prove that $\psi(C_n)>f(r-1)\frac{p}{p+1}n^2$ (Herzog, Longobardi and Maj, 2018, Lemma 2.3(4)).
- Prove that $f(r-1)\,p\geq\frac{385}{96}$ when $1\leq r\leq4$ and $p\geq11$ (Herzog, Longobardi and Maj, 2018, proof of Lemma 2.4).
- Prove that $\psi(C_n)\geq h(5)\frac{n^2}{p+1}=\frac{385}{96}\frac{n^2}{p+1}$ when $r\geq5$ (Herzog, Longobardi and Maj, 2018, proof of Lemma 2.5).

## Sources

- M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*, Canadian Mathematical Bulletin 65 (2022), no. 1, 30–38, [doi:10.4153/S0008439521000047](https://doi.org/10.4153/S0008439521000047), Section 1, Lemma 1.8.
- Open copy: [arXiv:1905.00815v1](https://arxiv.org/abs/1905.00815v1), Section 1, Lemma 1.8.
- M. Herzog, P. Longobardi and M. Maj, *Two new criteria for solvability of finite groups*, Journal of Algebra 511 (2018), 215–226, [doi:10.1016/j.jalgebra.2018.06.015](https://doi.org/10.1016/j.jalgebra.2018.06.015), Lemmas 2.4 and 2.5.
- Open accepted manuscript of the same paper: [Two criteria final](https://www.iris.unisa.it/bitstream/11386/4713922/6/Two%20criteria%20final-3.pdf), Notations 2.1 and 2.2, Lemmas 2.3–2.5 and their proofs.
