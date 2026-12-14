# Cyclic subgroup index from an order-sum comparison

The parameter hypotheses in the following formulation of Lemma 1.7 are unresolved.

Let $G$ be a finite group of order $n=p_1^{\alpha_1}\cdots p_k^{\alpha_k}$, where the $p_i$ are distinct primes and the $\alpha_i$ are the exponents in the prime factorization of $n$. Write $\rho(G)$ for its order-sum comparison with the cyclic group of order $n$. For "some integers $r,s$", the source asserts that

$$
\rho(G)>\frac{r}{s}
$$

implies the existence of an element $x\in G$ whose generated cyclic subgroup $\langle x\rangle$ has index satisfying

$$
[G:\langle x\rangle]<\frac{s}{r}\prod_{i=1}^{k}\frac{p_i+1}{p_i}.
$$

## Depends on

- [Group](../../group-basics/group.md)
- [Sum of element orders](sum-of-element-orders.md)
- [Comparison with the cyclic group](cyclic-comparison-ratio.md)
- [Cyclic prime-factorization formula](cyclic-factorization-formula.md)

## Proof depends on

- Baniasad Azad and Khosravi's earlier paper, Lemma 2.1, as cited in their Lemma 1.7.

## Expansion

Resolve the hypotheses on $r$ and $s$ from the cited Lemma 2.1. Lemma 1.7 says only "for some integers $r,s$": it excludes neither zero nor a negative comparison factor, although both $r/s$ and $s/r$ occur. The admissible nonzero and sign conditions remain unresolved. Resolve also the treatment of $n=1$, where the prime factorization is empty. Supply the proof of the cited Lemma 2.1; Baniasad Azad and Khosravi quote it without proof.

## Sources

- M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*, Canadian Mathematical Bulletin 65 (2022), no. 1, 30–38, [doi:10.4153/S0008439521000047](https://doi.org/10.4153/S0008439521000047), Section 1, Lemma 1.7.
- Open copy: [arXiv:1905.00815v1](https://arxiv.org/abs/1905.00815v1), Section 1, Lemma 1.7.
