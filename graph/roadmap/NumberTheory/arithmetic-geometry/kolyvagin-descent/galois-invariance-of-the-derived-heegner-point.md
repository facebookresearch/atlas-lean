# Galois invariance of the derived Heegner point

Use the imaginary quadratic hypotheses on $E,K,p$ and the prime convention of [Kolyvagin primes controlling the dual Selmer group](kolyvagin-primes-controlling-the-dual-selmer-group.md). Fix a Heegner system $P_n\in E(H_n)$ for $(E,K)$, where $H_n$ is the ring class field of conductor $n$ for $(n,N)=1$. This means the points satisfy the norm and reflection laws of Darmon's Definition 3.12. Put $P_K=\operatorname{Tr}_{H_1/K}P_1$.

For a Kolyvagin prime $\ell$, let $G_\ell=\operatorname{Gal}(H_\ell/H_1)$, $n_\ell=|G_\ell|$ and $\widetilde G_\ell=\operatorname{Gal}(H_\ell/K)$. Choose a generator $\sigma_\ell$ of $G_\ell$ and a lift $\widetilde N_1\in\mathbb Z[\widetilde G_\ell]$ of the sum of all elements of $\operatorname{Gal}(H_1/K)$. Set

$$
D_\ell=\sum_{i=0}^{n_\ell-1}i\sigma_\ell^i,\qquad Q_\ell=D_\ell\widetilde N_1P_\ell.
$$

The class of $Q_\ell$ in $E(H_\ell)/pE(H_\ell)$ is fixed by $\widetilde G_\ell$.

## Depends on

- [Kolyvagin primes controlling the dual Selmer group](kolyvagin-primes-controlling-the-dual-selmer-group.md)
- [The Heegner point of an elliptic curve over an imaginary quadratic field](../heegner-points-on-x0-n/heegner-point-of-an-elliptic-curve.md), for the trace to $K$ at conductor one
- [Ring Class Field](../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field.md), for $H_n$
- [Galois group of a ring class field](../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field-galois-group.md), for the class group action
- [Kolyvagin's derivative operator](../heegner-point-construction/of-sub-one-mul-sum-smul-of-pow-and-iff.md), for $D_\ell$

## Proof depends on

- [Units of `𝔽_{ℓ²}` modulo those of `𝔽_ℓ`](../heegner-point-construction/is-cyclic-quotient-units-zmod-and-card.md), for the cyclic quotient of order $\ell+1$

## Expansion

- Identify $G_\ell$ with the quotient of residue field unit groups, using $\mathcal O_K^\times=\{\pm1\}$. Supply the inert-prime norm relation $\operatorname{Tr}_{H_\ell/H_1}P_\ell=a_\ell P_1$.
- Apply the derivative identity to the norm relation modulo $p$, then account for the sum over the quotient group in the lifted norm.

## Sources

- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=45), CBMS 101 (2004), author's pagination, §§3.4–3.5, Propositions 3.10–3.11 and Definition 3.12, pp. 35–36, for the norm and reflection conditions; Chapter 10, p. 113, for the trace.
- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=129), CBMS 101 (2004), author's pagination, §10.2, p. 119, the paragraph before (10.7) and (10.7) for the operators, Proposition 10.19 and (10.8) for invariance.
