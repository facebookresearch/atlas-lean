# A locally nilpotent derivation at an exponent of one

**Lemma (Arzhantsev, Lemma 1, §2, p. 3).** Let $K$ be an algebraically closed field of characteristic zero. In a polynomial ring $P=K[T_{ij}]$ with three disjoint nonempty blocks of variables, put $M_i=\prod_{j=1}^{n_i}T_{ij}^{\ell_{ij}}$ for positive exponents $\ell_{ij}$, and put $f=M_0+M_1+M_2$. Assume that $f$ has no linear term and that $\ell_{01}=1$. Then $P/(f)$ has a nonzero locally nilpotent $K$-derivation.

The construction starts with the derivation $\delta$ of $P$ that kills every variable except $T_{01}$ and $T_{11}$, with values

$$
\delta(T_{01})=\ell_{11}T_{11}^{\ell_{11}-1}\prod_{j=2}^{n_1}T_{1j}^{\ell_{1j}},\qquad
\delta(T_{11})=-\prod_{j=2}^{n_0}T_{0j}^{\ell_{0j}}.
$$

An empty product is $1$. This is a triangular locally nilpotent derivation: the image of $T_{11}$ uses only variables killed by $\delta$, and the image of $T_{01}$ uses only $T_{11}$ and variables killed by $\delta$. The two nonzero monomial contributions to $\delta(f)$ cancel, so the derivation descends to $P/(f)$.

## Depends on

- [Local nilpotence of a derivation](../locally-nilpotent-derivations-and-slices/local-nilpotence.md) is the elementwise vanishing condition for iterates.
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives the ring on which the descended derivation acts.

## Sources

- Ivan Arzhantsev, *On rigidity of factorial trinomial hypersurfaces*, *International Journal of Algebra and Computation* **26** (2016), no. 5, 1061–1070, DOI `10.1142/S0218196716500442`; [arXiv:1601.02251v3](https://arxiv.org/abs/1601.02251v3), §2, Lemma 1 and its proof, p. 3.
