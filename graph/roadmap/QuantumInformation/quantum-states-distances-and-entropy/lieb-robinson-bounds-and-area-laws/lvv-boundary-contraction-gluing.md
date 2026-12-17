# Gluing energy bound from a boundary contraction

Let $n,d\ge 2$ be integers and $1\le i<n$. On $(\mathbb C^d)^{\otimes n}$ let $H=\sum_{j=1}^{n-1}H_j$, where $0\le H_j\le I$ and $H_j$ acts only on sites $j,j+1$. Write $L=(\mathbb C^d)^{\otimes i}$, $R=(\mathbb C^d)^{\otimes(n-i)}$, $H_L=\sum_{j<i}H_j$ and $H_R=\sum_{i<j\le n-1}H_j$, with the sums over local terms and empty sums zero. Fix a unit vector $v\in L\otimes R$ with a Schmidt decomposition $v=\sum_{a=1}^B\lambda_a x_a\otimes y_a$, where $B\ge 1$, $\lambda_a>0$, and each family is orthonormal in its respective factor. Define the isometry $U:\mathbb C^B\to R$ by $Ue_a=y_a$ on the standard basis and set $W=I_L\otimes U$. Let $\tau$ denote partial trace over sites $1,\ldots,i-1$, with no trace taken when $i=1$. The boundary contraction in these Schmidt coordinates is $C_v=\tau(W^*|v\rangle\langle v|W)$. For any density operator $\sigma$ on $L\otimes\mathbb C^B$ (positive semidefinite with trace one), set $\sigma'=W\sigma W^*$. Then

$$
\operatorname{tr}(H\sigma')\le \operatorname{tr}((H_L\otimes I_{\mathbb C^B})\sigma)+\langle v,(H_i+H_R)v\rangle+n\|\tau(\sigma)-C_v\|_1.
$$

Here operators on a subset of sites act by the identity on omitted sites, $H_L$ in the first trace is regarded as an operator on $L$, and $\|X\|_1=\operatorname{tr}\sqrt{X^*X}$.

## Depends on

- [Qudit local Hamiltonians, frustration-freeness and spectral gap](qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Proof depends on

None.

## Sources

- Z. Landau, U. Vazirani and T. Vidick, A polynomial time algorithm for the ground state of one-dimensional gapped local Hamiltonians, Nature Physics 11 (2015), 566–569, doi:10.1038/nphys3345; arXiv:1307.5143v1, Section 2.2.1, Definition 2.2 and Lemma 2.3(3), p. 8.
