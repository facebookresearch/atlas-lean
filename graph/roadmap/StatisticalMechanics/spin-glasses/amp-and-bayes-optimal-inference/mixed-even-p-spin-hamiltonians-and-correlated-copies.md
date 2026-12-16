# Mixed even p-spin Hamiltonians and correlated copies

For each even positive integer $p$, let $G^{(p)}\in(\mathbb R^N)^{\otimes p}$ have independent standard Gaussian entries, with the tensors independent across $p$. Fix $h\ge0$ and coefficients $\gamma_p\ge0$ satisfying

$$
\sum_{p\in2\mathbb N}2^p\gamma_p^2<\infty.
$$

The mixed even $p$-spin Hamiltonian is

$$
H_N(\sigma)=h\sum_{i=1}^N\sigma_i+
\sum_{p\in2\mathbb N}\frac{\gamma_p}{N^{(p-1)/2}}
\left\langle G^{(p)},\sigma^{\otimes p}\right\rangle.
$$

It is considered either on the sphere

$$
S_N=\{\sigma\in\mathbb R^N:\|\sigma\|_2^2=N\}
$$

or on the Ising cube $\Sigma_N=\{-1,1\}^N$. Write

$$
B_N=\{\sigma:\|\sigma\|_2^2\le N\},
\qquad
C_N=[-1,1]^N,
\qquad
R(\sigma,\tau)=\frac1N\langle\sigma,\tau\rangle.
$$

For the mixture function

$$
\xi(q)=\sum_{p\in2\mathbb N}\gamma_p^2q^p,
$$

the centered Hamiltonian $\widetilde H_N=H_N-h\sum_i\sigma_i$ has covariance

$$
\mathbb E\bigl[\widetilde H_N(\sigma)\widetilde H_N(\tau)\bigr]
=N\xi\bigl(R(\sigma,\tau)\bigr).
$$

For $r\in[0,1]$, take three independent centered Hamiltonians $\widetilde H_N^{[0]},\widetilde H_N^{[1]},\widetilde H_N^{[2]}$ with this law and define

$$
H_N^{(i)}(\sigma)=h\sum_j\sigma_j+
\sqrt r\,\widetilde H_N^{[0]}(\sigma)+
\sqrt{1-r}\,\widetilde H_N^{[i]}(\sigma),
\qquad i=1,2.
$$

The pair $(H_N^{(1)},H_N^{(2)})$ is called *$r$-correlated*.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Huang and M. Sellke, "Tight Lipschitz hardness for optimizing mean field spin glasses", arXiv:2110.07847v2, Eqs. (1.1)–(1.2) and §2.1, [arXiv:2110.07847](https://arxiv.org/abs/2110.07847); published in *Communications on Pure and Applied Mathematics* 78 (2025), 60–119, [doi:10.1002/cpa.22222](https://doi.org/10.1002/cpa.22222).
