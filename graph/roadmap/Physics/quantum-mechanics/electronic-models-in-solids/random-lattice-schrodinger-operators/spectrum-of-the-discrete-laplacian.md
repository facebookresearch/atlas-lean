# Spectrum of the discrete Laplacian

For every integer $d\ge 1$, the [discrete Laplacian](discrete-laplacian-on-the-integer-lattice.md) $H_0$ on [$\ell^2(\mathbb Z^d;\mathbb C)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), the space $L^2$ of counting measure on $\mathbb Z^d$ with values in $\mathbb C$, has [spectrum](../../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)

$$
\sigma(H_0)=[0,4d],
$$

where the interval is regarded as a subset of $\mathbb C$.

## Depends on

- [Discrete Laplacian on the integer lattice](discrete-laplacian-on-the-integer-lattice.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Spectrum and eigenvalues of a closed operator](../../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)

## Proof depends on

- [Multiplication operator on $L^2$](../../../../Analysis/operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Expansion

- Define the inner product $\langle u,v\rangle=\sum_{n\in\mathbb Z^d}\overline{u(n)}\,v(n)$ on $\ell^2(\mathbb Z^d;\mathbb C)$ (used without proof in Kirsch, 2007, arXiv:0709.3707v1, §3.1).
- Define the lattice Fourier transform $\mathcal F$ from $\ell^2(\mathbb Z^d;\mathbb C)$ to $L^2([0,2\pi]^d)$, with Lebesgue measure divided by $(2\pi)^d$, by $(\mathcal Fu)(k)=\sum_{n\in\mathbb Z^d}u(n)\,e^{-in\cdot k}$ (Kirsch, 2007, arXiv:0709.3707v1, §3.1).
- Define the symbol $h_0(k)=2\sum_{\nu=1}^{d}\bigl(1-\cos k_\nu\bigr)$ of the discrete Laplacian, for $k\in[0,2\pi]^d$ (Kirsch, 2007, arXiv:0709.3707v1, §3.1).
- Define a unitary operator between complex [Hilbert spaces](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) as a linear bijection $U$ with $\langle Uu,Uv\rangle=\langle u,v\rangle$ for all $u,v$ (used without proof in Kirsch, 2007, arXiv:0709.3707v1, §3.1).
- Prove that the lattice Fourier transform is unitary (stated without proof in Kirsch, 2007, arXiv:0709.3707v1, §3.1).
- Prove that $\mathcal FH_0\mathcal F^{-1}$ is the operator of multiplication by $h_0$ on $L^2([0,2\pi]^d)$ (stated without proof in Kirsch, 2007, arXiv:0709.3707v1, §3.1).
- Prove that the spectrum of the [operator of multiplication](../../../../Analysis/operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md) by $h_0$ is the [closure](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md) of the range of $h_0$ (used without proof in Kirsch, 2007, arXiv:0709.3707v1, §3.1).

## Sources

- W. Kirsch, *An invitation to random Schrödinger operators*, in M. Disertori et al., *Random Schrödinger operators*, Panoramas et Synthèses 25, Société Mathématique de France, Paris, 2008, pp. 1–119, §3.1. [Open copy, arXiv:0709.3707v1](https://arxiv.org/pdf/0709.3707v1).
- arXiv:0709.3707v1 (2007), read; published as W. Kirsch, *An invitation to random Schrödinger operators*, Panoramas et Synthèses 25 (2008), 1–119.
