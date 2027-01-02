# Discrete half-plane normalizer for the spin-Ising fermion

Let $\mathbb H_\diamond^\delta$ be a discretization of the upper half-plane of mesh $\delta>0$ as in Figure 8A of Chelkak and Smirnov, on an isoradial graph with uniformly non-degenerate rhombi. Let $\tau(\zeta)$ be the positively oriented unit boundary tangent, with the domain on its left, used in the discrete Riemann–Hilbert condition at a boundary site $\zeta$; on a horizontal piece of the boundary it is $+1$.

There is a unique s-holomorphic function $\mathcal F^\delta:\mathbb H_\diamond^\delta\to\mathbb C$ whose boundary values lie in the real lines $\tau(\zeta)^{-1/2}\mathbb R$ and for which

$$
\mathcal F^\delta(z)=1+O\!\left(\sqrt{\frac{\delta}{\operatorname{Im}z}}\right)
$$

in the upper half-plane. Either choice of square root of the unit tangent defines the same real line. The constant in the estimate is uniform over the discretizations with the fixed angle bound. The boundary modulus of $\mathcal F^\delta$ is bounded above and away from zero by constants uniform over the same discretizations. Thus the value of this function at a boundary site can serve as a nonzero normalization; it is not assumed to equal $1$ on a general isoradial discretization.

## Depends on

- [Spin-holomorphic (s-holomorphic) functions on isoradial graphs](s-holomorphic-functions-on-isoradial-graphs.md).

## Proof depends on

- [Interior estimates for an s-holomorphic function from its primitive](s-holomorphic-interior-estimates-from-primitive.md).
- [Discrete primitive of an s-holomorphic function](s-holomorphic-primitive-and-superharmonicity.md)
- [S-holomorphicity and discrete Riemann–Hilbert boundary values of the fermionic Ising observables](smirnov-fermionic-observable-s-holomorphicity.md)

## Sources

- D. Chelkak and S. Smirnov, [*Universality in the 2D Ising model and conformal invariance of fermionic observables*](https://doi.org/10.1007/s00222-011-0371-2), *Invent. Math.* 189 (2012), 515–580, §5.1, Theorem 5.4, Remark 5.5 and Figure 8A; read in [arXiv:0910.2045v2](https://arxiv.org/abs/0910.2045v2).
