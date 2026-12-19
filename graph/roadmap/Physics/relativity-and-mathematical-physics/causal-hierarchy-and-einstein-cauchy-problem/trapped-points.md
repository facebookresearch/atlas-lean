# Trapped points and reconvergence of a null cone

Let $(M,g)$ be a connected, Hausdorff, second-countable smooth spacetime without boundary, of dimension four and signature $(-,+,+,+)$. Fix $p\in M$. For each future-directed null vector $v\in T_pM$, take the maximal future geodesic $\gamma_v:[0,b_v)\to M$ with initial point $p$ and initial velocity $v$, in affine parameter. The upper endpoint $b_v$ may be infinite.

On the [null screen](generic-focusing.md) $Q_t=\dot\gamma_v(t)^\perp/\mathbb R\dot\gamma_v(t)$ use the Jacobi tensor $A_v(t):Q_t\to Q_t$ with

$$
A_v''+\mathcal R_t A_v=0,\qquad A_v(0)=0,\qquad A_v'(0)=\mathrm{id}.
$$

Here $\mathcal R_t$ is the tidal operator on the screen and primes denote covariant differentiation along the geodesic. Where $A_v(t)$ is invertible the expansion is $\theta_v(t)=\operatorname{tr}(A_v'(t)A_v(t)^{-1})$.

The point $p$ is **future trapped** if for every such $v$ there is a time $0<t<b_v$ at which $A_v(t)$ is invertible and $\theta_v(t)<0$. The time may depend on $v$. For past trapping use past-directed initial vectors throughout, with parameter increasing toward the past.

## Depends on

- [Future-directed null vectors](../lorentzian-geometry-and-causal-structure/is-future-null.md)
- [Geodesic velocity curves](../lorentzian-geometry-and-causal-structure/is-geodesic-velocity-curve-on.md)
- [Screen space and tidal operator](generic-focusing.md)

## Proof depends on

None.

## Sources

- M. Graf, J. D. E. Grant, M. Kunzinger and R. Steinbauer, [*The Hawking–Penrose singularity theorem for $C^{1,1}$-Lorentzian metrics*](https://arxiv.org/abs/1706.08426v4), *Communications in Mathematical Physics* 360 (2018), arXiv:1706.08426v4, Theorem 1.2 (A.4)(iii), §1, pp. 4–5, and §6.3, p. 24 (classical Jacobi tensor formulation).
- R. Steinbauer, [*The singularity theorems of General Relativity and their low regularity extensions*](https://arxiv.org/abs/2206.05939v2), *Jahresbericht der Deutschen Mathematiker-Vereinigung* 125(2) (2023), 73–119; arXiv:2206.05939v2, §2.2, p. 6, and §3.2, (3.3)–(3.6).
