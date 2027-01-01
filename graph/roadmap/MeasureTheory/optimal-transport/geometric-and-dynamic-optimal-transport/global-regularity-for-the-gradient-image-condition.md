# Global second derivative regularity with prescribed gradient image

Let $U,V\subseteq\mathbb R^n$ be bounded convex domains with $C^{1,1}$ boundaries. Let $u$ be a convex solution of

$$
\det D^2u=h\quad\text{in }U,\qquad \nabla u(U)=V.
$$

Here $h$ is positive and continuous on $\overline U$, with $\int_U h\,dx=|V|$ for Lebesgue volume $|V|$. The transport problem has source density $h$ and target density one.

If $h\in C^{0,\alpha}(\overline U)$ with $0<\alpha<1$, then $u\in C^{2,\alpha}(\overline U)$. Its derivatives through order two extend continuously to the closure, and the extended Hessian is $\alpha$-Hölder.

## Depends on

- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Aleksandrov solution of the Monge–Ampère equation](aleksandrov-solution.md)
- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)
- [Hölder continuity on a set](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Obliqueness at corresponding boundary points](obliqueness-for-the-gradient-image-condition.md)
- [Derivative comparison for solutions of determinant one](constant-determinant-derivative-comparison.md)
- [Interior Schauder estimate on a normalized domain](interior-schauder-for-monge-ampere.md)

## Expansion

Use obliqueness to choose coordinates at matching boundary points. Control the reflected sections in (6.1)–(6.2). Split the two comparison barriers in Lemma 6.2 from the derivative estimates for successive constant-determinant solutions in (6.20). Track the recovery of the full exponent on p. 42.

## Sources

- S. Chen, J. Liu and X.-J. Wang, [*Global regularity for the Monge-Ampère equation with natural boundary condition*](https://arxiv.org/pdf/1802.07518v3), Ann. of Math. 194 (2021), arXiv:1802.07518v3, §1, (1.1)–(1.3), Theorem 1.1, pp. 1–2; §2, p. 4; §6, Lemmas 6.1–6.4 and proof of Theorem 1.1, pp. 35–42.
