# Sobolev representative from ball averages

Let $u\in W^{1,p}(\mathbb R^n)$ be real, with $1<p<\infty$. Write $A_r h(x)$ for the integral of $h$ on the open Euclidean ball $B(x,r)$ divided by its Lebesgue volume. There is a set $N$ of zero $p$-capacity such that at every $x\notin N$ the following limits hold:

$$
u^*(x)=\lim_{r\downarrow0}A_r u(x)\in\mathbb R,
\qquad \lim_{r\downarrow0}A_r\bigl(|u-u^*(x)|\bigr)(x)=0.
$$

Every extension of $u^*$ from $\mathbb R^n\setminus N$ to all of $\mathbb R^n$ is $p$-quasicontinuous and equals $u$ Lebesgue-almost everywhere. Quasicontinuity means that for each $\varepsilon>0$ one can remove an open set of $p$-capacity less than $\varepsilon$ so that the restriction to its complement is continuous.

The same conclusions hold on an open $\Omega\subseteq\mathbb R^n$ for $u\in W^{1,p}(\Omega)$: $x$ is an interior point, the averages use sufficiently small balls contained in $\Omega$, and the extension and continuity are on $\Omega$.

Use the full-energy capacity: $\operatorname{Cap}_p(A)$ is the infimum of

$$
\int_{\mathbb R^n}\bigl(|v(y)|^p+|\nabla v(y)|^p\bigr)\,dy
$$

over real $v\in W^{1,p}(\mathbb R^n)$ with $v\ge1$ Lebesgue-almost everywhere on some open neighborhood of $A$. Here $\nabla v$ is the weak gradient with its Euclidean norm; if the admissible class is empty, the infimum is $+\infty$.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): defines the real powers appearing in the statement.
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): capacity is defined by an infimum in the extended nonnegative reals.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)

## Proof depends on

- [Meyers–Serrin theorem (H = W)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): smooth Sobolev functions approximate $u$ at the summable errors used in the proof.
- [Capacitary weak bound for the centered maximal function](capacitary-weak-bound-for-the-centered-maximal-function.md): controls the capacity of the exceptional maximal superlevel sets of the approximation errors.
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md): the uniform limit of the smooth approximants is continuous off an open tail of exceptional sets.
- [Lebesgue differentiation theorem for doubling measures](../lebesgue-differentiation-theorem/ae-tendsto-average.md): identifies the ball-average limit with $u$ Lebesgue-almost everywhere.
- [Zero capacity of an exceptional set for scaled local averages](zero-capacity-exceptional-set-for-scaled-local-averages.md): applied to the length of the weak gradient to bound the scaled gradient averages outside another set of zero capacity.
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): the ball estimate after scaling controls the mean oscillation about the ball average.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): bounds the first mean absolute deviation by the root of its $p$-th mean.

## Expansion

Supply countable subadditivity and open approximation of the exceptional capacity-zero sets, their Lebesgue nullity, and the interior localization used in Theorem 4.31 and Remark 4.32(1) (pp. 111–114).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.4, Theorem 4.31, p. 111 and proof, pp. 112–114](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=114), and [Remark 4.32(1), p. 114](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=117); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) and [§4.3, Definition 4.23 and Remark 4.24, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110) give the conventions. The mean deviation is the first absolute power in the theorem statement.
