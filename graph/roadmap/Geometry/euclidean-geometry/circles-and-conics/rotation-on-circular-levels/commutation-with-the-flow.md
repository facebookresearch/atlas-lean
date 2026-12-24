# Commutation with the flow of a preserved vector field

Let $U$ be a nonempty connected open subset of $\mathbb R^n$, $n\ge 1$, let $X:U\to\mathbb R^n$ be a $C^1$ vector field and let $F:U\to U$ be a smooth diffeomorphism. For $p\in U$ write $t\mapsto\phi(t,p)$ for the maximal solution of $x'=X(x)$ with $x(0)=p$, and $I_p$ for its interval of definition.

Suppose $DF(p)X(p)=X(F(p))$ for all $p\in U$. Then for every $p\in U$,

$$
I_{F(p)}=I_p,\qquad F(\phi(t,p))=\phi(t,F(p))\quad(t\in I_p).
$$

Conversely, suppose that for each $p\in U$ the two sides of the flow identity are defined and equal for all $|t|<\varepsilon_p$ for some $\varepsilon_p>0$. Then $DF(p)X(p)=X(F(p))$ throughout $U$.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): connectedness of $U$ in the subspace topology.
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): first derivatives of the field.
- [Diffeomorphism of class C^n](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md): smoothness in both directions.
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the differential of $F$ acts on the velocity.
- [Extensions and maximal solutions of an ordinary differential equation](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/extensions-and-maximal-solutions.md): define $\phi$ and the intervals $I_p$.

## Proof depends on

- [Local Lipschitz continuity on an open set](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/locally-lipschitz-on-of-is-open.md): the regularity required for uniqueness.
- [Picard–Lindelöf theorem](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): local existence and uniqueness through any initial point.
- [Gluing solutions of an ODE](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/has-deriv-at-piecewise-union-of-eq-on.md): comparison on maximal intervals.
- [Fréchet derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): changes of variables by $F$ and $F^{-1}$ and differentiation at time zero.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*Studying discrete dynamical systems through differential equations*](https://arxiv.org/abs/math/0702121v2), *Journal of Differential Equations* 244 (2008), 630–648, arXiv v2, §1, pp. 2–3 (flow notation and condition $X$), and §2, Lemma 5(i)–(ii), pp. 6–7.
