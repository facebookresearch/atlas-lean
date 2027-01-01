# Capacitary weak bound for the centered maximal function

Fix $1<p<\infty$. For a real $u\in W^{1,p}(\mathbb R^n)$, let $Mu(x)$ be the supremum over $r>0$ of the average of $|u|$ on the open Euclidean ball $B(x,r)$, with respect to Lebesgue volume. There is a constant $C=C(n,p)$ such that for every $\lambda>0$,

$$
\operatorname{Cap}_p\bigl(\{x\in\mathbb R^n:Mu(x)>\lambda\}\bigr)
\le \frac{C}{\lambda^p}\int_{\mathbb R^n}\bigl(|u|^p+|\nabla u|^p\bigr)\,dy.
$$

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

## Proof depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): use the energy of the admissible test $Mu/\lambda$ as an upper bound on the infimum.
- [Open superlevel sets of centered maximal averages](../../../real-functions/hardy-littlewood-maximal-function/open-superlevel-sets-of-centered-maximal-averages.md): it applies because functions in $W^{1,p}(\mathbb R^n)$ are locally integrable.
- [First-order Sobolev bound for the maximal function](../../../../Analysis/harmonic-analysis/real-variable-methods/sobolev-regularity-of-maximal-functions/first-order-sobolev-bound-for-the-maximal-function.md)

## Expansion


The openness lemma lets the strict superlevel set serve as its own open neighborhood, so a real-valued representative of $Mu/\lambda$ is admissible there. The linked estimate bounds the full energy of this test function directly.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.4, Theorem 4.29, p. 109](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=112); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) and [§5.1, Definition 5.1, p. 121](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124) specify capacity and the maximal function.
