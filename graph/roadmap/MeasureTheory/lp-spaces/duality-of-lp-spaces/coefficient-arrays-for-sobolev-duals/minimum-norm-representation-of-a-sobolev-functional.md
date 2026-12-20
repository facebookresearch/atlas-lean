# Minimum-norm representation of a Sobolev functional

Let $\Omega\subseteq\mathbb R^n$ be open, $1<p<\infty$, and $p'=p/(p-1)$. Give $W^{1,p}_0(\Omega)$ the norm $\bigl(\|u\|_p^p+\sum_{j=1}^n\|D_j u\|_p^p\bigr)^{1/p}$, with weak partial derivatives and Lebesgue norms on $\Omega$. For each bounded real linear functional $L$ on this space, let $\mathcal R(L)$ consist of the arrays $a_0,\ldots,a_n\in L^{p'}(\Omega)$ satisfying

$$
L(u)=\int_\Omega\left(a_0u+\sum_{j=1}^n a_j D_j u\right)\,dx
\qquad\text{for every }u\in W^{1,p}_0(\Omega).
$$

There is at least one such array, and the operator norm of $L$ is the attained minimum

$$
\|L\|=\min_{a\in\mathcal R(L)}\left(\sum_{j=0}^n\|a_j\|_{p'}^{p'}\right)^{1/p'}.
$$

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Closed isometric image of the first derivative array](closed-isometric-image-of-the-first-derivative-array.md): transfer the functional without changing its norm to the subspace of arrays of functions and their weak partials.
- [Hahn–Banach extension with the same norm](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md): extend that functional to the full product without increasing its norm.
- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../dual-lp-interior.md): apply scalar duality to each coordinate of the extended functional. Equivalently, view the product as scalar $L^p$ on a disjoint union of $n+1$ copies of $\Omega$; the density norm there is precisely the coordinate $p'$-sum in Theorem 2.27.
- [Bounded pairing with a first derivative array](bounded-pairing-with-a-first-derivative-array.md): every representing array bounds the functional norm from above, so the norm-preserving extension provides a minimizer.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.4, Theorems 2.27–2.28, pp. 48–49](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=51), and [Remark 2.29, the minimum over arrays representing the functional in (2.30), p. 50](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=53). Theorem 2.27 states the finite-product duality with its exact norm; its componentwise proof is posed as an exercise. Theorem 2.28 gives the norm-preserving extension argument, and Remark 2.29 states the attained minimum.

## Related topics

- [Characterization of functionals in H^{-1}(U)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/representation-of-h-minus-one-functionals.md)
