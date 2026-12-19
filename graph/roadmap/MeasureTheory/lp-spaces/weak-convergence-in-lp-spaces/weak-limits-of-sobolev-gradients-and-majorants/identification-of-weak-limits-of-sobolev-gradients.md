# Identification of weak limits of Sobolev gradients

Let $\Omega\subseteq\mathbb R^n$ be open, $1<p<\infty$, and let $(u_i)$ be a bounded sequence in the real space $W^{1,p}(\Omega)$. Suppose either that $u_i$ converges weakly to $u$ in $L^p(\Omega)$ or that $u_i(x)\to u(x)$ for Lebesgue-almost every $x\in\Omega$. Then $u\in W^{1,p}(\Omega)$ and the **entire sequence** satisfies

$$
u_i\rightharpoonup u\ \text{in }L^p(\Omega),\qquad
\nabla u_i\rightharpoonup\nabla u\ \text{in }L^p(\Omega;\mathbb R^n).
$$

The gradient consists of the first weak partial derivatives. If every $u_i$ belongs to $W^{1,p}_0(\Omega)$, the closure of the smooth compactly supported functions in Sobolev norm, then $u$ also belongs to that space.

For $m$ real components the $L^p$ product norm is $(\sum_{j=1}^m\|F_j\|_{L^p(\Omega)}^p)^{1/p}$. Weak convergence tests the components by pairing against arrays in $L^{p'}(\Omega;\mathbb R^m)$, where $p'=p/(p-1)$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [Mazur's lemma, explicit finite convex combinations](../../../../Analysis/banach-spaces/duality-and-weak-topologies/mazur-s-lemma/exists-finite-convex-combination-norm-su.md): convex combinations of tails converge in norm to the extracted weak limit. In the almost-everywhere case their first components also have the prescribed pointwise limit almost everywhere.
- [Convergence under every functional gives weak convergence](../../../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-weak-space-of-forall-tendsto.md): apply the subsequence criterion to each scalar test pairing to pass back to the whole sequence.
- [Weak subsequence extraction in $W^{1,p}$](weak-subsequence-extraction-in-w1p.md)
- [Identification of a norm limit of Sobolev tail averages](identification-of-a-norm-limit-of-sobolev-tail-averages.md)

## Expansion


Weak subsequence extraction identifies the gradient of the extracted limit and preserves membership in $W^{1,p}_0(\Omega)$. In the almost-everywhere case, apply Mazur’s lemma to the extracted pairs and use the tail-average lemma to identify their first component with $u$. Complete the argument by using uniqueness of the weak $L^p$ limit in the other case and applying the scalar subsequence criterion to each test pairing once every subsequence has a further subsequence with paired limit $(u,\nabla u)$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.3, Theorem 2.24 and proof, pp. 45–46](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=48); [coordinate product norm, p. 36](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=39) and [Theorem 2.20, pp. 42–43](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=45) for the extraction step.

## Related topics

- [Bounded almost everywhere convergent sequences in $L^p$, $1 < p < \infty$, converge weakly](../bounded-almost-everywhere-convergent-sequences/tendsto-integral-mul-of-ae-tendsto-of-e.md)
