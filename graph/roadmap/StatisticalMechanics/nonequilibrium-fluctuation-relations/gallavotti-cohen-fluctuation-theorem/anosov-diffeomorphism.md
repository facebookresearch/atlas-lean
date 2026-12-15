# Anosov diffeomorphism of a compact connected manifold

Let $M$ be a [compact](../../../Topology/topological-spaces/compact-space.md) connected manifold with a Riemannian metric, and let $f:M\to M$ be a $C^{1+\alpha}$ diffeomorphism, meaning that its first derivative is Hölder continuous with exponent $\alpha>0$. Write $T_xM$ for the tangent space at $x$, $TM$ for the tangent bundle, $D_xf$ for the derivative, and $\|\cdot\|$ for the norm given by the metric.

The diffeomorphism $f$ is **Anosov** if there are continuous subbundles $E^s,E^u$ of $TM$ and constants $C>0$ and $\theta>1$ with the following properties.

1. At every $x\in M$, the tangent space is the direct sum

$$
T_xM=E_x^s\oplus E_x^u.
$$

2. The splitting is derivative-invariant:

$$
D_xf(E_x^s)=E_{f(x)}^s,\qquad D_xf(E_x^u)=E_{f(x)}^u.
$$

3. For every $x\in M$, every integer $n\ge0$, every $v\in E_x^s$, and every $w\in E_x^u$,

$$
\|D_x(f^n)v\|\le C\theta^{-n}\|v\|,
\qquad
\|D_x(f^{-n})w\|\le C\theta^{-n}\|w\|.
$$

Here $f^n$ and $f^{-n}$ are the iterates of $f$ and its inverse, respectively, and $f^0$ is the identity. The vector quantifiers include the zero vector, and the time quantifier includes $n=0$.

## Depends on

- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

None.

## Expansion

- Define smooth manifolds (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2).
- Define Riemannian metrics on a smooth manifold (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2).
- Define diffeomorphisms of a smooth manifold (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2).
- Define the tangent space of a smooth manifold at a point (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2).
- Define the tangent bundle of a smooth manifold (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2).
- Define continuous subbundles of the tangent bundle (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2).

## Sources

- D. Ruelle, "Smooth dynamics and new theoretical ideas in nonequilibrium statistical mechanics", *Journal of Statistical Physics* 95 (1999), 393–468, [doi:10.1023/A:1004593915069](https://doi.org/10.1023/A:1004593915069); arXiv copy [chao-dyn/9812032v1](https://arxiv.org/abs/chao-dyn/9812032v1), Chapter 2, Section 2, equation (8), for the continuous invariant splitting and uniform hyperbolicity. The section specifies "$C^{1+\alpha}$ (Hölder continuous first derivatives)".
- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", *Journal of Statistical Physics* 80 (1995), 931–970, [doi:10.1007/BF02179860](https://doi.org/10.1007/BF02179860); arXiv copy [chao-dyn/9501015v1](https://arxiv.org/abs/chao-dyn/9501015v1), Section 2, the Anosov-system paragraph, for contraction of infinitesimal vectors by a factor. The vector inequalities above express that contraction-factor formulation.
