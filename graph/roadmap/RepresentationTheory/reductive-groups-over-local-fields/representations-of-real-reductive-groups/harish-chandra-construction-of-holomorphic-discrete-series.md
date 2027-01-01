# Harish-Chandra's construction of the holomorphic discrete series

This node is still to be broken down. It covers the analytic inputs of the theorem on the
[holomorphic discrete series](holomorphic-discrete-series.md), in the setting and notation of that page:
$G$ with compact centre, $K$, the compact Cartan subgroup $H$, the positive system $\Psi$, the
splitting $\mathfrak{p} = \mathfrak{p}_+ \oplus \mathfrak{p}_-$, the subgroups $P_\pm$ of $G^{\mathbb{C}}$,
the parabolic subgroup $K^{\mathbb{C}} P_+$, the $K$-module $V_\mu$ and the $G$-module $\mathbf{F}_\lambda$
of holomorphic sections over $G/K \subseteq G^{\mathbb{C}}/K^{\mathbb{C}} P_+$.

- **The Harish-Chandra embedding.** $G$ lies in the open subset $P_- K^{\mathbb{C}} P_+$ of
  $G^{\mathbb{C}}$, on which the product map $P_- \times K^{\mathbb{C}} \times P_+ \to G^{\mathbb{C}}$ is
  injective, and $g \mapsto \log$ of the $P_-$-component of $g$ identifies $G/K$ with a bounded domain
  $\mathcal{D}$ in $\mathfrak{p}_-$.
- **Polynomial model.** Through this trivialization, holomorphic sections of the bundle defined by
  $V_\mu$ become holomorphic $V_\mu$-valued functions on $\mathcal{D}$, and the $K$-finite ones are the
  polynomial functions. As $\mathfrak{p}_+$ and $\mathfrak{p}_-$ are mutually dual, the polynomial
  functions on $\mathfrak{p}_-$ form a $K$-module isomorphic to the symmetric algebra $S(\mathfrak{p}_+)$,
  so the $K$-finite vectors of $\mathbf{F}_\lambda$ form $V_\mu \otimes S(\mathfrak{p}_+)$; Schmid also
  describes $\mathbf{F}_\lambda$, up to infinitesimal equivalence, on $V_\mu \otimes H^2(S)$, $S$ the
  Shilov boundary, in which the polynomial functions are dense.
- **Fréchet topology.** With the topology of uniform convergence on compact subsets, the space of
  holomorphic sections is a Fréchet space: $G/K$ has a countable exhaustion by compact sets, and
  locally uniform limits of holomorphic functions are holomorphic. $G$ acts continuously by translation.
- **The lowest $K$-type.** Every nonzero closed $G$-invariant subspace $W$ of $\mathbf{F}_\lambda$ contains
  $V_\mu$: after a translation some section in $W$ is nonzero at the base point; evaluation at the base
  point is a $K$-equivariant map onto the irreducible fibre $V_\mu$, nonzero on the $V_\mu$-isotypic
  part of $W$ (obtained by the continuous isotypic projection), which is contained in the unique copy
  of $V_\mu$ in $\mathbf{F}_\lambda$.
- **Square-integrability** (Harish-Chandra). Fix a $G$-invariant measure on $G/K$ and a $K$-invariant
  Hermitian inner product on $V_\mu$, which give the Hilbert space of square-integrable sections of the
  bundle. If $(\lambda, \alpha) > 0$ for every $\alpha \in \Psi$, the square-integrable holomorphic sections form a
  nonzero $G$-invariant subspace of this Hilbert space, closed in it (on each compact set holomorphic sections
  are bounded uniformly by a multiple of their $L^2$ norm, by the mean value property, so $L^2$ limits of
  holomorphic sections are holomorphic), on which $G$ acts by a discrete series representation
  infinitesimally equivalent to $\mathbf{F}_\lambda$ (Schmid, (3.12)). This subspace need not be closed in
  $\mathbf{F}_\lambda$ for the topology of uniform convergence on compact sets: for $\mathrm{SU}(1, 1)$ in the scalar
  case of weight $2$ it is the Bergman space of the disk, which contains the partial sums of
  $\sum_j z^j$, and these converge uniformly on compact sets to $1/(1 - z)$, which is not square-integrable; for a
  compact group $G = K$, such as $\mathrm{SU}(2)$, $G/K$ is a point and the finite-dimensional space of sections is closed
  in both topologies.

## Expansion

The following results still need pages:

- The open cell $P_- K^{\mathbb{C}} P_+$ contains $G$, multiplication gives unique holomorphic
  factorization there, and the logarithm of the $P_-$-component identifies $G/K$ biholomorphically
  with a bounded domain $\mathcal{D} \subseteq \mathfrak{p}_-$.
- Schmid's realization on $V_\mu \otimes H^2(S)$ for the Shilov boundary $S$ of $\mathcal{D}$:
  density of polynomial restrictions in the Hardy space $H^2(S)$ and infinitesimal equivalence
  of the boundary model with $\mathbf{F}_\lambda$.
- Harish-Chandra's construction of the square-integrable holomorphic sections (Harish-Chandra IV–VI):
  if $(\lambda, \alpha) > 0$ for every $\alpha \in \Psi$, this space is nonzero and realizes a discrete
  series representation infinitesimally equivalent to $\mathbf{F}_\lambda$ (Schmid, §3, (3.12), pp. 72–73).

## Depends on

- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md)
- [Hermitian symmetric spaces and their compact duals](hermitian-symmetric-spaces.md)
- [(g, K)-modules, the centre of the enveloping algebra and Harish-Chandra's homomorphism](g-k-modules-and-harish-chandra-homomorphism.md)
- [The symmetric algebra of a semimodule](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md)
- [The compact-open topology](../../../Topology/function-spaces/compact-open-topology/the-compact-open-topology.md)
- [The volume Bergman space of a domain in several variables](../../../Analysis/complex-analysis/analytic-function-spaces/bergman-kernels-on-complex-domains/square-integrable-holomorphic-functions.md)
- [Discrete series representations and formal degrees](discrete-series-and-formal-degrees.md)

## Proof depends on

- [The adjoint map identifies a semisimple Lie algebra with its derivations](../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/adjoint-isomorphism-onto-derivations.md)
- [Cartan's criterion for a zero solvable radical in characteristic zero](../../../Algebra/nonassociative-algebras/semisimplicity-criterion-killing.md)
- [Lie algebra isomorphisms preserve the Killing form](../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/lie-algebra-isomorphisms-preserve-the-killing-fo/statement.md)
- [A basis identifies the symmetric algebra with a polynomial algebra](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/polynomial-presentation.md)
- [Holomorphic maps of several complex variables are analytic](../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)
- [Local vanishing propagates on a preconnected set](../../../Analysis/calculus-in-normed-spaces/analytic-maps/uniqueness-of-analytic-continuation/local-vanishing-propagates-on-a-preconnected-set.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../../Analysis/complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Weierstrass convergence theorem in several variables](../../../Analysis/complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md)
- [Fréchet space representation](../../../Analysis/banach-spaces/frechet-banach-product/frechet-iff-closed-subspace-banach-produ.md)
- [The Bergman norm controls the supremum on every compact subset](../../../Analysis/complex-analysis/analytic-function-spaces/bergman-kernels-on-complex-domains/compact-evaluation-bound.md)
- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md)
- [Unitary representations of locally compact groups and representations of compact groups](../../lie-and-topological-representations/unitary-representations-and-representations-of-compact-groups.md)
- [Integration over quotients of locally compact groups](../../../MeasureTheory/haar-measure/integration-over-quotients-of-locally-compact-groups.md)
- [Discrete series representations and formal degrees](discrete-series-and-formal-degrees.md)

## Sources

- W. Schmid, "On the characters of the discrete series. The Hermitian symmetric case", Invent. Math.
  30 (1975), 47–144, <https://gdz.sub.uni-goettingen.de/id/PPN356556735_0030>: §3, (3.1)–(3.9),
  pp. 70–71 (the splitting $\mathfrak{p}_\pm$, the embedding of $G/K$ in its compact dual, $V_\mu$ and the
  Fréchet $G$-modules $\mathbf{F}_\lambda$, the $K$-type $V_\mu$ in every closed $G$-invariant subspace),
  pp. 72–73, (3.12) (the discrete series under positivity, after Harish-Chandra), and §7, p. 125 ("Via
  the Harish-Chandra embedding, $G/K$ can be realized as a bounded domain in $\mathfrak{p}_-$"; the
  Shilov boundary and $H^2(S)$; "Since $\mathfrak{p}_+$ and $\mathfrak{p}_-$ are mutually dual, the
  polynomial algebra is $K$-isomorphic to the symmetric algebra of $\mathfrak{p}_+$"; the $K$-structure
  "proven in Harish-Chandra's original construction of the 'holomorphic discrete series'").
- Harish-Chandra, "Representations of semi-simple Lie groups" IV–VI, Amer. J. Math. 77 (1955) and 78
  (1956), the original construction, as cited by Schmid.
