# Hecke-algebra corners of smooth representations and independence of their characters

Let $G$ be an $\ell$-group with left Haar measure $dg$ and $K$ a compact open subgroup. Write
$H=C_c^\infty(G)$ for the space of locally constant, compactly supported complex functions on $G$,
with convolution $(f*h)(x)=\int_G f(g)h(g^{-1}x)\,dg$. Put $e_K=\mathbf{1}_K/\operatorname{vol}(K)$.
The corner $\mathcal{H}(G,K)=e_K*H*e_K$ is the algebra of $K$-bi-invariant functions in $H$,
with identity $e_K$.

All representations of $G$ below are smooth and complex. For such a representation $(\pi,V)$,
write $\pi(f)v=\int_G f(g)\pi(g)v\,dg$ for $f\in H$, and $V^K$ for the subspace fixed by $K$.

- **Corners.** The operator $\pi(e_K)$ is a projection of $V$ onto $V^K$. The action of
  $f\in\mathcal{H}(G,K)$ by $\pi(f)$ makes $V^K$ a left $\mathcal{H}(G,K)$-module.
- **Simplicity.** If $V$ is irreducible and $V^K \ne 0$, then $V^K$ is a simple $\mathcal{H}(G, K)$-module.
- **Inequivalence survives.** If $V_1$ and $V_2$ are irreducible with $V_1^K \ne 0 \ne V_2^K$ and
  $V_1^K \cong V_2^K$ as $\mathcal{H}(G, K)$-modules, then $V_1 \cong V_2$.
- **Independence of characters.** Let $A$ be a complex associative algebra with identity and
  $M_1,\dots,M_r$ pairwise non-isomorphic simple left $A$-modules of finite dimension over $\mathbb C$.
  The action map $A\to\prod_{i=1}^r\operatorname{End}_{\mathbb C}(M_i)$ is surjective, and the
  functions $a\mapsto\operatorname{tr}(a\mid M_i)$ on $A$ are linearly independent over $\mathbb C$.

For any finite family of pairwise inequivalent irreducible admissible representations $(\pi_i,V_i)$
of $G$, there is a compact open subgroup $K$ with every $V_i^K\ne 0$. Their
[distribution characters](smooth-representations-of-p-adic-groups.md), the linear forms
$f\mapsto\operatorname{tr}(\pi_i(f))$ on $H$, are linearly independent over $\mathbb C$.

## Expansion

- The convolution action of $H$ on a smooth representation, with the same invariant subspaces and
  intertwining maps as the $G$-action.
- The description of $e_K*H*e_K$ by bi-invariance and of $\pi(e_K)$ as the projection onto $V^K$.
- For admissible $V$ and $f\in\mathcal H(G,K)$, equality of the finite-rank trace of $\pi(f)$ on
  $V$ with the trace of its restriction to $V^K$.
- Surjectivity of the simultaneous residue map for a finite family of pairwise comaximal two-sided
  ideals in a ring with identity.

## Depends on

- [ℓ-spaces, distributions and smooth representations of ℓ-groups](l-spaces-distributions-and-smooth-representations-of-l-groups.md), for smooth representations of $\ell$-groups, the subspaces $V^K$ and admissibility
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for $dg$ and the normalization of $e_K$
- [The common fixed submodule](../../representations-of-groups/invariant-vectors-of-a-representation/the-common-fixed-submodule.md), for $V^K$
- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for simplicity over $\mathcal{H}(G,K)$ and over $A$
- [Linear map](../../../Algebra/modules/linear-map.md), for the endomorphisms of $M_i$
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md), for the dimension condition on the $M_i$
- [Trace of a square matrix](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md), for the trace in a basis of $M_i$
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), for independence of characters

## Proof depends on

- [Locally constant compactly supported functions have uniform stabilizers](../../../Topology/topological-groups/exists-is-open-one-mem-forall-mul-eq-of.md), for translation invariance of test functions near the identity
- [Open subgroups have finite index in a compact group with separately continuous multiplication](open-subgroups-of-compact-groups.md), for the indices of open stabilizers in $K$
- [The kernel of the action on cosets is the normal core](../../../GroupTheory/permutation-groups/group-actions/kernel-of-action-on-cosets-is-normal-core.md), for the kernel of the permutation action on a $K$-orbit
- [Averaging over a finite group projects onto the fixed submodule](finite-group-averaging-projection.md), for the averaging operator of a finite quotient of $K$
- [Membership in an idempotent corner](membership-in-an-idempotent-corner.md), for the two identity conditions on elements of $e_K*H*e_K$
- [Simple modules of an idempotent corner](simple-modules-of-an-idempotent-corner.md), for simplicity and distinction of nonzero corner modules
- [Burnside's theorem on matrix algebras](../../../Algebra/associative-algebras/burnside-matrix.md), for the image of $A$ in each $\mathrm{End}_{\mathbb{C}}(M_i)$
- [An element acting as the identity on one simple module and as zero on another](../../../Algebra/modules/simple-and-semisimple-modules/exists-smul-eq-self-and-smul-eq-zero.md), for pairwise separation of the $M_i$
- [Comaximality with a finite intersection of two-sided ideals](comaximality-with-a-finite-intersection.md), for comaximality of each action kernel with the intersection of the others
- [The characters of non-isomorphic simple modules are linearly independent](../../../Algebra/modules/simple-and-semisimple-modules/linear-independent-trace-of-is-simple-mo.md), for independence of the traces on $A$

## Sources

- W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, notes, draft of 1 May 1995, <https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf>:
  §2.2, Proposition 2.2.2, Lemma 2.2.3 and Proposition 2.2.4 (the Hecke algebra $\mathcal{H}(G, K)$, the
  module $V^K$, its irreducibility, and the comparison of $G$-maps with $\mathcal{H}(G, K)$-maps), and
  §2.3, Proposition 2.3.1 (linear independence of distribution characters, "This is [23, Lemma 7.1]").
- H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Math. 114, Springer,
  1970, §7, Lemma 7.1, as cited by Casselman.
