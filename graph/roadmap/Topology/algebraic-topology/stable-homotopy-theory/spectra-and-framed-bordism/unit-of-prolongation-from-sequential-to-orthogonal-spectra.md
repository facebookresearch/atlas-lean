# The unit of prolongation from sequential to orthogonal spectra

Let $\mathbb U$ be the functor from [orthogonal spectra](orthogonal-spectra.md) to [sequential spectra](../sequential-spectra.md) that forgets the actions of the orthogonal groups, and let $\mathbb P$ be its left adjoint. For a based space $A$ and $n\ge0$ let $F_nA$ be the sequential spectrum with $(F_nA)_q=S^{q-n}\wedge A$ for $q\ge n$ and $(F_nA)_q=*$ for $q<n$. A sequential spectrum $X$ is **cellular** if it is the union of a sequence $*=X^0\to X^1\to\cdots$ in which $X^{i+1}$ is a pushout of $X^i$ along a wedge of maps $F_n(S^{k-1}_+)\to F_n(D^k_+)$ with $n,k\ge0$.

1. The orthogonal spectrum $\mathbb PF_nA$ has the levels $O(q)_+\wedge_{O(q-n)}(S^{q-n}\wedge A)$ for $q\ge n$, where $O(q-n)\subseteq O(q)$ fixes the last $n$ coordinates. If $A$ is a based CW complex and $q>n$, then the unit at the level $q$ is an inclusion

$$
S^{q-n}\wedge A\longrightarrow O(q)_+\wedge_{O(q-n)}(S^{q-n}\wedge A)
$$

whose relative homotopy groups vanish in all degrees up to $2(q-n)-1$.
2. For every retract $X$ of a cellular sequential spectrum the unit $X\to\mathbb U\mathbb PX$ is a [stable equivalence](../../homotopy-theory/stable-equivalence-spectra.md), that is, it is an isomorphism on all stable homotopy groups.
3. Suppose that sequential spectra and orthogonal spectra have model structures such that a map $f$ of sequential spectra is a weak equivalence exactly if it is a stable equivalence, a map $f$ of orthogonal spectra is one exactly if $\mathbb U(f)$ is a stable equivalence, every cofibrant sequential spectrum is a retract of a cellular one, and $\mathbb P\dashv\mathbb U$ is a Quillen adjunction. Then $\mathbb P\dashv\mathbb U$ is a [Quillen equivalence](../../../homotopical-algebra/quillen-equivalences-and-their-recognition/is-quillen-equivalence.md).

## Depends on

- [Orthogonal spectra](orthogonal-spectra.md)
- [Sequential spectra of based spaces](../sequential-spectra.md)
- [Smash product of based spaces](../smash-product-of-based-spaces.md)
- [Stable equivalence: a map of sequential spectra inducing isomorphisms on all homotopy groups π_k, k ∈ Z](../../homotopy-theory/stable-equivalence-spectra.md)
- [Quillen equivalences](../../../homotopical-algebra/quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)

## Proof depends on

- [Long exact sequence of homotopy groups of a pair](../../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md), for the passage from relative groups to isomorphisms
- [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](../../homotopy-theory/cellular-approximation-theorem.md), for the homotopy groups after attaching cells of high dimension
- [Five Lemma](../../../../Algebra/not-yet-classified/represented-five-lemma/five-lemma.md)

## Expansion

First compare assertion 1 with Proposition 3.2 and Example 4.4, assertion 2 with Lemma 10.3 and assertion 3 with Definition A.1 and Lemma A.2 in the cited article. A good expansion gives a page to the cells of the Stiefel manifold $O(q)/O(q-n)$, one to the long exact sequence of stable homotopy groups of a levelwise cofibration, and one to the model structures in assertion 3.

## Sources

- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, *Model categories of diagram spectra*, Proceedings of the London Mathematical Society **82** (2001), 441–512, <https://doi.org/10.1112/S0024611501012692>, Proposition 3.2 and Example 4.4, for the levels in assertion 1, Lemma 10.3, for assertion 2, and Definition A.1 and Lemma A.2(iii) with Theorem 10.4, for assertion 3 (not read; unverified).
- The bound $2(q-n)-1$ in assertion 1 and the proof given with this page are derived here.
