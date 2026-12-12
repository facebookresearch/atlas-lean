# Separation of normalized Euclidean directions

Let $x,y\in\mathbb R^n$ with $0<|x|<|x-y|$ and $0<|y|<|x-y|$, where $|\cdot|$ is the Euclidean norm. Then the unit vectors in their directions satisfy

$$
\left|\frac{x}{|x|}-\frac{y}{|y|}\right|\ge1.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md): use the real Euclidean inner product and expand the squared distance. The two strict hypotheses give $2\langle x,y\rangle<\min(|x|^2,|y|^2)\le |x||y|$. Dividing by the nonzero norms in the squared distance between the unit vectors gives the stated lower bound.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.1, Lemma 4.4 and its justification, pp. 88–89](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=91). The squared-distance expansion used in the cosine-law proof is [the real inner-product identity in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L429-L437).
