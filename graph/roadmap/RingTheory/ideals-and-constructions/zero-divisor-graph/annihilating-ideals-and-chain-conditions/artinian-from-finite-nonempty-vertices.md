# A finite nonempty ideal vertex set forces Artinianness

Let $R$ be a commutative ring with identity. If the vertex set of its annihilating-ideal graph $\mathbb{AG}(R)$ is finite and nonempty, then $R$ is Artinian.

## Depends on

- [The graph of ideals with nonzero annihilator](ideal-vertices.md)
- [Artinian ring](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md)

## Proof depends on

- [Chain conditions on ideal vertices](inclusion-chains.md)
- [Descending chains of ideal vertices detect Artinianness](descending-chains.md)

## Proof

Choose a vertex $I$ and a nonzero ideal $J$ such that $IJ=(0)$. Nonzero elements $x\in I$ and $y\in J$ satisfy $xy=0$, so $R$ is not an integral domain. The finite vertex set satisfies the descending chain condition under inclusion, since a strictly descending chain cannot revisit a vertex. The descending chain criterion for ideal vertices now gives that $R$ is Artinian.

## Remarks

The cited version is the arXiv preprint.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2), arXiv:0808.3187v2 (2011), §0, graph definition, p. 2; §1, Theorem 1.1, pp. 3–4, and the first implication in the proof of Theorem 1.4, p. 5.
