# Compatible maps into the finite Witt rings determine a unique map

Let $p$ be prime, $R$ a commutative ring with identity, and $S$ a unital semiring, not necessarily commutative. Giving a unital homomorphism $g:S\to W(R)$ is equivalent to giving unital homomorphisms $f_n:S\to W_n(R)$ for every $n\geq0$ with

$$\rho_{n,m}\circ f_m=f_n\qquad(0\leq n\leq m).$$

Here $\rho_{n,m}$ shortens a finite vector. The family attached to $g$ is $(\pi_n\circ g)_n$. Conversely, a compatible family has exactly one lift $g$ giving all its members in this way. This is the inverse-limit property for finite truncations.

## Related results

- [Composing two Witt truncations gives the direct truncation](composition-of-transition-maps.md)
- [The truncation kernels have zero intersection](intersection-of-truncation-kernels.md)

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Remark 2.9(4), p. 6, and Notation 4.1, p. 12, for the inverse limit of the finite Witt rings. The printed limit is in rings; the arbitrary semiring source in the mapping property on this page is from Mathlib.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.liftEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L466 "WittVector.liftEquiv").
