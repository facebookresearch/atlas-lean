# The truncation kernels have zero intersection

Let $p$ be prime and $R$ a commutative ring with identity. In the infinite $p$-typical Witt ring $W(R)$ one has the equality of ideals

$$\bigcap_{n\geq0}\ker\bigl(W(R)\xrightarrow{\pi_n}W_n(R)\bigr)=(0).$$

Thus vanishing in every finite Witt ring detects the zero Witt vector.

## Related results

- [The kernel of truncation is detected by the first Witt coordinates](kernel-at-finite-length.md)

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Proposition 4.3(2)–(3), pp. 12–13, for the truncation kernels as a neighborhood basis and Hausdorffness. The equality of ideals is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TruncatedWittVector.iInf_ker_truncate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L391 "TruncatedWittVector.iInf_ker_truncate").
