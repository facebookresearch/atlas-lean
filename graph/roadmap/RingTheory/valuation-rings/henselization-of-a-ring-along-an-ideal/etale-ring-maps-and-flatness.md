# Étale ring maps and flatness

Let $f:A\to B$ be a unital homomorphism of commutative rings with identity. Then $f$ is étale if and only if all three conditions hold:

- $B$ is flat as an $A$-module via $f$.
- $f$ is formally unramified, meaning that the module of Kähler differentials $\Omega_{B/A}$ is zero.
- $B$ is finitely presented as an $A$-algebra.

## Sources

- Mathlib, [`RingHom.Etale.iff_flat_and_formallyUnramified`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Etale.lean#L86 "RingHom.Etale.iff_flat_and_formallyUnramified").
- For the flatness implication alone: [The Stacks Project Authors, *The Stacks Project*, revision `58aa52616ac4dd2abbe09658e4f090f126371076` (Algebra, Tag 00U2, flatness clause)][stacks-project] (not read; unverified).

[stacks-project]: https://stacks.math.columbia.edu/tag/00U2
