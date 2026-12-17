# The residue of an infinite Witt vector modulo a prime power

For a prime $p$, let $W(\mathbb F_p)$ denote the infinite $p$-typical Witt ring over the field with $p$ elements. For each $n\geq0$ define a ring homomorphism

$$q_n:W(\mathbb F_p)\longrightarrow\mathbb Z/p^n\mathbb Z$$

by first retaining the first $n$ Witt coordinates, then applying the inverse of the finite comparison $e_n:\mathbb Z/p^n\mathbb Z\simeq W_n(\mathbb F_p)$. Thus the output is a residue class, not a tuple of Witt coordinates. At length zero the target is the zero ring.

## Related results

- [Every finite Witt vector lifts to an infinite Witt vector](https://github.com/facebookresearch/atlas-lean/blob/a93f8de7f94e52fe9a49f766fe279af1357fe342/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/finite-truncations-of-p-typical-witt-vectors/projection-onto-finite-length.md)

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §6.2, p. 12, for the composite defining the residue map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.toZModPow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L139 "WittVector.toZModPow").
