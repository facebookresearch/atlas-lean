# Residues modulo a prime power as finite Witt vectors

Let $p$ be a prime. For each $n\geq 0$ there is a unital ring isomorphism

$$e_n:\mathbb Z/p^n\mathbb Z\;\xrightarrow{\ \sim\ }\;W_n(\mathbb F_p),$$

where the target is the ring of $p$-typical Witt vectors of length $n$ over the prime field. It sends the class of an integer $a$ to $a\cdot1$ in the Witt ring. Thus the comparison is a statement about multiplication and addition, not only a count of possible coordinates. At $n=0$ it is the isomorphism between two zero rings.

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §2.4, p. 4, for the finite ring comparison, and §6.2, p. 12, for its construction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TruncatedWittVector.zmodEquivTrunc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L74 "TruncatedWittVector.zmodEquivTrunc").
