# Ghost coordinates of a Teichmüller representative

Let $p$ be prime. For a commutative ring $R$ with identity and $a\in R$, let $[a]\in W_p(R)$ have Witt coordinates $(a,0,0,\ldots)$. If $w_n$ is the $n$th $p$-typical ghost component, numbered from $n=0$, then

$$
 w_n([a])=a^{p^n}\qquad(n\geq 0).
$$

This evaluates a ghost component; it does not require the ghost map to be injective.

## Sources

- Lars Hesselholt, [*The big de Rham-Witt complex*](https://arxiv.org/pdf/1006.3125v1), arXiv:1006.3125v1 (16 June 2010), §1, diagram defining the ghost components of the representative, p. 7, with the $p$-typical indexing on pp. 10–11.
- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (26 September 2014), proof of Proposition 4.7, p. 14, and the index convention in Remark 2.8, p. 6.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.ghostComponent_teichmuller](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Teichmuller.lean#L124 "WittVector.ghostComponent_teichmuller").
