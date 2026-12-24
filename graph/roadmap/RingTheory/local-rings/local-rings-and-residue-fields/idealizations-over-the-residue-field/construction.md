# Trivial square-zero extension and residue-field idealization

For types $R$ and $M$, the underlying type of the **trivial square-zero extension** consists of pairs $(a,e)\in R\times M$. When $R$ is a ring and $M$ an $R$-bimodule, addition is componentwise and multiplication is $(a,e)(b,f)=(ab,a\mathbin{\cdot}f+e\mathbin{\cdot}b)$, using the left and right actions, respectively. In particular the product of two elements with zero ring coordinate is zero. For a commutative ring acting centrally on a module the extension is a commutative ring.

For a commutative local ring $(A,\mathfrak m)$ and a vector space $E$ over $A/\mathfrak m$, regard $E$ as an $A$-module through the residue map. Then $A\ltimes E$ has product $(a,e)(b,f)=(ab,\bar a f+\bar b e)$, where bars denote residues. This construction allows $E=0$.

## Sources

- C. Bakkari, S. Kabbaj and N. Mahdou, [*Trivial extensions defined by Prüfer conditions*](https://arxiv.org/pdf/0808.0275v2), J. Pure Appl. Algebra 214 (2010), 53–60, [DOI](https://doi.org/10.1016/j.jpaa.2009.04.011); locators in arXiv:0808.0275v2: §1, p. 2, definition for a ring and a module, specialized here to the residue-field action in §3, Theorem 3.1, p. 6.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [TrivSqZeroExt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/TrivSqZeroExt/Basic.lean#L67-L68 "TrivSqZeroExt") for the underlying pair type; the multiplication is at lines 407–408 and the central commutative-ring instance at lines 663–664 of the same file.
