# A common residue dimension gives a global basis over a semilocal ring

Let $R$ be a commutative ring with identity and finitely many maximal ideals, and $M$ a finitely generated flat $R$-module. Fix $n\geq0$. Suppose that for every maximal ideal $\mathfrak m$, with $k_{\mathfrak m}=R/\mathfrak m$,

$$\dim_{k_{\mathfrak m}}(k_{\mathfrak m}\otimes_R M)=n.$$

Then $M$ has an $R$-basis indexed by $\{0,\ldots,n-1\}$ (the empty index set for $n=0$). The same integer $n$ is required at all maximal ideals; the existence assertion does not single out a basis.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 02M9](https://stacks.math.columbia.edu/tag/02M9), Lemma 10.78.7 and the hints for its omitted proof, for finite locally free modules of constant rank over a semilocal ring. The pinned statement assumes finite generation, flatness and equality of the specified residue dimensions.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 12.9, p. 55, for finite locally free modules of constant rank.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.nonempty_basis_of_flat_of_finrank_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Module.lean#L390 "Module.nonempty_basis_of_flat_of_finrank_eq").
