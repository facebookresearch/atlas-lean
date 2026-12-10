# Minimal primary decompositions of ideals

A primary decomposition of an ideal $I$ in a commutative ring $A$ with identity is a finite
family of primary ideals $Q_i$ with intersection $I$. Such a decomposition is **minimal** when
two tests hold: different components have different radicals, and deleting any component makes
the intersection strictly larger than $I$. An intersection over no indices is understood as $A$.

## Remarks

In [Submodule.IsMinimalPrimaryDecomposition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Lasker.lean#L102 "Submodule.IsMinimalPrimaryDecomposition"), a finite set of submodules of a module $M$ over a commutative semiring
with identity has meet $N$. Its members are primary, the radicals of $(Q:M)=\{r:rM\subseteq Q\}$
are pairwise distinct, and the meet of the other members is not contained in $Q$, for each member $Q$.
Here $M$ may be a commutative monoid under addition. For ideals in the commutative ring $A$,
take $M=A$; then $(Q:A)=Q$.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), Definition 19.7, p. 90.
